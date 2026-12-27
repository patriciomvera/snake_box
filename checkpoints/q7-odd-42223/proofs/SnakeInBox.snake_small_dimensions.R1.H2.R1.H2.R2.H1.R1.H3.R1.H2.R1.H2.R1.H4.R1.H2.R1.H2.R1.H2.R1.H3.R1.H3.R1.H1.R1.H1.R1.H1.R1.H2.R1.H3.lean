import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2472781 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3506557) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540203047) (lf 98530627489893313900199942) (lf 68726792233005)) (node (node (lf 647199) (lf 10469687324) (lf 647199) (lf 647199)) (lf 3154468903) (lf 62127843385361) (lf 136904835801273)) (node (node (lf 10330573015638421454856) (lf 13893107776) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 104465954168982) (lf 68725718491165) (lf 3522835)) (node (node (lf 53328528744465) (lf 136354877866086) (lf 53328528744465) (lf 53328528744465)) (lf 34638576148527) (lf 1908841) (lf 3162443))) (node (node (node (lf 13221568645) (lf 12483354682) (lf 13221568645) (lf 13221568645)) (lf 57727649128487) (lf 128107132035269) (lf 69826572574823)) (node (node (lf 5435957257) (lf 123156577386536) (lf 5435957257) (lf 5435957257)) (lf 62125695688749) (lf 1810649) (lf 140754603065566)) (node (node (lf 50031738724379) (lf 16643981379) (lf 50031738724379) (lf 50031738724379)) (lf 16711688377) (lf 105785658223678075989245982) (lf 3522845)) (node (lf 106113677861009) (lf 140200686117039) (lf 57731139051561) (lf 3391835))) (node (node (node (lf 22541666164741) (lf 16107233392) (lf 22541666164741) (lf 22541666164741)) (lf 8560118009301034107016) (lf 15705161932) (lf 9372022478413690945710)) (node (node (lf 15944596496403) (lf 131952938975276) (lf 15944596496403) (lf 15944596496403)) (lf 132503030849709) (lf 1777753) (lf 1157564758855909568)) (node (node (lf 121508719763613) (lf 15034081376) (lf 121508719763613) (lf 121508719763613)) (lf 104466155389082) (lf 141302345474257) (lf 3391789)) (node (lf 93469629776035) (lf 1441187618913386528) (lf 132506789388457) (lf 3359079))) (node (node (node (lf 7379382255801213173892) (lf 13892780056) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1053944579064422562) (lf 8707854109071898083468) (lf 141303419347121)) (node (node (lf 47830433718291) (lf 12214829110) (lf 47830433718291) (lf 47830433718291)) (lf 12684927125) (lf 16711884953) (lf 3482023)) (node (node (lf 12819095707) (lf 16107044950) (lf 12819095707) (lf 12819095707)) (lf 103916399599773) (lf 129757741613220) (lf 3440961)) (node (lf 125905692598437) (lf 1613893) (lf 16040943787) (lf 3506545)))) (node (node (node (node (lf 1089541) (lf 3408255) (lf 1089541) (lf 1089541)) (lf 127004935774371) (lf 126457663250566) (lf 132507057823949)) (node (node (lf 1302673) (lf 131951865233436) (lf 1302673) (lf 1302673)) (lf 11879702695) (lf 101553901350691461298487312) (lf 136904768684216)) (node (node (lf 119307817394327) (lf 126456722931776) (lf 119307817394327) (lf 119307817394327)) (lf 12953526455) (lf 14832738461) (lf 3227927)) (node (node (lf 87046201075363972919820304) (lf 16107143280) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 69823216705567) (lf 57731273498665) (lf 3342667))) (node (node (node (lf 13221798021) (lf 13422362631) (lf 13221798021) (lf 13221798021)) (lf 10920940888539839889416) (lf 7969930299079227113608) (lf 69826438291503)) (node (node (lf 10805715085) (lf 136350717116456) (lf 10805715085) (lf 10805715085)) (lf 35737416605737) (lf 1810581) (lf 140203706269886)) (node (node (lf 12483543195) (lf 13893173320) (lf 12483543195) (lf 12483543195)) (lf 106115288604825) (lf 1843297) (lf 3391779)) (node (lf 7084274890716363292816) (lf 140200551866543) (lf 66527500509225) (lf 3342687))) (node (node (node (lf 40134926016521) (lf 1106044) (lf 40134926016521) (lf 40134926016521)) (lf 58827831877675) (lf 7315529805) (lf 62129722695761)) (node (node (lf 86321931657349) (lf 102266795671606) (lf 86321931657349) (lf 86321931657349)) (lf 97318390276241) (lf 66526426882121) (lf 3187075)) (node (node (lf 2214846491) (lf 15436734566) (lf 2214846491) (lf 2214846491)) (lf 68723839311931) (lf 9445746397716005191840) (lf 3424567)) (node (lf 55528357404707) (lf 141300197744829) (lf 136905372803273) (lf 3506535))) (node (node (node (lf 24740957921293) (lf 126454038577176) (lf 24740957921293) (lf 24740957921293)) (lf 59926403915789) (lf 778319) (lf 8892402629997261095088)) (node (node (lf 47832446984211) (lf 13893058618) (lf 47832446984211) (lf 47832446984211)) (lf 12349374612) (lf 1117015867454455960) (lf 3326217)) (node (node (lf 18144022470681) (lf 125359358771296) (lf 18144022470681) (lf 18144022470681)) (lf 12684992669) (lf 57731273252903) (lf 3547567)) (node (lf 11611185285) (lf 11953940561512599404548) (lf 68727060930667) (lf 3424633)))) (node (node (node (node (lf 4630585349) (lf 3539327) (lf 4630585349) (lf 4630585349)) (lf 127005875298467) (lf 44535120437257) (lf 1080994218402152620)) (node (node (lf 1433735) (lf 94569274638376) (lf 1433735) (lf 1433735)) (lf 12819226795) (lf 132505178579089) (lf 2089087)) (node (node (lf 6789122479188201341064) (lf 139650862661696) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288719529) (lf 69825498701915) (lf 3473689)) (node (node (lf 106113677910169) (lf 17046683772) (lf 106113677910169) (lf 106113677910169)) (lf 96114251527134608588390430) (lf 66527500755017) (lf 3342673))) (node (node (node (lf 188423) (lf 1106006) (lf 188423) (lf 188423)) (lf 101716168335525) (lf 8560262142083443753096) (lf 140203907735787)) (node (node (lf 11879587985) (lf 102266124582956) (lf 11879587985) (lf 11879587985)) (lf 62126769446957) (lf 14564237461) (lf 141304358904033)) (node (node (lf 51129505521685) (lf 126457259802696) (lf 51129505521685) (lf 51129505521685)) (lf 9150449853405433495704) (lf 53332555800609) (lf 3408169)) (node (lf 1335331) (lf 7084410014100092207262) (lf 128108608659625) (lf 3473761))) (node (node (node (lf 92918464454789) (lf 92369177608216) (lf 92918464454789) (lf 92918464454789)) (lf 102815948431523) (lf 14027432133) (lf 13577312605488510795824)) (node (node (lf 10268876933) (lf 12214460470) (lf 10268876933) (lf 10268876933)) (lf 132504104607913) (lf 53332287234073) (lf 3260675)) (node (node (lf 4228112407) (lf 16644694136) (lf 4228112407) (lf 4228112407)) (lf 35738221912093) (lf 1876069) (lf 3359035)) (node (lf 10773348923200854310916) (lf 141300197728417) (lf 8855486620552901755048) (lf 3211631))) (node (node (node (lf 9887797121270329483268) (lf 139648178307096) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 90673421238059478307602444) (lf 1827023) (lf 1024121)) (node (node (lf 86871620378758) (lf 126456320278586) (lf 86871620378758) (lf 86871620378758)) (lf 170428463505446) (lf 1558297154291458074) (lf 3326221)) (node (node (lf 53330676293663) (lf 15033401440) (lf 53330676293663) (lf 53330676293663)) (lf 35738356244527) (lf 13208364209916567142438) (lf 3227975)) (node (lf 8412490009117514285188) (lf 13490495621) (lf 68727060930661) (lf 3539321)))) (node (node (node (node (lf 2483200005) (lf 11275395112) (lf 2483200005) (lf 2483200005)) (lf 8486322024707362447494) (lf 99135754527523827993837576) (lf 1957999)) (node (node (lf 927837191354318982) (lf 109962437656616) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040583343) (lf 132506252353681) (lf 210015244501054)) (node (node (lf 7969822190145161576584) (lf 15033172035) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614297257) (lf 69825364451415) (lf 3244315)) (node (lf 106113677893785) (lf 140200686117051) (lf 62129454227529) (lf 3473751))) (node (node (node (lf 1237127) (lf 15301927012) (lf 1237127) (lf 1237127)) (lf 8560118009301034123428) (lf 12175328519692063703106) (lf 140203773485287)) (node (node (lf 1543675923) (lf 11543429164) (lf 1543675923) (lf 1543675923)) (lf 62125695639569) (lf 1540282755513507862) (lf 141303956250817)) (node (node (lf 85837127663781805736230924) (lf 139651399532616) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1414163272302936090) (lf 12986944728738332016672) (lf 3522857)) (node (lf 1306066984232058915) (lf 1441187619047702576) (lf 136904835915945) (lf 3391845))) (node (node (node (lf 92919001391241) (lf 105563317338136) (lf 92919001391241) (lf 92919001391241)) (lf 129205167022243) (lf 15906480325) (lf 141303419363565)) (node (node (lf 1286293) (lf 125356540198966) (lf 1286293) (lf 1286293)) (lf 8855234388183685070992) (lf 16711950553) (lf 3350935)) (node (node (lf 10805829783) (lf 17047347326) (lf 10805829783) (lf 10805829783)) (lf 12953559227) (lf 129757943210180) (lf 3326271)) (node (lf 11611185315) (lf 9445602264933327044768) (lf 7449960491) (lf 3408241))) (node (node (node (lf 918828891648401540) (lf 102265050841116) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707709976289488437388) (lf 62127843418185) (lf 206716307046488)) (node (node (lf 10330320810210796666888) (lf 139650460008506) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1396149973036613654) (lf 68725718605853) (lf 3260687)) (node (node (lf 35736342732817) (lf 136354743648356) (lf 35736342732817) (lf 35736342732817)) (lf 35738356211743) (lf 1071984270166769830) (lf 3424585)) (node (lf 30239724216359) (lf 15369543813) (lf 68727060930605) (lf 3391869))))) (node (node (node (node (node (lf 1106053) (lf 3539325) (lf 1106053) (lf 1106053)) (lf 88859811084653856798556166) (lf 98531217785703672605851654) (lf 132507057873125)) (node (node (lf 647215) (lf 123155772080156) (lf 647215) (lf 647215)) (lf 7449468971) (lf 62128917192721) (lf 140754200363224)) (node (node (lf 10330573015638421438472) (lf 12885606464) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 101167352037526) (lf 15101305037) (lf 3178773)) (node (node (lf 53330676293657) (lf 15436054630) (lf 53330676293657) (lf 53330676293657)) (lf 34638576148511) (lf 62129454243941) (lf 3195211))) (node (node (node (lf 11074117765) (lf 12885426183) (lf 11074117765) (lf 11074117765)) (lf 57727112241161) (lf 128106595131529) (lf 62129856897071)) (node (node (lf 5436088337) (lf 125355600674856) (lf 5436088337) (lf 5436088337)) (lf 35737416622121) (lf 1777861) (lf 140754603065534)) (node (node (lf 10404368998033204142098) (lf 1015875) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12416524441) (lf 140202833862815) (lf 3440927)) (node (lf 123705863905425) (lf 140200686117023) (lf 66528037642313) (lf 3211615))) (node (node (node (lf 40133852209157) (lf 16643981319) (lf 40133852209157) (lf 40133852209157)) (lf 1400875) (lf 1679437) (lf 1974385)) (node (node (lf 15944596496389) (lf 136350985551916) (lf 15944596496389) (lf 15944596496389)) (lf 106114751783081) (lf 53332287348809) (lf 1157564758318907584)) (node (node (lf 8117288054694580748428) (lf 15301640271) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1548349) (lf 141302345375905) (lf 3522861)) (node (lf 1351717) (lf 106115691421881) (lf 136904835899593) (lf 3408231))) (node (node (node (lf 7379454313395251101828) (lf 10201251864) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1417261) (lf 1695823) (lf 141303419314353)) (node (node (lf 30238650343447) (lf 139650191573046) (lf 30238650343447) (lf 30238650343447)) (lf 103366442385556) (lf 136904298930377) (lf 3514795)) (node (node (lf 14966579355) (lf 16643981398) (lf 14966579355) (lf 14966579355)) (lf 12953559213) (lf 1062977070777794724) (lf 3473729)) (node (lf 11342749829) (lf 55530505183301) (lf 130857723322538) (lf 3539313)))) (node (node (node (node (lf 872488965) (lf 3441023) (lf 872488965) (lf 872488965)) (lf 100617059377319) (lf 1646665) (lf 132507057823917)) (node (node (lf 1433745) (lf 136349911810076) (lf 1433745) (lf 1433745)) (lf 12819243183) (lf 123709085556937) (lf 1153058409375531192)) (node (node (lf 88520954912905) (lf 131954281152576) (lf 88520954912905) (lf 88520954912905)) (lf 12416639145) (lf 123160135041180) (lf 3375385)) (node (node (lf 88521357631641) (lf 139654083887216) (lf 88521357631641) (lf 88521357631641)) (lf 69823216672815) (lf 66528037642343) (lf 3457357))) (node (node (node (lf 7231862348606289805445) (lf 13422878792) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10920940892388331929608) (lf 8560226109437932765320) (lf 110620845065368920025317422)) (node (node (lf 10805715081) (lf 11275305000) (lf 10805715081) (lf 10805715081)) (lf 26941055115281) (lf 1613973) (lf 141304358969585)) (node (node (lf 1286173) (lf 13422477384) (lf 1286173) (lf 1286173)) (lf 136902151184553) (lf 53332690051161) (lf 3178789)) (node (lf 8264866511433774596240) (lf 140200551866527) (lf 132506789404901) (lf 3375457))) (node (node (node (lf 40134926082057) (lf 17046683655) (lf 40134926082057) (lf 40134926082057)) (lf 10994736874783114616866) (lf 5436448781) (lf 62129722695729)) (node (node (lf 10537345173) (lf 105565330604086) (lf 10537345173) (lf 10537345173)) (lf 106114751766673) (lf 48934106505241) (lf 3195139)) (node (node (lf 2214846487) (lf 16107044943) (lf 2214846487) (lf 2214846487)) (lf 33539064438813) (lf 9445746397716005126304) (lf 3473719)) (node (lf 24741763391493) (lf 106115691389105) (lf 136905372803241) (lf 3539303))) (node (node (node (lf 24740957888517) (lf 131951596797976) (lf 24740957888517) (lf 24740957888517)) (lf 90673421238059478307651620) (lf 909391) (lf 9445818464107209818288)) (node (node (lf 47832447049751) (lf 12482953274) (lf 47832447049751) (lf 47832447049751)) (lf 12617810068) (lf 6376104027) (lf 3178765)) (node (node (lf 53328528793629) (lf 126458870415456) (lf 53328528793629) (lf 53328528793629)) (lf 864795044787617948) (lf 1612349146718330950) (lf 3178821)) (node (lf 15369347237) (lf 13758963909) (lf 62129722712109) (lf 3449251)))) (node (node (node (node (lf 1409392645) (lf 10200743943) (lf 1409392645) (lf 1409392645)) (lf 127005875364007) (lf 48933703852041) (lf 1080994218401956012)) (node (node (lf 1433759) (lf 100066832859176) (lf 1433759) (lf 1433759)) (lf 16040452267) (lf 132506252353737) (lf 69826438225983)) (node (node (lf 7969714099905612644488) (lf 13422362691) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288719513) (lf 69825498701911) (lf 3490073)) (node (lf 123705863954585) (lf 106115691405495) (lf 66527500754985) (lf 3359063))) (node (node (node (lf 319495) (lf 15033171975) (lf 319495) (lf 319495)) (lf 92919941079177) (lf 647245) (lf 140203907735783)) (node (node (lf 14027071633) (lf 105564659515436) (lf 14027071633) (lf 14027071633)) (lf 62125695672337) (lf 120960776175764) (lf 141304358904001)) (node (node (lf 51129237020685) (lf 131954818023496) (lf 51129237020685) (lf 51129237020685)) (lf 1531963) (lf 12986944728738600517712) (lf 3424553)) (node (lf 2617548835) (lf 9371810785588751483038) (lf 136905372803303) (lf 3490145))) (node (node (node (lf 92919001325701) (lf 94568200896536) (lf 92919001325701) (lf 92919001325701)) (lf 129204227498147) (lf 14832771277) (lf 13577312605488242360368)) (node (node (lf 1253525) (lf 13893025846) (lf 1253525) (lf 1253525)) (lf 132503030800529) (lf 66526963769369) (lf 3285391)) (node (node (lf 6375596055) (lf 1015887) (lf 6375596055) (lf 6375596055)) (lf 68723839311917) (lf 13134568226422339960868) (lf 3391803)) (node (lf 95119098552483) (lf 7121298999747529801888) (lf 9150666052579047833768) (lf 3285391))) (node (node (node (lf 86321394720901) (lf 92369446043676) (lf 86321394720901) (lf 86321394720901)) (lf 97318390292645) (lf 1958095) (lf 991333)) (node (node (lf 100066162565254) (lf 131953878499386) (lf 100066162565254) (lf 100066162565254)) (lf 170428463505430) (lf 1810525) (lf 3162383)) (node (node (lf 18143888220177) (lf 139653010145376) (lf 18143888220177) (lf 18143888220177)) (lf 35738356244511) (lf 131407277777063) (lf 3342663)) (node (lf 1368103) (lf 125907571875973) (lf 62129722662989) (lf 3187075)))) (node (node (node (node (lf 78582687194285503361908741) (lf 11543830572) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8486322024707295297670) (lf 99135754527527676485877768) (lf 62129856929895)) (node (node (lf 1187857) (lf 11274936360) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 8265082710607389065360) (lf 1720444884026638398)) (node (node (lf 7969822190145161560200) (lf 15301640259) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614297241) (lf 69825364418591) (lf 3326235)) (node (lf 123705863938201) (lf 106115691372719) (lf 62129454227497) (lf 3490135))) (node (node (node (lf 1368199) (lf 15435874311) (lf 1368199) (lf 1368199)) (lf 8560081976655523119240) (lf 1695949) (lf 140203773452463)) (node (node (lf 1812111379) (lf 123156845821996) (lf 1812111379) (lf 1812111379)) (lf 62126769446929) (lf 1540279456911376406) (lf 141303956119745)) (node (node (lf 103914386186381) (lf 704591) (lf 103914386186381) (lf 103914386186381)) (lf 104466222637226) (lf 12986944727638820388896) (lf 3162411)) (node (lf 11208532131) (lf 1441187619047702560) (lf 128108608430249) (lf 3424613))) (node (node (node (lf 110511187435657) (lf 10201096216) (lf 110511187435657) (lf 110511187435657)) (lf 837765199746654370) (lf 13758931085) (lf 132507192074417)) (node (node (lf 1220741) (lf 126456051843126) (lf 1220741) (lf 1220741)) (lf 12685090981) (lf 15101272217) (lf 3391749)) (node (node (lf 12819112095) (lf 15033172054) (lf 12819112095) (lf 12819112095)) (lf 106115557187741) (lf 129757943210148) (lf 3350935)) (node (lf 125905692565667) (lf 9445602263833815416992) (lf 1630363545496281130) (lf 3441009))) (node (node (node (lf 918828892453732493) (lf 105563585773596) (lf 918828892453732493) (lf 918828892453732493)) (lf 3288719399) (lf 62128917192781) (lf 141303956185305)) (node (node (lf 84628054144109948558278664) (lf 12885450816) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 105015777091751) (lf 68725987057741) (lf 3293455)) (node (node (lf 53328528777233) (lf 15301836900) (lf 53328528777233) (lf 53328528777233)) (lf 69823350956087) (lf 127558852591782) (lf 3457353)) (node (lf 56628003282983) (lf 1026932878649892996) (lf 62129722466349) (lf 3416479))))) (node (node (node (node (node (lf 1335431) (lf 3359103) (lf 1335431) (lf 1335431)) (lf 88859811120685952352403462) (lf 113263121064070) (lf 132507057873069)) (node (node (lf 9961593105864873607174) (lf 125354795368476) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468967) (lf 101553310987325458780586000) (lf 140754200363192)) (node (node (lf 119307280507029) (lf 123158187999296) (lf 119307280507029) (lf 119307280507029)) (lf 855785096552431766) (lf 15101304989) (lf 3277077)) (node (node (lf 53330676293649) (lf 139653412798566) (lf 53330676293649) (lf 53330676293649)) (lf 69823216705591) (lf 66527500755045) (lf 3244363))) (node (node (node (lf 13221601413) (lf 12886007872) (lf 13221601413) (lf 13221601413)) (lf 10920688686960707141640) (lf 128107668906121) (lf 69826572574767)) (node (node (lf 82209907429036952849055752) (lf 126455112319016) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62125695688745) (lf 1777813) (lf 140754602934462)) (node (node (lf 102815008792731) (lf 17046683715) (lf 102815008792731) (lf 102815008792731)) (lf 16711622825) (lf 123160269275294) (lf 3178785)) (node (lf 123708011454617) (lf 105015911309487) (lf 66528037642281) (lf 3277151))) (node (node (node (lf 22541666230281) (lf 16644104312) (lf 22541666230281) (lf 22541666230281)) (lf 32438747504683) (lf 5436448837) (lf 62129856946257)) (node (node (lf 1243006692703223812) (lf 11543740460) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 132504104607919) (lf 66526963769431) (lf 1157561459784024256)) (node (node (lf 8117414157133615939732) (lf 15302516836) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738222026797) (lf 9445746397716005191888) (lf 3359031)) (node (lf 24741763391523) (lf 106115691421873) (lf 136904835899561) (lf 3424615))) (node (node (node (lf 7379454317793297612932) (lf 123155503644696) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 59926672416811) (lf 663631) (lf 9445818464107210014928)) (node (node (lf 47830836387863) (lf 105565599039546) (lf 47830836387863) (lf 47830836387863)) (lf 12617973924) (lf 136904298930329) (lf 3547567)) (node (node (lf 12819095703) (lf 1015894) (lf 12819095703) (lf 12819095703)) (lf 12953559197) (lf 1892455) (lf 3506497)) (node (lf 15369314469) (lf 55530236715013) (lf 1941613) (lf 3252619)))) (node (node (node (node (lf 1409359877) (lf 3473791) (lf 1409359877) (lf 1409359877)) (lf 127005875314855) (lf 44535120453701) (lf 132507057627309)) (node (node (lf 1695889) (lf 10469998620) (lf 1695889) (lf 1695889)) (lf 16040468655) (lf 132505178579145) (lf 1153058409375531192)) (node (node (lf 101715631349909) (lf 136352327729216) (lf 101715631349909) (lf 101715631349909)) (lf 12416639129) (lf 1826911) (lf 3408153)) (node (node (lf 106113677910173) (lf 16644014200) (lf 106113677910173) (lf 106113677910173)) (lf 69823216672799) (lf 62129454243913) (lf 3178833))) (node (node (node (lf 1105927) (lf 1695879) (lf 1105927) (lf 1105927)) (lf 10920940892388331913224) (lf 8560262138234951729288) (lf 110621361578709332567638062)) (node (node (lf 11879456905) (lf 139649252048936) (lf 11879456905) (lf 11879456905)) (lf 62125695672361) (lf 14832836805) (lf 141304358969569)) (node (node (lf 18143888236565) (lf 123158724870216) (lf 18143888236565) (lf 18143888236565)) (lf 136902151184537) (lf 53332690051153) (lf 3227943)) (node (lf 8265006124671624773776) (lf 140200551833775) (lf 136904835916005) (lf 3408225))) (node (node (node (lf 79791760533807327459983364) (lf 17046757502) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 10994736881380318601250) (lf 5167947789) (lf 13577312605488510992464)) (node (node (lf 10537345173) (lf 12214362166) (lf 10537345173) (lf 10537345173)) (lf 132503030833297) (lf 66526426882073) (lf 3227907)) (node (node (lf 4228128799) (lf 16107823216) (lf 4228128799) (lf 4228128799)) (lf 68723570860077) (lf 9445746397715736690848) (lf 3506487)) (node (lf 55528357437477) (lf 106115557171377) (lf 136904835670185) (lf 3359083))) (node (node (node (lf 42334217805837) (lf 136349643374616) (lf 42334217805837) (lf 42334217805837)) (lf 90673421238059478307651596) (lf 1712335) (lf 9445818464106941382832)) (node (node (lf 84023517546408279781031942) (lf 123157785346106) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1499191) (lf 6241869851) (lf 3195149)) (node (node (lf 35736342749209) (lf 131956428636256) (lf 35736342749209) (lf 35736342749209)) (lf 1564735) (lf 1612349146718330918) (lf 3227973)) (node (lf 125905692565637) (lf 125907840344261) (lf 59930565189677) (lf 3473785)))) (node (node (node (node (lf 2483134469) (lf 10201653272) (lf 2483134469) (lf 2483134469)) (lf 6715398561535624495238) (lf 99135754527527676485877828) (lf 1067481769849749676)) (node (node (lf 1695903) (lf 102265856147496) (lf 1695903) (lf 1695903)) (lf 12819226791) (lf 123709085524113) (lf 210015244632158)) (node (node (lf 7969822190145161576596) (lf 1695811) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136902151184567) (lf 53332690001951) (lf 3522841)) (node (lf 123708011454623) (lf 106115691405487) (lf 57731273269289) (lf 3408215))) (node (node (node (lf 581639) (lf 15033491552) (lf 581639) (lf 581639)) (lf 128104447402149) (lf 745551) (lf 132507192058031)) (node (node (lf 14027202705) (lf 109962706092076) (lf 14027202705) (lf 14027202705)) (lf 35737416572945) (lf 52232641372183) (lf 141304358772929)) (node (node (lf 85837127663781805736280084) (lf 136352864600136) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1414164371881812010) (lf 106389051217826615441096736) (lf 3457321)) (node (lf 2885984291) (lf 1581121) (lf 132506789404873) (lf 3514795))) (node (node (node (lf 110511187370117) (lf 100065759117336) (lf 110511187370117) (lf 110511187370117)) (lf 129205167038635) (lf 15906513101) (lf 13577312604388730732592)) (node (node (lf 10537312389) (lf 12214517814) (lf 10537312389) (lf 10537312389)) (lf 132504104607889) (lf 66526426767385) (lf 3293443)) (node (node (lf 86441664369572614550798358) (lf 1695868) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723839311901) (lf 130307766132933) (lf 3522875)) (node (lf 11342749859) (lf 9445602264933595545776) (lf 1925227) (lf 3309935))) (node (node (node (lf 95118293049477) (lf 94568469331996) (lf 95118293049477) (lf 95118293049477)) (lf 6936768500368374268044) (lf 1712209) (lf 1024101)) (node (node (lf 1253401) (lf 136351925076026) (lf 1253401) (lf 1253401)) (lf 170427993604118) (lf 68725987057755) (lf 3211535)) (node (node (lf 35736342732825) (lf 126459138850916) (lf 35736342732825) (lf 35736342732825)) (lf 69823350956091) (lf 130857454854342) (lf 3375433)) (node (lf 30239321546787) (lf 15369609413) (lf 62129722662957) (lf 3219847)))) (node (node (node (node (lf 10000343173) (lf 12214255623) (lf 10000343173) (lf 10000343173)) (lf 1384489) (lf 99135754527527676485861384) (lf 69826572574827)) (node (node (lf 1140957193) (lf 13892911144) (lf 1140957193) (lf 1140957193)) (lf 26941189365801) (lf 8855378520966094717072) (lf 141304358887615)) (node (node (lf 32437673631771) (lf 15435874371) (lf 32437673631771) (lf 32437673631771)) (lf 12953526441) (lf 105784551419033653416149022) (lf 3391773)) (node (lf 106113677893777) (lf 106115691372703) (lf 66527500738633) (lf 3539287))) (node (node (node (lf 1630343) (lf 15436144742) (lf 1630343) (lf 1630343)) (lf 8560118005452542083208) (lf 1925325) (lf 8855513644349823500462)) (node (node (lf 1234000593027235859) (lf 125355869110316) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 97318524526761) (lf 12617996333166656798742) (lf 141303419248833)) (node (node (lf 103914654638229) (lf 1695830) (lf 103914654638229) (lf 103914654638229)) (lf 104466222637210) (lf 141302345490653) (lf 3309867)) (node (lf 11476967587) (lf 11806208975238779502624) (lf 136905372803301) (lf 3457381))) (node (node (node (lf 110512261243017) (lf 109961363914776) (lf 110512261243017) (lf 110512261243017)) (lf 1053937981860438178) (lf 15906611405) (lf 132507057856689)) (node (node (lf 1237015) (lf 131953610063926) (lf 1237015) (lf 1237015)) (lf 12685090965) (lf 16711885001) (lf 3416479)) (node (node (lf 14966595743) (lf 15301640278) (lf 14966595743) (lf 14966595743)) (lf 12685107373) (lf 1062977070777794724) (lf 3375425)) (node (lf 15369281699) (lf 565315) (lf 16040960235) (lf 3457393))) (node (node (node (lf 918828892453707908) (lf 109961632350236) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228259887) (lf 62128917192777) (lf 141303956185273)) (node (node (lf 10330573015638421454868) (lf 109964048269376) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 855785096552431766) (lf 53332555702301) (lf 3326223)) (node (node (lf 53330676293661) (lf 139653278580836) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956079) (lf 1071984270166769830) (lf 3490121)) (node (lf 56628540153895) (lf 1630279) (lf 68726792429613) (lf 3441021))))) (node (node (node (node (node (lf 10872733828) (lf 3383707) (lf 10872733828) (lf 10872733828)) (lf 100616656707747) (lf 1035941177416278150) (lf 130307900350637)) (node (node (lf 1187975) (lf 126454307012636) (lf 1187975) (lf 1187975)) (lf 7449600047) (lf 101553901283135817486237712) (lf 140754200232120)) (node (node (lf 88520954929289) (lf 125357211287616) (lf 88520954929289) (lf 88520954929289)) (lf 104465886920854) (lf 123709890863261) (lf 3211543)) (node (node (lf 87046200935750735069642768) (lf 136355548954736) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 69823216705583) (lf 57731273498697) (lf 3260747))) (node (node (node (lf 11074183301) (lf 1105987) (lf 11074183301) (lf 11074183301)) (lf 10920940892388331929636) (lf 8560262142083443769540) (lf 69826438324327)) (node (node (lf 9731940489) (lf 131952670539816) (lf 9731940489) (lf 9731940489)) (lf 62126769446959) (lf 1810629) (lf 1153061708313116862)) (node (node (lf 10604478619) (lf 13422420040) (lf 10604478619) (lf 10604478619)) (lf 16711622809) (lf 139652943691934) (lf 3359011)) (node (lf 123708011454609) (lf 140200551866551) (lf 62129453998121) (lf 3318163))) (node (node (node (lf 40133852274697) (lf 1015815) (lf 40133852274697) (lf 40133852274697)) (lf 32438613270563) (lf 6241787981) (lf 62129856946225)) (node (node (lf 1243008891726479364) (lf 139649520484396) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 106114751766697) (lf 53332287348761) (lf 3162371)) (node (node (lf 8117414157133615890572) (lf 15435874383) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738222026781) (lf 8302034753247350751392) (lf 3408183)) (node (lf 55528088969251) (lf 106115691421857) (lf 128108474212521) (lf 3457383))) (node (node (node (lf 7379454317793767399558) (lf 125354526933016) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 59926672416805) (lf 647239) (lf 9445818464107210014896)) (node (node (lf 47832447000599) (lf 109963645616186) (lf 47832447000599) (lf 47832447000599)) (lf 12617973908) (lf 136903761928345) (lf 3383707)) (node (node (lf 1318945) (lf 17046683734) (lf 1318945) (lf 1318945)) (lf 106115557073053) (lf 61029942616103) (lf 3522881)) (node (lf 125905424130181) (lf 11953832472922519257092) (lf 62129722712165) (lf 3375481)))) (node (node (node (node (lf 2483101701) (lf 3506559) (lf 2483101701) (lf 2483101701)) (lf 100617059360931) (lf 44535120453641) (lf 130307497500845)) (node (node (lf 1302663) (lf 139648446742556) (lf 1302663) (lf 1302663)) (lf 11745452199) (lf 132506252353741) (lf 1711436585126035516)) (node (node (lf 119309428072601) (lf 12885917760) (lf 119309428072601) (lf 119309428072601)) (lf 16711622839) (lf 53332690034775) (lf 3424537)) (node (node (lf 123705863954589) (lf 139654620758136) (lf 123705863954589) (lf 123705863954589)) (lf 96111964126363120197550110) (lf 62129454243881) (lf 3244369))) (node (node (node (lf 73735) (lf 704519) (lf 73735) (lf 73735)) (lf 97318121824421) (lf 8560262142083443769480) (lf 132507192090855)) (node (node (lf 14026940553) (lf 100067101294636) (lf 14026940553) (lf 14026940553)) (lf 35737416605713) (lf 14832836757) (lf 141304358969537)) (node (node (lf 51129237069837) (lf 125357748158536) (lf 51129237069837) (lf 51129237069837)) (lf 136901614182553) (lf 53332690051105) (lf 3375401)) (node (lf 8265006124671624741008) (lf 140200551833759) (lf 128108608659657) (lf 3440993))) (node (node (node (lf 84122371432581) (lf 85772107743256) (lf 84122371432581) (lf 84122371432581)) (lf 102816082665643) (lf 100344827939109294114897932) (lf 13577312605488510992432)) (node (node (lf 10268876933) (lf 109963377180726) (lf 10268876933) (lf 10268876933)) (lf 106114751733905) (lf 66526963769417) (lf 3252619)) (node (node (lf 6375612447) (lf 16643981391) (lf 6375612447) (lf 6375612447)) (lf 68723570860061) (lf 9445746396616225063072) (lf 3522871)) (node (lf 55528088969221) (lf 106115557171361) (lf 9150666052579048063144) (lf 3441003))) (node (node (node (lf 9887797112474236461060) (lf 10201563160) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 90673421238057828838834188) (lf 1695943) (lf 9445818463007429755056)) (node (node (lf 100615985504407) (lf 125356808634426) (lf 100615985504407) (lf 100615985504407)) (lf 34638307581975) (lf 6376087579) (lf 3244301)) (node (node (lf 53328528793625) (lf 136354475212896) (lf 53328528793625) (lf 53328528793625)) (lf 35738356244535) (lf 1612345848116068390) (lf 3342661)) (node (lf 15369281669) (lf 15369576645) (lf 68726792478765) (lf 3506553)))) (node (node (node (node (lf 4630618117) (lf 10470088732) (lf 4630618117) (lf 4630618117)) (lf 8486285992611741450374) (lf 99135164195684672269221896) (lf 1080994217999302828)) (node (node (lf 1695919) (lf 105564391079976) (lf 1695919) (lf 1695919)) (lf 16040452263) (lf 132505178546321) (lf 210015244632126)) (node (node (lf 7969822186296669536392) (lf 704579) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107875993) (lf 69825498701855) (lf 3195163)) (node (lf 88521223381137) (lf 106115691405471) (lf 66528037642341) (lf 3424599))) (node (node (node (lf 1122439) (lf 15301640199) (lf 1122439) (lf 1122439)) (lf 6789194545579406164104) (lf 876623) (lf 140203907735727)) (node (node (lf 7674638256168252833928) (lf 13892943916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446953) (lf 1540282755513507910) (lf 141303956250849)) (node (node (lf 85837127663781805736280076) (lf 13422788680) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1414164371881811994) (lf 12986944728738600517664) (lf 3506473)) (node (lf 2886000675) (lf 11806208975238779502624) (lf 136904835915977) (lf 3539297))) (node (node (node (lf 110512261111941) (lf 102264782405656) (lf 110512261111941) (lf 110512261111941)) (lf 129204361715875) (lf 14832738501) (lf 132507192107241)) (node (node (lf 10537312389) (lf 123157516910646) (lf 10537312389) (lf 10537312389)) (lf 7084346957107568115856) (lf 15101272265) (lf 3326211)) (node (node (lf 10805829787) (lf 17046683727) (lf 10805829787) (lf 10805829787)) (lf 68723570745373) (lf 128108474179749) (lf 3277119)) (node (lf 125905424130211) (lf 9445602264933595545760) (lf 7449976939) (lf 3375473))) (node (node (node (lf 112711552966797) (lf 100066027552796) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488486564) (lf 53331750395977) (lf 2039929)) (node (node (lf 18143619768329) (lf 12483264570) (lf 18143619768329) (lf 18143619768329)) (lf 1396149973036613654) (lf 53332555816989) (lf 3244303)) (node (node (lf 53328528777241) (lf 131956697071716) (lf 53328528777241) (lf 53328528777241)) (lf 35738356211759) (lf 130857454854310) (lf 3408201)) (node (lf 56627600613411) (lf 13758931077) (lf 68727060930637) (lf 3375485)))) (node (node (node (node (lf 11074084997) (lf 12214919222) (lf 11074084997) (lf 11074084997)) (lf 26940786663433) (lf 114912455614661) (lf 62129856929839)) (node (node (lf 2214731785) (lf 11274993704) (lf 2214731785) (lf 2214731785)) (lf 35737416622125) (lf 8855446076609906966672) (lf 140203773386943)) (node (node (lf 32437539397651) (lf 16107044931) (lf 32437539397651) (lf 32437539397651)) (lf 12953526425) (lf 105785658228184424664121374) (lf 3490077)) (node (lf 123705863938193) (lf 140200686117047) (lf 66527500738601) (lf 3359067))) (node (node (node (lf 1122313) (lf 16107044871) (lf 1122313) (lf 1122313)) (lf 8560118009301034123400) (lf 1925327) (lf 9372026984762365821102)) (node (node (lf 1220629) (lf 126455380754476) (lf 1220629) (lf 1220629)) (lf 106114751783085) (lf 1540282755446259734) (lf 1157564758855909600)) (node (node (lf 103914654638221) (lf 15033172047) (lf 103914654638221) (lf 103914654638221)) (lf 103366643761306) (lf 141302345490649) (lf 3326251)) (node (lf 11476983971) (lf 1441187619047604256) (lf 132506789388489) (lf 3539301))) (node (node (node (lf 6198790635083801870468) (lf 10201194520) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1053944579064430763) (lf 15906480269) (lf 141303419347153)) (node (node (lf 30238247673875) (lf 136351656640566) (lf 30238247673875) (lf 30238247673875)) (lf 12416491669) (lf 14564270233) (lf 3449251)) (node (node (lf 10671579287) (lf 15435874390) (lf 10671579287) (lf 10671579287)) (lf 12685107357) (lf 127558718357668) (lf 3408193)) (node (lf 11611218085) (lf 581699) (lf 15906726059) (lf 3482023))) (node (node (node (lf 647185) (lf 13892812828) (lf 647185) (lf 647185)) (lf 7449485359) (lf 53331750363153) (lf 141303956054201)) (node (node (lf 10330573011789929414664) (lf 12885549120) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 104465954168998) (lf 68725987057693) (lf 3490065)) (node (node (lf 35736342700049) (lf 131956831289446) (lf 35736342700049) (lf 35736342700049)) (lf 69823350956063) (lf 130857387475110) (lf 3539273)) (node (lf 56628540137507) (lf 56630687899719) (lf 59930162339885) (lf 3473789))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd141b782b10771 0x264e47a88c3130e 0x265626284d310c5 0x265e27b850f0a6d) (w 0x266623d84fd0a75 0x266e07585150971 0x267610086230ad9 0x267e07384c70975)) (q (w 0x15b24d0c1e3000d 0xc9434449a383fa 0x26824d3c8a7134b 0x63c04c49a183aa) (w 0x1d1417949a9833e 0x436c86d69357 0x1b343f287848daf 0x1d9a4d6c0010872))) (q (q (w 0x1f7c3de49af8dca 0x1b3636786cc8f7b 0x1fd437a46cf8002 0x26c600080850d96) (w 0x4d4035811f023a 0x1fac3b049b38272 0x1a124dbc7e9136b 0x201c3a249b98b96)) (q (w 0xbc44dec75d1377 0xaa40fe83b7137f 0x270e40387c09383 0x239a4e2c3250d09) (w 0x1a124e3c8fd0732 0xc741ea49c9861e 0x7a40ec80069397 0x1a1a4e7c2e9139b)))) (q (q (q (w 0x274e18d89d189c2 0x16f44eac675125d 0x1fe24ebc30f0d0a 0x276e3af89d98ff6) (w 0x22644eec5cb1389 0x27860c183ba93bf 0x24dc33889d71269 0x278e19389d093af)) (q (w 0x24aa4f2c60b0ab5 0x27a617989e781ce 0xbda4f5c6e70e8a 0x156a4f6c36d13ce) (w 0x15b24f7c60b03d6 0x27b43a586e10f8e 0x21744ee889903fa 0x16f44f249ed93c6))) (q (q (w 0x27c619589b893cb 0x27b435249f39132 0x1a8431989310c32 0x14da4ebc9d7119e) (w 0x19c449a49ed89fe 0x275e49b89d713eb 0x1bf604286d90df9 0xd7c17549f78ee6)) (q (w 0x27ee06c82ea93f3 0x4024fec36f05e5 0x28060b389ff807e 0x164c49a83270d09) (w 0x18cc4eb85811262 0x68c04c4a038d42 0x226419789f48347 0xba2502c9371406))))) (q (q (q (q (w 0x11642204a0781a6 0x1614497855f0ab6 0x18cc4eb85811262 0x282635086311252) (w 0x79c505c1d7000d 0x280c44c882b1412 0x18cc4988585125e 0x24d2501c9d70d42)) (q (w 0x16045028a030d0a 0x13344954a0393ae 0x16244ef8934940b 0xd344e345858b0a) (w 0x27bc45a49c786a6 0x1a942c2892f138e 0x24dc35086331262 0x1a2c2c9d70b02))) (q (q (w 0x1d724e3c1dd03de 0x26f44f049df900e 0x23f449689e705e6 0xc8426c88cf06da) (w 0x1a0c18785850d4a 0x217433889350d0a 0x24dc4eb85811406 0x275e0c183be8b0b)) (q (w 0x226426c82b7125a 0x2262504c9c50d06 0x16b42e289311346 0x19d44978a090b02) (w 0x1f1c3a286e70eba 0x24cc49b874b0dc2 0x1a941b686190b0a 0x1a941b689e90d42)))) (q (q (q (w 0x24d433889368b0b 0x1fac3cb45858b0a 0x12e4504c80b13d3 0x283e3f58748941b) (w 0x1a641798a119016 0x1d72509c37b01ce 0x15dc49849eb93d6 0x1a5c0f981fd0c32)) (q (w 0x28563a2880505e2 0xf0250bc6e51021 0x144c29b4a1982ea 0x2876310864e9437) (w 0x287e37387930971 0x1582510c9c30fcd 0x7942ad4a23894e 0x289e3f587e8944b))) (q (q (w 0x28a63e287eb1015 0xba2515c8071009 0x1b943a74a2d938e 0x1f163f587c48e9f) (w 0x1d9e3b38a170d31 0x277c4024a178a26 0xb924efc697100b 0x28ac3eb4a2f83d6)) (q (w 0x28ce32786951463 0x24b451ac6210a26 0x160435786bb1272 0x16f449985ad1262) (w 0x19c449a8675125e 0x1ab449c4a37926e 0x193c27f8621125a 0x1b843fc87dd0d1e)))))) (q (q (q (q (q (w 0xf043af87630dba 0x160451b88fd02ea 0x16f449985ad1262 0x19c449a8675125e) (w 0xd8c45a46dd926e 0x28de15b82ad11fa 0x24aa51cc9d90fb1 0x12ac2b046dd8dba)) (q (w 0x28dc36e85e51477 0x17142de88991266 0x34c42e82e50686 0x24d417480d910fa) (w 0x24dc33a892f0ce2 0x157c25886888dbb 0x24bc17486dd146f 0x24dc33889350cea))) (q (q (w 0xbac06c887c8dbb 0x24b251ec34306aa 0xadc0c189330d6e 0x1b9c3ae83b90776) (w 0x217433e837b142a 0x233c1928899064e 0xc8447e8a3d061e 0x24dc33889350dba)) (q (w 0x28fe2ee8574942b 0x157c22c84050882 0x290641589290ab6 0x279e0fe89e705e9) (w 0x1b9c3a28a411262 0x60c15b83c10eba 0x1ab4355892d1266 0x233c51e8a151272)))) (q (q (q (w 0xc3c47e885d1132 0x19f41908327064a 0x24bc33889350dba 0x1eb236ec9370cea) (w 0x1a223fcc7f90ff6 0x29061938a1589c2 0x1d943d9c7b50f65 0xdec4df83b89487)) (q (w 0x24bc4e386dc937f 0x1b7641589370cea 0x24da522c5ad0d09 0x291e0f589d593aa) (w 0xeda524c5bd0d05 0xbcc15b8749136a 0x24ac2de80e71266 0xbca3a4c6dd0d06))) (q (q (w 0x29361dd8a4b937a 0x5d44958a4f81ce 0xba41b7832710ba 0xd74523887d11ce) (w 0x157a523c34306d2 0x19d44978a518946 0xeda529c681126e 0xf024f5c2a913d6)) (q (w 0x24c44d187cb135e 0x19d42c0892f0b5a 0x1a8c49b86830c32 0x27ac1b6837b1272) (w 0x217444c82a914a6 0x1b741748327064a 0x27ae52388b50686 0x27ac4eac9c713a9))))) (q (q (q (q (w 0x20ac4ea49eb9056 0x1b9c3ae83b894a7 0x39c1b782f30e8a 0x21f41af892b11ce) (w 0x217444c81750552 0x294c1748327064a 0xd0c52388b513d6 0xc0c0b280f093d7)) (q (w 0x27541744a4785fe 0x27ac467830f14a7 0xc8452949eb9056 0x27ae41589eb11fa) (w 0x10e437a87f50f05 0x188c30d8a53810a 0x1d14403870a94ab 0x1b74252868694af))) (q (q (w 0x1f5a16ec9eb05ba 0x129417349eb900e 0x296616e86dd0d0e 0xcf42c28163024d) (w 0xdbc1bd88e71272 0x28f4497874906da 0xb7436e89370cea 0xc3c46783251132)) (q (w 0x36443e817505be 0xc9c42e832111fa 0x157c497458594b2 0x1a0425889370cea) (w 0x161652c82df0b0a 0xbaa3a4c9bb0e5d 0x27541754a3d938e 0xb762c282dd1056)))) (q (q (q (w 0x27022c2ca2b0f55 0x20141de49c186de 0xc942e2868c93ab 0x29662d686828d1b) (w 0xee252dc30f0d0d 0xc8c4544a5d93be 0xc8c44b4a5f864e 0x137c08b4a61863e)) (q (w 0xb4411f4a6381a6 0x299e06984b294cb 0x1eea534c821000d 0x209400347bb8fd6) (w 0x29b61f7855894d7 0x157a537c36305c9 0x29ce2e38a7187de 0x1a2253ac81b000d))) (q (q (w 0x77c1744a778b86 0x77c18e823694f3 0x21140034a7b858e 0x1d063fd874094fb) (w 0x110238bc7f50e2d 0x26dc1df4a7f8bba 0x2a0e2738a769503 0x1a2236fc6df0f5d)) (q (w 0xd2c47b4a8589ce 0x7541724a8786ae 0x1ee63fd87b89513 0x1c82161c2c30131) (w 0x11bc21747218dca 0x81c1814a8b88da 0x2a3e0ad8098951b 0x81c17e428b8516))))))) (q (q (q (q (q (q (w 0xe5e1cb80989523 0x462549c39f0d45 0x127a54ac1a509ca 0x2a5e217842d07d6) (w 0x29ba54cc4dd0d11 0x6ec0034a9b83be 0x2a7e1cf8300953b 0xba2550c9b70781)) (q (w 0xc8c0698aa39342 0x2a9e37087ec954b 0xc02554c32f1429 0x1aac3414aab875e) (w 0x1c763fd871c955b 0x262557c1d905d5 0xdb419e4ab18522 0x138406681169567))) (q (q (w 0x82e1058098956b 0x2a6255bc3930601 0x1f0255cc5cd0656 0x6ec12047c193d6) (w 0xe8c04c49eb847e 0x28ac3fb4abb8742 0x2afe2e68a98957b 0x12ca560c0d91545)) (q (w 0x3340894ac387de 0x2b1e1d38300958b 0xcf419f815b1561 0x144c34c415782ae) (w 0xe561ca83969563 0x7021cbc6d90f11 0xeac04c46d983e6 0x79417443ab8752)))) (q (q (q (w 0x25c41a988ba9593 0x2b361a288f69597 0x10e2371c6e30e3d 0xdb4180471f8f06) (w 0x2b46310864c959f 0x268a569c38505e5 0x195256ac6210b1e 0x2b6615d8ad78906)) (q (w 0x10e256dc7f50d95 0x262364c6c90f02 0x15623c0c2d5058a 0x26ec3fb4add8c06) (w 0x2b86317857695bf 0x262571c37b0771 0x18bc2ba4ae581de 0x18cc202857495cf))) (q (q (w 0x79c1fc855e95d3 0x2bb62d78a7095d7 0xb92577c6711119 0x2bce18f8af186b2) (w 0x1a123c9c8070f25 0x89a57ac5bd0d72 0xbd257bc58903fa 0xbc257cc0310066)) (q (w 0x135433c4afb83fa 0x169c23e841a95fb 0x2c06267867895ff 0x1c3a0c9c1930345) (w 0x1ed438941a3936a 0x19e407e87ef0e27 0x2c160af81289607 0x98614781bf04c1))))) (q (q (q (q (w 0x2c1e0fc838105e1 0x1b4e21c86d30f0d 0x8b23c3c3450771 0xfd42b04b098396) (w 0x2c3610382fe9617 0x156a03bc077028d 0x13943434b0f8b62 0x40a589c31b1623)) (q (w 0x170c3414b158096 0x2c660bb8b14962f 0x2c6e39a87df0e21 0xadc025822d0206) (w 0x2c7e1218334963b 0x10e2590c1750775 0xd1c59047858f0a 0x2c9623e853a9647))) (q (q (w 0xefc4dac9b50e65 0x16ac2ad4b27845a 0x2cae22d85609653 0xb92596c1eb05d5) (w 0x1cca597c1e5063a 0x26d411647338fd6 0x2cce19086849663 0x5f4550caa10cf1)) (q (w 0x2cde10682fe966b 0x1cd2370c6e10e69 0x16dc3414735954e 0x1d845078afa954f) (w 0x1b9c07389aa9673 0x2cee06c82e68dcf 0x274259ec0d305cd 0xcb44e84b3f865e)))) (q (q (q (w 0x2d0e1ff856a9683 0x2d1626982b11669 0x2a8237ac6f50109 0x1b9438a4b478562) (w 0x1c3e3f5870e8dcb 0x2c9238ac4d11631 0x5dc29d4b1989a2 0xb2c15f80989693)) (q (w 0x2d2e1ff856e857f 0x291a5a6c0e705e5 0x7cc1154b4f840e 0x2d4e35c89b896a3) (w 0x26c25aac36905c9 0x1a2a5abc0e301be 0x2d325acc5c909c6 0xdbc1db8b5b937a))) (q (q (w 0x173402e842c96bb 0xd941714b5f89ce 0x2d8e1548aa096c3 0x2a3a5b2c6711321) (w 0x2a3e1818301052a 0x12ca5b3c47f0835 0xbd25b4c50509ae 0x25f23a2c8070e8a)) (q (w 0x9741a04b6b8cea 0x4040d183c096db 0x2dc6187830096df 0x1b0a5b9c60b0ac5) (w 0x2dd634486870b92 0x263a5bbc35d05d5 0x1e2421c4b798ce2 0x2dee18e82e28f13)))))) (q (q (q (q (q (w 0x1cba5bec4e90965 0x2e062b78b7f9386 0x2d345c1ca570201 0x740858060970b) (w 0xc94171410b8156 0x2e262658966970f 0x14dc36fc6df0f2d 0x2e2e3c987748f2f)) (q (w 0x15d25c6c415096e 0x37425d4b8f8c66 0x1fa43f587da9723 0x2e4e2ba89088fd3) (w 0x1db25cac0e701fd 0x1b1c000476d8fca 0x143c25b46c78fe6 0x2e6612881c0972f))) (q (q (w 0x15625cdc5e104b9 0x11f432a4b9d8b7e 0x17f42fc8976973f 0x11cc236866c9743) (w 0x12ec3c987e69747 0xeb41d78098974b 0xb0e16782c2974f 0x2ea644c85931261)) (q (w 0x2ea42d485911149 0xec2378ae89753 0x18cc2d58577171e 0xe741cd809895d3) (w 0xdb406e83049757 0x2eb606e84b8860b 0x19b4337845d14fd 0xbfc077820a94ff)))) (q (q (q (w 0x11742ae420b8602 0x92419a445788ae 0x15760f0855c975f 0xbd25d8c03f022d) (w 0x18343354bb381ba 0x23e428988ea976b 0x1f4c37c4bb791da 0x2ee60f982f08df3)) (q (w 0x2eee0fe86210ae1 0x1536238846d0a99 0x26aa5dec6190ca5 0x1a8a4d5c36d100e) (w 0x1fcc3924bbf8c72 0x18642bf47258de6 0x14cc20684b69783 0x1c963928084881b))) (q (q (w 0x294a5e1c1f3047d 0xbf25e2c51b0a32 0xc1a5e3c0390076 0x1cfa5e4c0390076) (w 0xe5e1258439072e 0x1f4239fca2b0fcd 0x10e431587830fea 0x436687188873)) (q (w 0x94c0e046cd8246 0x1e0e128833a8e33 0xb0616682c10131 0x1d42145c0b10515) (w 0x1da43aa4751900e 0x1f462d585748eab 0x8a25e5c50d0d51 0x14411b4bcd83fa))))) (q (q (q (q (w 0x1b2e365800080a3 0x1c1a5e7c0e705e9 0x212383c00115b6 0x39c25c46f98df2) (w 0x2f46310856c95b7 0x2f4e1cf86b307b1 0x2e6a085c0370215 0xdc0324b9b8526)) (q (w 0x1906239864080cb 0x149a292c4710a49 0x11cc31f452788e2 0x86e01d821a8c7f) (w 0x18f210ac03b0429 0xec10b463d88e6 0x86601d8218842f 0x3c2079c03901e5))) (q (q (w 0x11b424f40f18072 0x126e236849a893f 0x19a24ec46d0939 0xdc0304067806e) (w 0x17e01b805e80c3 0x2d62031c03700c5 0xc40764b598d6e 0x1226232848881db)) (q (w 0x1002242c4650909 0xd42014401806a 0x136017804c8807 0xfa21f3c3dd07cd) (w 0x11a428f43e987ba 0x1476234851c8a3f 0x18aa290c4690a41 0x1194243462b88d6)))) (q (q (q (w 0x18b6235862c890f 0x812101c0330405 0xcb454a42058066 0x27061a289c0952b) (w 0x2d120abc09502ad 0x11ac21c4b4586a2 0x2c762d38b1c8873 0x29fa5abc03116ad)) (q (w 0xc5c1054a7f9746 0x1036261840c8417 0x24d9c34b1365 0x1b5400046d18da2) (w 0x6e36d801a8003 0x21236ac6f70109 0x1bec04246db8de6 0x29637f80a4810b))) (q (q (w 0x55205ec7010179 0x1ca40dc41558e46 0x6e639381b88de7 0x13c2227c78b089d) (w 0x1e7c27846f78f42 0x1bee3e685da89e3 0x6e22edc7cf0bb5 0x201c27841b9900e)) (q (w 0x1bee40386fa89e3 0x1f1a37fc7df0ef5 0x1f7c3ee47018fbe 0x113e3ef844e8e47) (w 0x1e6a393c7b50ef9 0x1ed405247298f6a 0x1d4e3fd8752814b 0x1bca00dc7fb0035)))))))) (q (q (q (q (q (q (q (w 0x1fec37b46f38ff6 0x1de63f587788def 0x1ce23a1c7690e85 0x1da405e47398ed2) (w 0x1cee3f9873a817b 0x1bb236dc7f30db5 0x1fd436546ed8fea 0x1c7e3fa871e8d97)) (q (w 0x1c223b4c7e50ee1 0x1f9439647098fca 0x1b463e986d08e5b 0x212000c7a70001) (w 0x1d6c37440858f4e 0x1bc63ad86f08dd3 0x1d6238dc75b0e35 0xf7c20047598eb6))) (q (q (w 0x100e1ef84028803 0x100a200c4670801 0x20b4003440388ce 0x101e23784068eb7) (w 0x1022202c46f0809 0x20b4220440988de 0x1dee41580068ee3 0x1a3bec819000d)) (q (w 0x20e4003478b909a 0x1e7e40b80068f37 0x1a3d0c83d000d 0x207c00347a79062) (w 0x1f1e40a80068f6b 0x1a3e6c849000d 0x210400347cf906a 0x55e04781568fa7)))) (q (q (q (w 0x93c128875b0131 0x228c2f888a68fbb 0x1f961d383408fbf 0x1fae26484d510c5) (w 0x1fae3f58a0510b9 0x1fce163832907a5 0x1ea23fac6390bc5 0x1ac433747a98dfa)) (q (w 0x1ac42a747fb8932 0x57c07948078932 0x281631c8574902f 0xbc25eac32105cd) (w 0x11fc0524bd783f2 0x22416c40a580d2 0x2f6e2d9868297b3 0x2f5c5ab81f505e1))) (q (q (w 0x12c0228913124e 0x1c3c07e81030082 0xeec3ae87611376 0x2f7e0d1810297bb) (w 0x239c154804b0782 0x2f765ee836f1162 0x2f861a383511161 0x2f8443a834510f1)) (q (w 0x2f8e158865497c3 0x2f960fa81c50451 0x2d5c0fc829d0455 0x195439987da97cf) (w 0x2fae156865497d3 0x1d345f6c7290975 0x3fc52b8ad297df 0x2fce0fa8b5697e3))))) (q (q (q (q (w 0x2fd61b6850d0d49 0x2fca3d2c7a50a39 0x134457f4bf383f2 0x16dc49b4bf78096) (w 0x4841cb4bf99306 0xaa43c3439783ea 0x2fee4dd8afa8f0f 0x92a5fec5b30d09)) (q (w 0x294a000c0010e7a 0x1bfc388424b88f6 0x2ffe0ec82e48e7b 0x1dfa600c0d514f9) (w 0x1a41384c038e72 0x91c0dc4c058556 0x3f40228b568373 0x169c1164c078206))) (q (q (w 0x6040814c098096 0x145c5294c0b808a 0x7cc1144c0d8a22 0x30460fe856e981f) (w 0x100a609c7790fb5 0x1a5a60ac6d50ed2 0x16dc3444c178c42 0x11fc23b8c0c9833)) (q (w 0xee44028c169837 0x193a60fc375183b 0x12da610c5e50c32 0xa5c31f4c239412) (w 0x2352612c5750af6 0xc3c1724c279562 0x30ae18786889853 0x156a616c34305cd)))) (q (q (q (w 0x6ec10b4c2f8b5a 0x30ce18182951863 0x110261ac7930e15 0x5d44414c3791a6) (w 0x5940784c398306 0x30f617f83031877 0x177431e4c3f83e6 0x2fc06e80fe9883)) (q (w 0x70c0f982e90606 0x2ac2621c22d0456 0x1b946214c4586ea 0x1b243c64c478e72) (w 0xdfc36a4c49890e 0x24042204c4b86fa 0x313e18a8684989b 0xc1a377c76d0ddd))) (q (q (w 0x1baa628c1f301ba 0x9ac03782490d92 0xdd459146c984e2 0x314e518864e8dd7) (w 0x28ce2c786211465 0x1a625cec3ed1739 0x188434a43898712 0x315e0f9856c98ab)) (q (w 0x2c5a62cc72d0409 0x7643e64c5b89c6 0x231462fc1e918bb 0xd14631cc2918c3) (w 0x138c60c4c658686 0xe761ce87809833 0x1e12633c375182d 0x7a417145f38be6)))))) (q (q (q (q (q (w 0x31ae30c857698d3 0xe22636c1630a4d 0x11a434a43898a2e 0x1c940c44c6f88d6) (w 0x5340a786988313 0x1c1e38380ec98e3 0x31ce15183710771 0x31d60b683730775)) (q (w 0x14e263bc29b044d 0x19e263cc46508d2 0x2a062d282b71502 0x31ee232846b0ca5) (w 0xb9a63ec34305d5 0xbc0804c7f8612 0x12c1144c818062 0x32161ba87869907))) (q (q (w 0x1b3c37a861f0f09 0x3543e3461f8d96 0x89c007822a990f 0xd1c0be83ba801f) (w 0x322e0bd853a9913 0x3236022817f0205 0x22ca647c30905c9 0x1a8a648c2ad056e)) (q (w 0x3741804c9386da 0x5cc0814c958972 0x25542204c97808a 0x326e30c85e29933) (w 0x3276184839f05fd 0x8aa64fc38305e5 0x8141154ca198a2 0x8b40d9822a840b)))) (q (q (q (w 0x32960b683ba9947 0x329e02081cf0459 0x1b52650cca10201 0x1cac0e84ca982fe) (w 0xbc45f982f283a3 0x7140fa82268e57 0x2c260208b089957 0xf5a656ccab0d9e)) (q (w 0xe7618483db073a 0x40a657c7930975 0xac44484cb1808e 0x246c41b8a529967) (w 0x2be440e4cb59286 0x7ac0ee8a7495f3 0xd8c43a4cb783de 0x17843544cb986ca))) (q (q (w 0x220c1b488ba9977 0xad40bf83c0997b 0x20fc48f8a52997f 0x330e1c286969983) (w 0x15da537c1eb14dd 0xdf41dc4cc58422 0xbbc1154cc78546 0x332e0f982fe9993)) (q (w 0x742666c6310d41 0x38c64f41d18d8e 0xeec0a4833681c7 0x54c29b414986e6) (w 0xb2c55d414b8296 0x1a62165c3d707b6 0x186434a4c9f8a1a 0xe0c1c086d4999f))))) (q (q (q (q (w 0x2bec5088c1699a3 0x29aa66ac38519a7 0x30a4173802703b2 0x1de43fe4cd7861e) (w 0x336e357868499b3 0x33765588a111699 0x11ec52a4cdf870a 0x295632a864f0906)) (q (w 0x338608e81690269 0x335a50cc2b71431 0xc3c1744cd786d2 0x316e3568c5a99c7) (w 0x339643e80d50ef5 0x339e43b80d50f69 0x33a644380d50f41 0x30aa675cbef05e9))) (q (q (w 0xb2a676c5c309c6 0x138c2a742cb86c6 0x2dca677c6b70926 0xa5c10a4b7383d6) (w 0x33ce2bd857519e3 0x30a267ac36505cd 0x89267bc1eb06d2 0xc0c67181f30386)) (q (w 0x40c06e8cf9817e 0x1a5267dc30f0202 0xf842ac4cfd8a26 0x33fe2ca83ff0832) (w 0xb940f481d914d1 0x34061a183531162 0x8aa681c70f0f5d 0x2e2c20d4d0583fa)))) (q (q (q (w 0x28e43274d07896e 0xb2e19082ca9a13 0x28c634a8a310c99 0xb3616684911769) (w 0x12463e48729096d 0x2ed62ca81fd0ade 0x1d34685c7290971 0x39c26682f71a1b)) (q (w 0x2bdc5fd872e9a1f 0x3844d84af7839a 0x9640e04bfb81ca 0x344e18683029a23) (w 0xbfc180821315c9 0x40a572c3131756 0x1d2a68ac0410186 0x2bec2b88d178e02))) (q (q (w 0x30cc5b84d1983fa 0x27de4fb84009867 0x27da68dc3210d0d 0x27de2b6856b03f6) (w 0xefc2b687010ec5 0xc0c1b681f31a3b 0xdec68e4d1f96e2 0xd741724d1d83fa)) (q (w 0xc543434d2183be 0x16cc2e484069a47 0x40a203c6b70d06 0xa5c3514d258e1e) (w 0xc946904d27852a 0x21ec66b88b29a53 0x335e472834f069a 0x1954695c7230ec5))))))) (q (q (q (q (q (q (w 0x17e4697c3bd1a5b 0x17344d24d318562 0x34061a48d00934b 0x2b6a699c1710775) (w 0x107256dc8eb176e 0x7745344bb78096 0x133c59a4d3583de 0x34e633888f69a6f)) (q (w 0xf0266cccd90d1d 0x15ec4784b319662 0x26ec17a81f303fa 0x225402581010e16) (w 0x34ee26083250d02 0xba269ec9c30add 0x101447381831a76 0x23ac07384dd1042))) (q (q (w 0x338c46484e110ae 0x34ee69c88f51a6a 0x34ec472832105d1 0x34ee69a8d3911ea) (w 0x1a3c56fcadf05e9 0x39c47b88f103fa 0x158447585ad0bca 0x232425984f30abe)) (q (w 0x215c192889519c6 0x34e447a82e9064e 0x34d469d82eb0686 0x143465d81c09a77) (w 0x2b6c25c836d03e6 0x26ec3c98b4d05ea 0x110407381010e16 0x338c46488e911d6)))) (q (q (q (w 0xfd419088e50306 0xfbc473804b09a2 0x215c19288951a76 0x34d447682e9064e) (w 0xfe45348d3911ea 0x8aa56dc8ed1a76 0xffc6754cbb936a 0x30ba69fc1fd1a77)) (q (w 0x34fc47885ad147e 0x101422080e70996 0xfbc1fa88e711d6 0x225467188c911d2) (w 0xba41938857064a 0x34e447a88211a6a 0xdac30384409043 0x12cc28285030ac2))) (q (q (w 0xba419082eb1042 0x23a469a8adb09b2 0x3022410cd3911ea 0x1bfc3d84a3f856e) (w 0x8b458d810095b7 0x34d62d0804b1637 0x3506477867511ed 0x1d841db48219042)) (q (w 0x2c461938b109a87 0x1f226a2c3251591 0x188468e4d478e52 0xefa68ec58f056e) (w 0x2ed26a4cafb137a 0x28ac5584bb587fe 0x28de0f28a369a97 0x12ea6a6c17701f9))))) (q (q (q (q (w 0x12944104d4f986a 0x354e19286891aa3 0x35066a985c51a81 0x23d26a9c30b169d) (w 0x35066a08d399a72 0x29c26aac4cb11d5 0x35664778d5783ba 0x355447388f70cea)) (q (w 0x35663398d589ab7 0x19d416f8a7111dd 0x23d4410868911ee 0x2f845ee48f59ab2) (w 0x23bc47a80d913de 0x23b447286750306 0x1a0c35b86b911ee 0x208405f8c2b1192))) (q (q (w 0x23d66ad8d41112a 0x23bc25881dd0abd 0x23d25eec8210cea 0x137434148f59aa2) (w 0x12e461a80fc97c3 0x1d840258d24986b 0x5d41f78a1911ce 0x21e42af88e506aa)) (q (w 0x1a2416f80d90642 0x23dc33a8bdd11de 0x208405f88f511e6 0x34e46ad8d41112a) (w 0x215c069882091eb 0x39c58d48f591ea 0x347c06e80f897bb 0x1d84464870f061e)))) (q (q (q (w 0xd540ba8a191a3a 0x350444a80bf056e 0x34c42b80d910f2 0x23aa68ec6211042) (w 0x1f5c4e1856b07fe 0x22c42fc82ad0c9e 0x3474472832114de 0x12c33a88ef0c42)) (q (w 0x225441080d310ae 0x13fc66c4d1d9a82 0x13641ff88ed15fe 0xd0c2fc88eb0982) (w 0x1abc17288b10d0e 0x19d4477832114de 0x215c02580d910f2 0x350444a882101a6))) (q (q (w 0x1c3c6aa810291d7 0xd540ba8a190ec2 0x21e405f88eb11ca 0x34c42b804b01b2) (w 0x22566a088951042 0x23e2475c4d90d0d 0x23cc4738d1d112a 0x16b42de85c311e2)) (q (w 0x23dc33a88ef03ba 0x225669c88f50b02 0x225441080db14d1 0x225659c8ae29043) (w 0x1a1a477c2b706f6 0xadc57148f589c6 0x2bfe1ff8cae94d3 0x1a0a57bc2a915ed)))))) (q (q (q (q (q (w 0x295c07f4cd989b2 0x12442b54d1d85ea 0x349630c86a08923 0x2a9a69cc7c10ad5) (w 0x70c1744d4189ba 0x35562fa864e9aa3 0x356623e85a70ca5 0xefa6adc5cd17c1)) (q (w 0x14341b685391486 0x1a126aec6a10d46 0x13743454d5f8b72 0x12da6b1c5cd1ac3) (w 0x359e3d58d658f26 0x131c4f08a1f0eb9 0x199414686409ad3 0x128c2ac428d8cde))) (q (q (w 0x35b62e48be09ad7 0x35be07384c70971 0x92a665cccb0ad9 0x270c665424b8906) (w 0x35c63a78afa9997 0x6141df4d738f96 0x179e2f385f29aeb 0x17ce1be82a7077d)) (q (w 0x12f26bbc47d0a71 0x70c1754d479a8e 0x35ee1a983b89af3 0x2d026bec363191d) (w 0xc3c6804d7f8d5e 0x360e2de855e9b03 0x402504ca090979 0x282434c4d4f9a9e)))) (q (q (q (w 0x2a161938a849413 0xba25a1c6211685 0x2f426c2c0d303d6 0x18842b54bd18b06) (w 0xffc20d4d878b06 0x28a42b84d898b1a 0x13744d24d8b982e 0x15f62dc857c9b1b)) (q (w 0x2b426c7c17713d9 0x8f26c8c47d0b1a 0x4026c9c01d004e 0x12e26cac3bb0346) (w 0x188c3294d9781ca 0x16f43424d998b1e 0x36762e286849b37 0x5641804d9f8632))) (q (q (w 0x2a4e32d8a929b43 0x12ea4dcc3191371 0x143c5294da387fe 0x359c2994da58a2a) (w 0x36a635786869b4f 0x362a5c5cb8b0979 0x6141e04d8b8c42 0x16b43444dab856a)) (q (w 0x36be2f28c2e9b5b 0x36c61f084f30965 0x36ce0cc80cd0229 0x2d526dac5c50d11) (w 0x1ab45884db783be 0x36ee35589dc9b73 0x305a6dec6ab0d09 0x1aac6b64dbf9456))))) (q (q (q (q (w 0x2ab62e48aac9b83 0x370e60b862118a5 0xbd26e2c0bf01f1 0x73c0e382b516ae) (w 0x1d3c39c82290456 0xda44fd41c786ee 0x1ce46648100839f 0x304c20e4cc98dca)) (q (w 0x1d2417b4c138caa 0x314c34b4dc78456 0x372650882f698a7 0x372e34c85850a6d) (w 0x20426e6c2950429 0x60c55881010dca 0x2b453f8cee9b9f 0x10bc010805f0156))) (q (q (w 0x138c35b8493084e 0x7f46e48c1694ff 0x37264d7879c99df 0xbd26e8c5b3171d) (w 0x34ea6e9c79d0e9e 0x157a69dc0e70996 0xc846d44dd58386 0x375e35d88ea9b53)) (q (w 0x26c60fc81f51361 0x1a1a28fc7a30a3d 0x1aec34547a38982 0x172c6de4dd98656) (w 0x37763138a529bb7 0x340264fca2b193d 0x160c6e14ddf864a 0x378e50f87d69bc3)))) (q (q (q (w 0xbd26f2c1830781 0x28842b84bc39786 0x379e1ff84b69443 0x27e050809f0a71) (w 0xfa26f4c5ab171d 0xd0c5974deb8022 0x37be0f0855a9bdb 0x37c6168831d0471)) (q (w 0x45a6f9c5ab13dd 0x15da6fac11b02b2 0x1dac1f34df78c66 0x143c2064df98d8e) (w 0x37ee23e8532881b 0x37f627b85110a6d 0xbac17483630661 0x38060fe8d3a9bff))) (q (q (w 0x380e57d8b4d10d1 0xb92702c34b066d 0x117c5954e0783ba 0x23e41a7888e9657) (w 0x12c26881029c13 0x130c28984909c17 0xadc1dc449187fe 0x383e2dc86889c1b)) (q (w 0x1564708c029000d 0x15d410885dd185e 0x384e2d6857b184a 0x291a43fc87f0881) (w 0x15ec01e840509ce 0x291e2dc8689041a 0x385611c80ad0479 0x15fa70bc2110605))))))))) (q (q (q (q (q (q (q (q (w 0x137c2594e198c5e 0x57c0784e1b819a 0x38760c18e0a82bf 0xbe270fc5830ad9) (w 0x342c3e44e21870a 0x342e28986211c3e 0x388e23984710d41 0x2ac2712c36905c5)) (q (w 0x39c1c28e211422 0x389e2fc88ae9c43 0x38a648286b912d9 0x38ae35786b91315) (w 0x1a8a716c9eb0435 0x38c61d08e2f8c6e 0x38ce53586b90fa5 0x258271ac385182d))) (q (q (w 0x242a71bc9030d72 0x242a71cc6b70d76 0x38ee71589110d56 0x38f648786b91311) (w 0x38fe48382b11179 0x390648482b1117d 0x2eb2721c36518fd 0x78c3e94e458f26)) (q (w 0x78c5c34e4783aa 0x39261af82e6970f 0x3762725c3851561 0x3545c34dd989c6) (w 0x37662e68dd8970f 0x39360ea81e30f15 0x3782727c1e514e1 0x18a434b4de18be2)))) (q (q (q (w 0x160c51a4e5186fa 0x270c0f98e1e946b 0x193c1b687d705fe 0x18842f885831bc2) (w 0x39562f2855a9ca7 0x34c272bcbed0f91 0x1fe43474d3186a6 0x5dc27f87f98a76)) (q (w 0x396e258855e9cb3 0xd3c43d4e5d85d2 0x398606c82e89cbf 0x398e23e84d11cb1) (w 0xc0a732c0db000d 0x218a733c0390076 0x5f43fc4e698986 0x34e432647f989fe))) (q (q (w 0x39b606d87c69cd7 0x15aa737c3ff10c5 0x39c61ff80e71a8e 0x39ce0ea81e30f99) (w 0x34be0c1847d1a5d 0x176e30d82490bb5 0x7242b786f30f85 0x1a8a0e4c1ff048e)) (q (w 0x3543cd4247874e 0x59417f46f3910a 0x144c25b4e758606 0x39e61b48b3a9cef) (w 0x12f25a5c5871695 0x11fc29c4e7b8dbe 0x11fc0c2853a9cfb 0x363c1ff8d669cff))))) (q (q (q (q (w 0x1bea741c5131d03 0x276434746fb8492 0x3a1e2c3856e9d0b 0x3a262c686210921) (w 0x2a626f7c5c51bdd 0xe4c17f4e8b8b86 0x3854030823c9d1b 0x101601e8404847b)) (q (w 0x15ea70ac5f912f5 0x2f043264e8f8b62 0xb3c0284bc18e46 0x3a461068e8e80a3) (w 0xefa24ec4510939 0x3cc08c4e938ec2 0x1a3a74ac08900b2 0x1adc3454e978bca))) (q (q (w 0x68c07e4e998b96 0x11f42c684149d37 0x39c2638d4c9d3b 0x37d66fa80f29a9b) (w 0x106c39ec73d0201 0xba274fc47f0302 0x59c08a4ea183c6 0xadc1134ea381ba)) (q (w 0x6fc10b4ea58b1e 0x102601e84089d4f 0x321a754c9510881 0x38e47144c878196) (w 0x55e04481569c53 0x2e72632c34918c9 0x360466b4b9d8c12 0x291e18c8a4699af)))) (q (q (q (w 0x101a6c0c6b31c61 0x172453f4407807a 0x36861d78da094ff 0x36625a1c5831685) (w 0x171c72742a5854a 0x2d3e0028b4e9b33 0x292547ce67151d 0x252c66040a582f6)) (q (w 0xb2e35782ca9983 0x1fe26fcc3dd1bf1 0x2a2c54b47f986aa 0x2a5e2348c0c9517) (w 0x2fea5e2c4691789 0xcc4d84bfb8062 0x30362348da49363 0x2a6a125c4650495))) (q (q (w 0x11a460d4a9b863a 0x36962658e709837 0x35a2718c4d11d3d 0x198c5494d698a26) (w 0x187e235861e8cc7 0x185a52acc7b14a9 0x3672308c611087a 0x146a94617864a)) (q (w 0x354e0238e309527 0xd0268fc30f1a3d 0x181464c4e318bbe 0x7cc6354e4f8c1a) (w 0x12c0e38d7098d7 0x295c17b41c783fa 0x74c5cc4a578202 0x16246b9856e9733)))))) (q (q (q (q (q (w 0xdb43524d7183fa 0x2a245c387cc9ae7 0x39c60dd87cc970f 0x3a7e3998a3f126d) (w 0xc020c3c725030d 0x180c64c47258626 0x13646914eab8c12 0x172454c4ead8d76)) (q (w 0x3ac60658e489d5f 0xbfc0e082910765 0x130c6e543b39cea 0x3ace27f817d0a26) (w 0x278275ac4fb0d1d 0xdec46c4eb78ece 0x7a43da4eb992fa 0x3af6301855a9d77))) (q (q (w 0x237a75fc6030ac1 0x19c44704ec18ce2 0x2d641968a7e9d87 0x3b1e0f782ea9d8b) (w 0x3647618bd511bd 0x3b2602588ce9d87 0x402765c0850fa9 0x237a766c181008a)) (q (w 0x3b044704ecf8642 0x3b460ee82ea9d83 0x73a769c67511b1 0x19d44704ed583d6) (w 0x3b4a76cc8d91daf 0x11543334edb8b7a 0x11442594edd8cda 0x3b8639f8ab09dbf)))) (q (q (q (w 0x3022771c3990675 0x1cd62d28afd0e6a 0x3b960f781dd0f69 0x38430f4ee793f6) (w 0xe141784ee981ca 0x3bb60248b669dd7 0x3bbe4be86ab12ed 0x263c4b786b1130d)) (q (w 0x244435689049de3 0x3bd61928d5e9de7 0x3bde4bb85a11265 0x3bdc2cd85a7125d) (w 0x229c2c188a49def 0x166c4bf4ef99146 0x163c4bb4efb8b12 0x3be677c8efb12ea))) (q (q (w 0x228c77dc6751155 0x309e61388d69dfb 0x73a77fc60f0881 0x39c5044f0183b2) (w 0x2294428851307fe 0x228444c889f1126 0x3c0e33a895c9413 0x181c77f4f0592ca)) (q (w 0x3c1e33a89689dff 0x11f45f44f0992e2 0xadc4b64f0b9812 0x183c5854f0d9142) (w 0x19d44ba4b0b83b6 0x10a42db84089e1f 0x2dac4c84f118862 0x3c5633a89069e27))))) (q (q (q (q (w 0x22a478bc6711155 0x3c6e33a898c9e33 0x8245cc4f1d92f2 0x312e62c8c4a9733) (w 0x10c262cc3151d19 0xbda218c4e30b6e 0x68c07c4f1f9376 0x3c8e70089329e43)) (q (w 0x1012792c3251511 0x19d44a24f279532 0x3cae4aa860b1e53 0x15d2711ce2312b1) (w 0x2542237c47308de 0x3cbe4aa8f2d8ce2 0xb9206fc0df05e9 0x5d45ae4f318642))) (q (q (w 0x3cd618582e49e67 0x37c279bc0270eb5 0x1aa26f8c5c103ca 0xdb45584f3986da) (w 0xba42588db49e77 0x10ec30a81e51b06 0x3cf64a68325087e 0x19cc4a286711d55)) (q (w 0x22744a68f3d12a2 0x3cf605c82f492a3 0x254279fc39f0d4d 0xef24a8c94d1e56) (w 0x19d47274f2b856a 0x20b44e68c289c9f 0x3d0e35c8c4e9e83 0x154430a8e4f1299)))) (q (q (q (w 0x397230ac43f0876 0x30ac17f82170376 0x393e2378097061e 0x144c6f28dc9096d) (w 0x24f4430892907fe 0x30ac2608a411532 0x1aac4a08959061e 0xaa41a98ba30d6e)) (q (w 0x2347a1890105ae 0x252445b821d012e 0x26fa5d1c5bd08de 0x2cca4dfc2a906a6) (w 0x7f44df89010d72 0x2cce2de846f1292 0x36f433683cb05ad 0x11c423986ab0d4e))) (q (q (w 0xf2e04b808d08da 0x234c1e58b3312b1 0x3aac2de88b71746 0x253430a89450c16) (w 0x3cda1e5c951043a 0xc2463f8c8f1c0e 0x11cc79f46158686 0x7a43ad495188e2)) (q (w 0xf2c7974b3383b2 0x2e8e06c8e428797 0x27e26e4c1fd05ed 0x11cc79c49f981b2) (w 0xaa46f24f3788e2 0x3cfe0f58b769e73 0xb9a7a2c36f1911 0xc341744f47861a))))))) (q (q (q (q (q (q (w 0xf2c2de8a249e93 0xb5a512c94d1e5e 0x199435c8a2513de 0x3cbc2de8669012e) (w 0xf2c4a6846d08e6 0xdd475b42d7811a 0x11ce1ff8d708797 0xb5c4a2867512a9)) (q (w 0x19a62d6846e85af 0x8522a6c4d90a99 0x1d24114494d837e 0x1374494474985ea) (w 0x2d044304a258096 0x3d2e5998d7c9ae3 0x30f27a6c0cb16c1 0x3543ad8f4f8376))) (q (q (w 0xc841b28e431852 0xab462387b69c87 0x3d2c28988b71aee 0xc84494804b127a) (w 0x3ab44a084c10b02 0x348c4a8895905ae 0x21fc26e81771392 0x3d475689411c86)) (q (w 0x35c4691843f0876 0x6ac16c83da92a3 0xd645788b3b1666 0x388c49e8cdf1042) (w 0x25c04a808d1282 0xc8410e82d70c86 0x2d04430895111a6 0x2c724a8c32111d6)))) (q (q (q (w 0xb9417381c3017e 0x4f46a88b30963b 0x59c15b8b1d0686 0xb5c265804b0b4e) (w 0x4f447a8928827b 0x24f42a6819b10c2 0x151209ec9511202 0x11b623684710a0a)) (q (w 0x24a42378e011291 0x234c23684e30d02 0x4f41938861061e 0x70c598413d927a) (w 0x3641a18ce308db 0xadc494804b163a 0x160418784c105ae 0x240443081831392))) (q (q (w 0x137409e894112a2 0x1e4c6b7446f93a6 0x23d64eb875d08e3 0x144c1bd84e110c2) (w 0xadc23788d31c46 0x24f416b89511202 0x1a1a237c13d1282 0x23d44308b33864e)) (q (w 0x234c711851306f6 0xb5c4a88901056e 0x11bc09e8941127a 0x30c209ec46f14b6) (w 0x3c449483030b6e 0x25c04a8c29163a 0x1a1c26089c9043a 0x274c4308175061e))))) (q (q (q (q (w 0x10fc09e887f05ae 0x11be4a889010876 0x1c3c3998a251885 0x11bc1a183c10ec2) (w 0x1a1c26089c90b02 0x274c4308175061e 0x4f443f82d7056e 0x2544480843b087e)) (q (w 0x2c440d4854c88df 0x254409e8095011a 0x23d44f18860827b 0x4f44a0893d0a26) (w 0x388c1bd82d7056e 0x2544480846f11a6 0x193c3e089a2827b 0x18842c782ad0bf2))) (q (q (w 0x22dc5378f288353 0x255419082d70352 0x11be09e86af12b2 0x25242a6c6691e51) (w 0x11be4aa846f0f83 0x234a47ac0cf05c5 0x3162494c46f1e82 0xd340f888210376)) (q (w 0x9c49488b70c2a 0x8741a18c2918fe 0x185623788d312aa 0x9c7948e070eb5) (w 0xc846148c7f12a3 0x28762c08a1c944b 0xb5c3348e4f1292 0x1a3c3ff87231e52)))) (q (q (q (w 0xf241b2887f09fe 0x22dc15685f9144a 0x87416b843f0876 0x25644aa86bb1282) (w 0x11bc469813d0d5e 0xd8c494446f8c2a 0x1f740e0446f88de 0x208479f80d50eb6)) (q (w 0x10ec1aa834910fe 0x20b404a808d087e 0x2ce41dc408d83d6 0x23bc30ac9591e6e) (w 0x19a44a48219011a 0x25c7a088d31e52 0x11bc48082b7043a 0xb9a046c95505ae))) (q (q (w 0x25e1878c2912a2 0xb5c15b81a90c29 0x22dc1a9809711a6 0x11bc480808d12aa) (w 0x2552046c9550f82 0x307c4ac40978a9a 0x240415b813d0d5a 0x2341a182d708de)) (q (w 0x347a0d4c0971292 0x1a3c29d80f10c8a 0x1d9446989d90f66 0x286479984c70ebe) (w 0xd0c15b809510c2 0xb5c04b89490b1e 0x25040be84ff127a 0x11bc48088e90352)))))) (q (q (q (q (q (w 0x10fc046836910fe 0xc9c6c240958876 0x25633a8945012a 0x1b220d4c3271459) (w 0x2b640e184fb09ea 0x1c8c671868f1612 0x234c3a089d90e66 0x27043af87610ec6)) (q (w 0x1ab44a081831bca 0x6a44308c1f12b2 0xdac2fc812b01b2 0x118c4748095116e) (w 0xadc09e8915105a 0x2341a1846f1202 0xb5c04b89490b1e 0x256204ac675128a))) (q (q (w 0x13fc31089410d5a 0x2764391868f0c9e 0x118e16b875f0ec6 0x21840d4c0d30351) (w 0x22dc2fc84631432 0x2541af835d10fe 0x10fc21d8675128a 0x240415b813d105a)) (q (w 0x163c046834308de 0x23616b80971292 0x255204ac9d5182d 0x1384259408d811a) (w 0x4f60958126812f 0xc4c16bc19907a5 0x10fe18f8b3c8877 0x3cba231c3551431)))) (q (q (q (w 0x26c417a408d811a 0x1b4438280c688df 0x17dc280868e818f 0x18560d982f48a9b) (w 0x3cb2334c5f71d69 0x25140f282e9064a 0x1b46046889d0cea 0x2272382c1f31dd5)) (q (w 0xc9451b408d811a 0x3cb4368808d0b8a 0x754003408d9e52 0x6643f946d185d2) (w 0x1f062418c8a8eb7 0xaee0c282bb0781 0x3a72050c0a10ca5 0xdbc1dc47dd87fe))) (q (q (w 0x32ba416c3450fe7 0x39c57f486181ce 0x236046895490ff 0x343244ec3190d11) (w 0x16e455448b78a26 0x22342848c9891a7 0x14dc223853891d3 0x2456055805e9203)) (q (w 0x15ea494c5c90d15 0x1b84114493d8076 0x2bc05a823e9283 0x2516575823c847f) (w 0x11024a4cc591041 0xfdc2594441811a 0x2344d443f781ae 0x266046809892a3))))) (q (q (q (q (w 0x64a1cac08d0729 0x2343c04193811a 0x25560468a8e8f03 0x82a160c08d0581) (w 0x23455d420b811a 0xeae04683aa92b3 0xa2a4d4c08d174d 0x2345d5428b811a)) (q (w 0xafe04682be9383 0x2b921cec08d0739 0x2341654a25811a 0x28de0468efe8597) (w 0x1102046c08d0585 0x28dc2ad42c387ea 0x1a841d78524951f 0x1b6636c822a9577))) (q (q (w 0x2b9649884cb12bd 0x379258ec4cb12c1 0xf8420e4ba78562 0x1aec35789729757) (w 0x5460a8810098b3 0x1a1a62ccc591de5 0x17344564c7f89ba 0x349c10b4c8b9272)) (q (w 0x347e31b80989a1b 0x24ca6b8c5a51541 0x12ca711c5a90b4a 0xadc6b84e4387e2) (w 0x183c3038ea89ae3 0x3ad61088c3c9c9f 0x24d4779c4cb12c5 0xfde28483f69dff)))) (q (q (q (w 0xc1a76fcedf0a9d 0x157a794c33d02be 0x18247544f2d8586 0x3cde31c857e9e5f) (w 0x2082377c6ef07cd 0x22c24f4f4186ea 0x356615b8d589e97 0x46a7a8c5250d51)) (q (w 0x16c04c4f53832e 0x16e02d8f529eab 0xf02027c04f0235 0x3c0453e4f539486) (w 0x3d662d6857a9eaf 0x3d6e35586ad12d9 0xee27aec1970131 0x3aa27afc377054e))) (q (q (w 0x2627b0c6090c06 0x15820c8c1a10322 0x29f20f6c3f903da 0x16a45804f63804e) (w 0x3d9630385609603 0xb927b3c1e9000d 0x3d8e54482e71ec6 0x1a1c7b4c5b30d85)) (q (w 0x29f27b5c30f1856 0x1e2a7b6c1d503c6 0x25527b7c1d903d2 0xc1a087c10f032e) (w 0x31121d2c213074a 0xdd4402cc89100a 0x7c04480629ee3 0x7740f78a7c9ee7)))))))) (q (q (q (q (q (q (q (w 0x3dde33a89791eeb 0x32c1868f7985d2 0x29f27bdc4e1131a 0x7c0314f7d819e) (w 0x3dfe044815b0222 0xdb43d58e450601 0x144c4c68eb313da 0xc34260893512c6)) (q (w 0x3dec445817d131e 0x137c270896f121a 0x3dee7b682e89c8b 0x19e2381c6c70e05) (w 0x311447b49b7936e 0x39dc48b4f8192ca 0x305273bc79307be 0xdfc6994c1588ce))) (q (q (w 0x426084810e9f07 0x1f32087c17b1cf9 0x39f60ee817b83de 0x19c433982e912f6) (w 0x32c7c3c30d1f0b 0x7a445c4f899c8a 0x3e2e4b287a706a6 0x243a7c6c67112e1)) (q (w 0x3dfc1744f8f8ce2 0xaa40be88749eff 0xd0c1ae83b90776 0x3e4e15483c09f23) (w 0xba47c88f6706d5 0x26bc73380d31e8e 0xc041b68e170fe2 0x2ac444f4e17861a)))) (q (q (q (w 0xc041b68e171f2b 0x3e243f38a2b061a 0x385c0828f849c2f 0x24da70bce45061a) (w 0x19e433885a909be 0x385c78b8f898982 0x385e7228b651c8a 0x1f3a7cbc2a91175)) (q (w 0x3e347224f9983d2 0x7bc5354e179c2e 0x3e761748f9b83ba 0x385e7228e171f1d) (w 0x83468981051e91 0xc347338e171342 0x385e15483b8820b 0x2cd2722c0371ea9))) (q (q (w 0x61a7aac3510552 0x3e7e1dc83bb056a 0x222a753c28f1d4d 0x13844544fa189c2) (w 0x25b47868c1e9f47 0x3e9e270890c9f4b 0x25927d4c3431679 0x3eb64b18fab8ce2)) (q (w 0x20827d4c30d1f51 0x3e027d7cc4506be 0x3e4c4f688c506ba 0x3d1c7d78aef02fa) (w 0x26bc3d98fa901a6 0x1f9c3f887ef1456 0x3ea628984c11f12 0xd7c4108c231889))))) (q (q (q (q (w 0x359c4f64faf8a26 0x3d1c7d78fa102fa 0x137c49a80d307fe 0x144c7d48981131a) (w 0x138408284c11f5a 0x4147d18f17020b 0x3e367c6896e820b 0x241a082c4e1020a)) (q (w 0x34c17486731f36 0x4147d38105061a 0x3e6e5b2898e820b 0x3d72082c4e1020a) (w 0xffc20c418b8316 0x294c3138cfc9ebb 0x37f4087890106fa 0x26bc3d583bb1f06))) (q (q (w 0x5f4289879d0f26 0x308c28983ff096e 0xba2087c51307fe 0x19cc4bd4f83819e) (w 0x7947d3c6711f47 0x3ea618b80d305d2 0x2fc1744faf820a 0xc5c0698f7a9f63)) (q (w 0x13840828faf1ef7 0xaf41648098820b 0x15ba0e9c1d3046e 0xd447c941b38366) (w 0x311439f8678857b 0x16fc53642c9898a 0x43e261810e8e7f 0x45c08a80ab12a9)))) (q (q (q (w 0x3ece2628faa9f5f 0x3ed61f785bf084d 0x22e27dbc67512f1 0x3ddc4c64fb9990a) (w 0x32527ddc2e91eef 0x180c2204c9586da 0x3efe39f8b9d1f7b 0x1a7e0c35d1189)) (q (w 0x3f161fc8fc383ba 0x3eea7e3c0d31f0d 0x3f1c1868fbb81a6 0x3f2e0f787ce9f93) (w 0x22e445a8e891181 0x3f3e15b8c1e9f9b 0x394a7e8c6c30d0d 0x3a2443e4e53856e))) (q (q (w 0x25827e9c8871112 0x351a7eac95f1f9e 0x351e5a584c307fe 0x344a7ebccb71851) (w 0x130c25e81f301ba 0x25ec49b83ff1696 0x130c25b4fd99306 0x25d44978fdb87fe)) (q (w 0x1c047ec86751fbb 0x3114407880d0e52 0x3ac44108f050a26 0x7cc6a34c458636) (w 0x351e5b882ff01ba 0x351c1b689d50d31 0x2234462817d0552 0x22ac4c1897b126e)))))) (q (q (q (q (q (w 0x1eac4f649d58a26 0x3f74261817d0f26 0x275433a892f110a 0xd0c7828513188a) (w 0x275618d80d305ce 0x27344ea8f151c79 0x16f42e480d305d2 0x1a1c7b586c30c86)) (q (w 0xc6c0828c2b1cce 0x3da434449d59f92 0x16f47834c458d0e 0x27544b88c2b1fa2) (w 0x27560828fc90636 0x10b27b4c037022d 0x1eaa7b5c3ef0b8e 0x6b408c4a1f943e))) (q (q (w 0x3f464e1856c9f93 0x2682182c2070609 0x34c08b82e90072 0xdc06986d09fb3) (w 0xc5c368cfd900a6 0x41608289d51fb3 0x3c4a4eac6751321 0x21345b2898f0352)) (q (w 0xdd44644fdd820a 0x7743be4fdf86f6 0x7cc2bc4fe183de 0xd0c70b8cbc9fc7) (w 0x28e05181869c2f 0x15ec2ba81bb19e1 0x33c61548d7a830f 0x2ea44c085951269)))) (q (q (q (w 0x9601283fa9fcb 0x27ec772cee51da5 0x16a416488c906be 0x237c46a88cf11c2) (w 0x3eb2464c4df09c2 0x3b847c44fe789c2 0xd245344f8986f6 0x3cfc6f98821130e)) (q (w 0x3d5e0f48f5694d3 0x29a47db4fe996ee 0x20444d78cf11186 0x26345da8ab11302) (w 0x3f9c2898f89126a 0x137c26088c906f6 0x3f7478c84e1019a 0x3e3c48648c989c2))) (q (q (w 0x232627088c914d3 0x3e325dacf011f31 0x15da464c4e11192 0xd441dc4bb99772) (w 0x3b845804f998552 0x21cc440887d06f6 0x2382770c8771f42 0x2c043f787b313da)) (q (w 0x237c46a88cf0a26 0x3acc4c64fe782fa 0xdec7d68f89126a 0x138477084c11fce) (w 0x3c647ee88c909be 0x3e342708a6909c2 0xa1417848c989c2 0x7740f787a09dc3))))) (q (q (q (q (w 0x3e360f482ea9f13 0x1327d6c1e90f41 0x3dd4175404d801e 0x20847f488c29fcf) (w 0x39227f4c34906a6 0x452724c0cb064e 0x2a127f5c0cb064e 0x277c3c34fed8b6e)) (q (w 0x32c19382e69fdf 0x3bac50886989fe3 0x3fce1938c449423 0x33c6344ff59306) (w 0x49e0b0812698d3 0x158a0b0c8b705e5 0xd2445843f387e6 0x321447b4ff7918a))) (q (q (w 0x8846ba4ff999e2 0x2c0433c81f9182a 0xbc457d899b096e 0x26bc3a78729144e) (w 0x2ac4408880f1016 0x211c4b28513098a 0x266e760837b0ce2 0x33c44618f57039d)) (q (w 0xd541dd4d7586f6 0x35d44458f5782fa 0xdec5588811135e 0x266c46f898d12c6) (w 0x29b24cdcfdd1e32 0x28ac6134d758b86 0x49c19f4f198eba 0x1d747dc41278676)))) (q (q (q (w 0x2bec50889bb0a26 0x954220433f83fa 0xd84003833b07ee 0x361476943f79e02) (w 0x20444d78cf1115e 0xc9c7248fdf184e 0x28444104c2791c2 0x3fd42898e4903fa)) (q (w 0x3fcc45f4fb992ca 0x39e219fc37b067e 0x3924410833f064e 0x309c1bd8fb919e2) (w 0xcfe464899b1fba 0xc9c57d8c4512bd 0x1d744dd8a2b1562 0x309c1bd833f1cf3))) (q (q (w 0xcfe4cd88c91fba 0xd540be8f190775 0x233c08788d4984f 0x23746d6873f11b6) (w 0x19d42f285f911b2 0xf043af89d90d1e 0xb9c1ae88af0552 0x13fc1aa8c271fbe)) (q (w 0x21dc069832702fa 0x207446688d111c2 0x309e7c882e6821f 0x201406983271042) (w 0xeea402c965111a 0x34043a78ad31d46 0x2ac461388111042 0x3d5c44080d3064e))))))) (q (q (q (q (q (q (w 0xdec73c837b100a 0x23247ee833f021e 0x59c7f5410f9336 0x340456983bb01ba) (w 0x1d3c1938e491042 0x227c5588811135e 0xdec455899b1192 0xcfe7ee810f1126)) (q (w 0x3d5c3ae8a2b1f29 0xdec455833f10e6 0x43e7ee810f1126 0x49a19fcfe105d1) (w 0x43c534480584a2 0x144c2618dfa9337 0x20940d48f1495a7 0x1ca47ed4c27921e))) (q (q (w 0x309c4cd4dfb901e 0xdec669410f821e 0x26fe0fe89be9337 0x26fc45d8d851e11) (w 0x25bc1938c4512d6 0x228448289710ce2 0x3f74464810f11ae 0x23261a883ba821f)) (q (w 0x11f45f14c4582fa 0x8fa669c5990bea 0x127c04580b51c5a 0x38b62e586c2816b) (w 0x2d7c21783eb0169 0x233a05ac05d0b9a 0x236c46e88d51d12 0xdec50b83ba9cf3)))) (q (q (q (w 0x3a8e7e98880942f 0x1b46270832f0da1 0xc8c069881f1545 0xa6c0f282389e33) (w 0x16040f987f31f4e 0x20441648a11135e 0x22347588f8111ee 0x25942898a1702fa)) (q (w 0xb261bd8323131a 0x19c433a8ac912f1 0xc8c6168f190592 0x38b452042c981a6) (w 0x43c7ee82c9167e 0x1fce33a890e8593 0x43c16488251549 0x285e2b284088593))) (q (q (w 0x43c16488351549 0x2a960fe8ea48593 0x2bb2716c0cf0f15 0xb245b24ea5938e) (w 0x3e462e1855a9e33 0x32e7b780cb1c49 0x3c644c781a916d5 0xb26164884d1322)) (q (w 0x2272288c5110d31 0x39c0b04e258b9a 0x3c66380871082c3 0x40c0f9803f0475) (w 0x1d844dd870f05e2 0x27c0804f6f8eba 0x1ba63748790813f 0xb9a3c8c30f05cd))))) (q (q (q (q (w 0xc2c7b14f95864a 0xbc0198a569ec7 0x3543be402f8062 0x3ee643988911e02) (w 0x3a4a7e9c0d50fa5 0x1ea428e4e938e1e 0x3a6e74d83be8a3b 0x1f327eecf01190d)) (q (w 0x3c046004feb81aa 0x3f767ee88529fe7 0xd544278353185a 0x34845448a749feb) (w 0x34041728fb9004e 0xd0c1a98355185a 0x28be1ae8a2e9a03 0xb94173802718b9))) (q (q (w 0xd7c5c34c5d86d2 0x3fee1bd88e0970f 0x3fce4618ff31115 0x31e27fecc011115) (w 0xc2c4554fff8f66 0x3fac446500191c2 0x400e0ee855a9fd7 0x28ac7758c6b0d2d)) (q (w 0x5fc37a4c6b9376 0x220c61c88c8a00b 0x7a40ec877c9193 0x78c53a50079122) (w 0x401c804c1df03aa 0x402e7e088f6a00f 0x7c42e880291e21 0x3f860f28fe0a01b)))) (q (q (q (w 0x4032807cf6d1151 0x46c2a181930426 0x1f3406781ef003e 0x30ac0dd86b7046a) (w 0x2f1c27282ff1622 0x18842c6856a8a87 0x30f2808c3ff178f 0x317c6145013841a)) (q (w 0x405e1ef856aa02b 0x40660ee81ef0fa5 0x22a20bcc1791e55 0x258a795c5910b2a) (w 0x34c671501b8a32 0x7a40ec8a7ca03b 0x408660c8936a03f 0x33b64c08ced1261))) (q (q (w 0x1742811c4e51b59 0x409634486870d6e 0x46a813c2b11aa9 0x7c08d502980b2) (w 0x84c108819303e2 0x364e6c9823c8327 0x252815c2070471 0x219a04ac375068e)) (q (w 0x21bc43588691ca6 0x40b60dd879e9ca7 0x1f4a60ec2b71839 0x51a817c1e903b2) (w 0x1bcc3c845078a0e 0x221445e835f1e02 0x21d41af8fd6a063 0x29da818d031145e)))))) (q (q (q (q (q (w 0x19d44bb4a7789c6 0x40d601387d2a067 0x1e4467481dd1e1d 0x11c5b750379852) (w 0x53c7cf503982fe 0x40d20a7ccc70776 0xd7c17282e71c0e 0x339e6738b769f3f)) (q (w 0x3c046748fad16ed 0x2ddc0f487d299d3 0x12c1154fad9fa6 0x39267248884a06b) (w 0x1e6a5a8cb510aed 0xda461481e903b2 0x40f645e903b910a 0x1bcc5bb81e90f35))) (q (q (w 0x1bce44288bd1e02 0x3ee64488fb916ed 0x3eb2101c1b70405 0xd7480a4fad9e02) (w 0x2084470901d0a86 0xc9c1b6837506f6 0x30bc6108576a02b 0x1c3c3998c429843)) (q (w 0x8166518204a07f 0x1d82654c16d1951 0x33a445f5041a07e 0x3aec6734ce9910e) (w 0x339e43b88af1e02 0x22ba75dc1e916ed 0x27bc45c504393de 0x106425a8698a08b)))) (q (q (q (w 0x12e225ac77f1022 0x401c7dc4bc5978a 0x138c2038a7ea08f 0xc6e18d8686880f) (w 0x21a20a7c75d029d 0x29fe43588551336 0x412615b90410771 0x221a825c1a30dd5)) (q (w 0x22fa826c8891f9e 0x2d0a827c8c11f9e 0x3e52514cc171452 0x5b48024b439fa6) (w 0x41462718e24a00b 0x2512809c3192025 0x25162e2832503ca 0x414e44f899b11a9))) (q (q (w 0x3cfa82ac3491f9d 0x415e46188211fe6 0x23ca7dcc1eb1f71 0xd4c1a488c11f5a) (w 0x41661aa90569f5b 0x415a82dcce911e1 0x417667883b90692 0x2222628cc510201)) (q (w 0x141a7d6c3551f5a 0x29f44a88ea900ea 0x211419d824f04aa 0x33c3e6424f9e02) (w 0x194c224848484ab 0x169411545078c9e 0xa3e147894c92a3 0x3d32012c45b0049))))) (q (q (q (q (w 0x8747f2494d863e 0x37666ec8ec49e9b 0x3052762c3651675 0xd1c7994c15806a) (w 0x3b7e2818ede9e67 0x268a0e9c00503a5 0xc945c34fe58b12 0x28461c28a10970f)) (q (w 0x3dfa051c4650145 0xd841274f7f82ca 0xd862638dce849f 0x173a0e3c5a1038d) (w 0x17ac2ed45cfa01a 0x2f5e4dd8bd68bb7 0x1b0a051c0a30ca9 0x3bda6e7ca452046))) (q (q (w 0x32a2806c581150a 0xbb465082050e5a 0x32860ef8b76840b 0xf0259bc30b166d) (w 0x417e0ba8a191966 0x2bec50889bb029d 0xcc2b7414f83fa 0x7bc1744033806a)) (q (w 0xdb46655061819e 0x17e43278c530fae 0x1c0462b4ccb8c42 0x305c3e3880d0766) (w 0x338c42b80db06ea 0x332c42981eb145e 0x21ac2c78621056e 0x159434883b51ca6)))) (q (q (q (w 0x394e35b88ea98af 0x14da831c67510cd 0x218c1ff85131ace 0x418a6b3cc2b0982) (w 0x5f427f8d670b7a 0x3abc42e8e5310ca 0x163c6654c5798ae 0x144c6fd4d678552)) (q (w 0x419e43190659562 0x3abc729885d10ca 0x214c1ba8d6710d6 0x2cec1af836910ae) (w 0x315e4368c57109e 0x1e42834cd672065 0x19d44bc88bd06ba 0x23048178ce2a0d7))) (q (q (w 0x41ac4109055130e 0x28b462b80d320d2 0x28b662b8e6701a6 0x3de2589c6b71625) (w 0x28b45898f7981a6 0x1a441da8c570592 0x315e6d69062945b 0x2914831502f89b2)) (q (w 0x1a441da902f0d86 0x18bc1618558a05f 0x219c2ba90698cb2 0x16cc79386850cea) (w 0x28b44368869205e 0x41ae30885e2a05f 0xdb4629c61918a5 0x64c2fc82ff0afe)))))))))) (q (q (q (q (q (q (w 0x30644e68405117a 0x19d44bb8975056e 0x30ac2c080d305d2 0x3edc733821d09ca) (w 0x6a2516d02f145a 0x3dd4174506d9cce 0x28b483680d320df 0x1a441da810f205e)) (q (w 0x43a516d02f043a 0x3de4836c6911626 0x8741da902f145a 0x370a817c86f145b) (w 0x23142a185f506da 0xadc174897b18be 0x26242c080d30352 0xb2458984e51856))) (q (q (w 0x150e7338691076a 0x64c2fa8c530afd 0x10144e69015118a 0x16042db897b056e) (w 0x6a44c482e90d86 0x34c4e98a4109c2 0x1a441da906d1306 0x40bc2a18e67043a)) (q (w 0x136c0874193945a 0x64c4c645438d22 0x2b244334193945a 0x2a4c33a8e6d139b) (w 0x2c4e6da9062945b 0x218a516ca2d10a1 0x28b44374c539d12 0x19d44514a2d8326)))) (q (q (q (w 0x13840d48fd918bf 0x40567338a2d0326 0x40542708fd91155 0x41280aca2d0326) (w 0x40544548fd909b6 0x1a441da8193145a 0x15947298a7e820b 0x64c62b88688327)) (q (w 0x419c42e419389b2 0xdec2b28a7f1d5e 0x28b60c9886510aa 0x19d44358df310cd) (w 0x2b8c67882b710a6 0x218c5588811135e 0x64c4328a2d10d2 0x64e42a837b1fea))) (q (q (w 0x28b63ae8d4b10c5 0x27320c9c19310dd 0x3acc42780d90cea 0x219426e885d10c6) (w 0x21541bd886f09b2 0x21424e6c19310a2 0x21bc4e681931626 0xba20c9c10510da)) (q (w 0x2736069837b1dca 0x23bc15b8de111b1 0x315e08290331627 0x163c6e18d851c4d) (w 0x892477c8ef056e 0x37240e180dd1762 0x1d844dd873305d2 0x7f41548d7b0eba))))) (q (q (q (q (w 0x2ec46c288c09763 0x273462b88ef11ba 0x34c61684e1020a 0x19d475c48ef8326) (w 0x54c65a49cd8d22 0x13ac223848105e6 0x26ec2fc868f0caa 0x1d8c391875f13b2)) (q (w 0x28ac34b861d0d32 0x22f20a9cae30eba 0x3bdc4978153139e 0x20e43ae8c1917ae) (w 0x3b4c33a8ae312ea 0x394c4e68c2d056e 0x111e729903301a6 0x111c6e78f8905d1))) (q (q (w 0x1a441da8e5311de 0x43c0c980d3020a 0x8740c98691076a 0x8b42088654888f) (w 0x1ee439987230aa6 0x7343af87610ec6 0x3ac444644118bea 0xadc2088f991ff2)) (q (w 0x23bc4e788c491df 0x3064810897b1dee 0x26244cd89832046 0x34c729884911c2) (w 0x874223810f1ff6 0x64c0828691076a 0x228c41c8aa2820b 0xcfa087c0d30cea)))) (q (q (q (w 0x13840878db501a6 0x212455188aa821f 0x414087844781a6 0x64c7bc81058326) (w 0x418a082c105131a 0x18645dc410f864e 0x29742d689bb0327 0xadc5718a7f0eba)) (q (w 0x23be42a837b0c86 0x296442989bf10d1 0x23bc43586b713ca 0x36416f884f06aa) (w 0xc94428830f10aa 0x214a4e6c4d9064e 0xd241a988571e7e 0x29fe35b8a4890af))) (q (q (w 0x273442b88ef10d6 0xc9442884d9021e 0x21a2087c30f064e 0x276457d868f1b5e) (w 0x3d5c3ae875f1376 0xb7c427835509fe 0xdec192885101b2 0x23be187832710aa)) (q (w 0xdec15b8a2d15c5 0x27924e6c86510aa 0x21a44df885303d6 0x214c5168cf0937f) (w 0x273443589bf1be6 0x19d443388ef10ae 0xc94428810f10ca 0xc3c193885506f6)))))) (q (q (q (q (w 0x23be255855e821f 0x43e193810f10dd 0x195427984750a89 0xe5c19b49bf8d1e) (w 0x3cfc4108eeb066a 0x26fc2fb85f91186 0x1a6434b850d0c3a 0x28ac5eb89d90e46)) (q (w 0x1d7c3b189bb0ea2 0x24841aa8ae30eba 0x1b0415b837b129e 0xe5e1da86430d22) (w 0x14143ae8c9f0a91 0xe5c445905d0336 0xed4164837b0d82 0x169c15b86430d22))) (q (q (w 0x21140698ea5126a 0x25e44c6899b1302 0x8621cbc8df1e36 0x96468885e3052e) (w 0x94c64d8d1884b3 0x26041ff825906d6 0x180c8018b290b02 0xb0c1758007126a)) (q (w 0x3dd44b183f907de 0x237c06988450966 0x7e480d8438937f 0x1a3c30082f115f6) (w 0x28ac4ec86990d2e 0x33c43ae875f1376 0x147221cc37b1242 0x331c0a4812107fe)))) (q (q (q (w 0x1d7419b856f02f2 0x1d2c4dd87530e02 0x7f45088eeb0e8e 0x3cfc4c08f4d1042) (w 0x24d421c88c31be6 0x3aa42ea86030e7e 0xd544df84f30a06 0xdec4a788430256)) (q (w 0xe5c4c3898d0a52 0x150c34888df0592 0x26020a4c0d3076a 0xd7c5948821029e) (w 0x3fa416189fb0c06 0x222c28284b31eea 0x263433a89790292 0xb242948397130e))) (w 0x297c46f854306f6 0x253c069830d0646 0x414087886d1086 0x82c691076a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2150098839976533167854894152990724),(7,10920940892388331929605),(13,126033025614159698469126149),(18,125357748953229),(23,3246906210388495507463),(25,196819561537543),(38,49186790657690541945617043362045624329),(39,65288783381669163501232261),(40,58337459959424590292328581),(45,65289410679056260041703569),(47,756688309946753156),(48,900803498022609028),(49,900812294115631236),(50,900812294652502148),(51,900812294652559497),(59,66498484090646673965162644),(66,14942214005766452543494),(70,869292046204256390),(74,314470925933212748697324224541),(75,1121517266648899732),(76,95668115996806),(79,7140101456227307312058351917121553),(80,111225344864159679268397065),(81,4103490942106170473622198015292821898514333702),(82,1062181872851422762905601449992),(90,338961118958637128352603013206372330578073),(94,1950072933779144723),(99,19948530528350729278636036),(101,9371774746894181539966),(111,1396146123604959251),(113,1396148323769114649),(118,10256777044239291965458),(120,10604445847),(121,12215107735),(130,69827041959960),(132,977381735259152537),(133,109961968525449),(147,103366643761308),(158,10604470301),(165,12986944727638819987479),(168,84628054283725385901481992),(169,170621457198656996921343171834960120134760939208949805),(170,126940679326662691903455254),(171,103366643687583),(175,10403119255),(176,38386973837479376075546649),(189,125905155670140),(195,8560329690579020873893),(196,1947304459941199242945950717706246),(197,783714856385847430),(200,869290396399902854),(201,11438026287814514556983),(209,2629913),(212,136904566841478),(217,13208337187766832242723),(220,15237276342003666550819),(227,71946554610135212425623432577906188313),(228,257522661737771761182796259363),(231,11611177117),(232,247607956756579826726766428164),(233,55616971036922052972101768),(246,129757741424773),(257,10847144907794861588519),(258,1814684258617312769603188347191634078900633397448000208902),(261,7010586999660439797894),(266,819750800968704162),(267,1035923583082487970),(268,1035927981531660455),(269,1035927981531652258),(286,574464631308560197744541761668),(287,8560230603689764896913),(291,1153061708312830135),(293,2292174757820739162940200003551238),(295,614086268573506955499283841144),(298,89070710726780),(300,584378731420946396319946408099),(304,128655344099495),(325,105015240040582),(326,633902075796053851399440351440),(327,100067035119783),(338,13577312601638340780073),(349,11806425167262682415121),(350,11806208965891655467037),(351,869292046472691846),(352,1085464828586475654),(353,15705350341),(356,139653010686105),(357,9408960980013569802374),(358,9445818464105129156753),(363,58337681405931764137042073),(366,16711745608),(386,6789226070776595603479),(397,1153058408301519001),(415,1031425481013100584),(432,314466089639638481469643603976),(452,1720444883153936415),(458,869299743993495686),(462,77380144655277889642823814),(466,1040434330542137494),(469,1148522920890466438),(473,628931575259332240216985731235),(485,38386973864488879077679129),(499,1459208065542299652),(500,1459221259950268420),(505,8707908163812029923461),(507,7969849226587675009158),(512,179226167279687),(513,179227241021511),(514,1638599),(515,9187564039926101377176),(516,1884359),(518,871613154393567495822410063941),(520,794791661212995920788770365481),(536,75264155680196998796443784),(541,58337681405931214381228185),(543,12953551001),(544,1917132),(547,101165338427432),(551,128452353245149422426816524),(555,1044961022464073892),(561,96718677764131256136867865),(566,408551647433832443026168086536),(567,51509167028039284333773623038140612612),(568,15237447505730830000153),(569,31133566489232894494957609),(578,12396644407632368042000),(579,12396716465226405969936),(580,12396716473473078755344),(584,38387453524891685003911241),(589,1008921229187940496),(590,1080978822957408400),(591,1080987069898653840),(602,71780887895923248648402310562729615368),(632,1860038329325281306),(643,7464758664006427647793953608433680),(648,1720444883154198590),(655,14462814860124271362078),(656,12913288357382577635358),(658,15034212510),(659,17047478430),(678,14020088508100255383581),(686,8707908163811694452905),(702,9187550532425552830630),(706,3137889),(743,326709790674996935387105156864494510817416),(749,15495773987504701005869),(755,119687825596956837415600194),(761,11806488226453558517792),(776,131957302001836),(778,1396146123537932310),(779,140754200338601),(783,153826074712310752356334116195437035700228),(789,13503521126143666995246),(790,13503584177088541573166),(798,1080995317913796782),(799,1144046262788374702),(800,1144045712696983726),(817,9408924973208125759665),(820,14020088508101597700156),(838,1153058409174204585),(867,14351864145614343290884),(868,224496517633718386492145986908729745885438107503951876),(869,14499438098204019703812),(870,1825580282690812405835944039596036),(871,14647012050793696116740),(872,16711491737),(873,14794766178158820032578),(874,14610172612439680614406),(875,15089733908562725355524),(876,732911888655544944574027079688),(877,14351918195407746891782),(878,17248616520),(879,2892119),(880,3481897),(881,3514653),(882,3547417),(883,1860034479021023257),(884,2760969),(885,11806488200064876650521),(886,3219725),(887,1211510086036922372),(888,3350797),(889,1026923526088917020),(890,14462598659850004201478),(891,1878052727834763290),(892,14794640053176776130566),(893,15237506060223909421101),(894,15089787958356128956422),(895,3481929),(896,3481959),(897,10219793473103403728900),(898,1396207702229082167),(899,1744450650320982405170890815881220),(900,3252503),(903,3449113),(905,3514649),(906,84628386370159656615223316),(907,3219739),(908,1058441031329284259),(909,3350811),(910,3416349),(911,14499618272979467206722),(912,3547421),(913,3481969),(914,869299193969320086),(915,3514697),(916,3514711),(917,6287740115727710018373574700695556),(918,3252519),(921,3449129),(922,36574175336292354722398233),(924,3547433),(925,3186987),(926,12138353934861957513224),(927,132506990715081),(928,3416365),(929,3547437),(930,227052842434582),(932,31434100636496944452255752),(935,3547447),(936,3383611),(937,3416379),(938,3547451),(940,3350847),(941,58337681405925716353327257),(947,176480139853886),(948,3252551),(950,3252549),(952,15705145479),(956,3449161),(957,109962035494984),(958,92369849450536),(960,1085473624947933318),(961,855787295844180131),(962,14610298737421724516418),(963,11806208975238712369193),(964,15053020595190753755202),(965,139648849444990),(968,136901815623828),(969,3383639),(971,12654903335411828588576),(973,125355198283876),(975,89070911914012),(976,126454709911654),(977,140754199969881),(978,14757827656764711682078),(979,10872717398),(980,12949965645805820968966),(985,3514721),(986,100066430844982),(988,3416421),(989,3449189),(990,3481957),(992,106389641527147773028442129),(994,3449191),(995,89070643478552),(998,10872717436),(999,123156175028320),(1000,1085498367584018630),(1001,131952268050544),(1006,812122821726079750340384202820),(1007,8855464068462991482920),(1010,1148520721598988442),(1012,3088753),(1013,109961364316249),(1017,12885729344),(1018,1148547663124029610),(1020,37782916796574630708518941),(1021,77077913394053208400593041),(1026,846779545894019228),(1027,77077913344507014825640081),(1035,12215083159),(1040,1523770),(1046,11806208973589176516653),(1067,69216611649737396645765144),(1072,15237406969484752117785),(1087,124825391300854247319855129),(1098,314467902216697652273805131817),(1102,1121523865061089449),(1115,11474446824332237398038),(1124,792349330744358327469119741977),(1129,136904701190297),(1140,128657692524572),(1141,140754200305848),(1143,127558718095509),(1146,846777896022515845),(1152,12986944728738331992096),(1162,756693258285949060),(1172,9445854494552153989304),(1182,127558852591751),(1184,15680200859556904206344),(1186,9187509982984530083992),(1188,1121502422369615930),(1190,106113879220377),(1192,89464975272481545563455496),(1194,828762947555868816),(1196,1148524020670529670),(1225,792356587398734402421600559159),(1226,83571004678233),(1227,106389051204313617468227613),(1228,106389641527145573267013661),(1229,4685981958109330333737),(1230,13208377720715449131055),(1231,12618009843414642122777),(1232,11342749830),(1233,13208364209916567019561),(1234,136903694819497),(1235,9187559540175770877992),(1236,1148522920622030982),(1237,227061969379350),(1238,2150158270771006118228631549427716),(1239,3547457),(1240,1582191373794258791636246970105860),(1241,25942680003081725013854013281011702741382419578886),(1242,2629929),(1243,176479737282648),(1244,1153058409979240617),(1245,3383607),(1246,2629943),(1248,869299743725060230),(1249,3383655),(1250,140754200363177),(1251,15369281670),(1252,140754200363191),(1253,9445602264933595480233),(1255,101166680801414),(1256,140754199969945),(1257,140754199961753),(1258,17046683749),(1259,11806353092076257017881),(1260,3416445),(1261,3121473),(1262,140754200436905),(1263,176480139984958),(1264,11806353092076257116185),(1265,17181909145),(1266,1121528813735747748),(1267,93699130181673592589459481),(1268,3449175),(1269,8560118009301034098824),(1270,106390084249006641569333277),(1271,132506722279597),(1272,1153058409979322537),(1273,77380440019362448849567784),(1274,136352864641096),(1275,487302628425351562695454515688255405555718),(1276,12550701213),(1277,12617810077),(1278,1396151622572630038),(1279,10330793722806957973526),(1280,10330901836139807842326),(1281,77380661380303428462518344),(1282,1148547113166889158),(1283,12349374617),(1284,38219848633798577357894618489110904872),(1285,1031417234474451076),(1286,1724930340235698198),(1287,3449143),(1289,4685896380920317272089),(1290,136904768422041),(1291,1630311),(1292,96718234826097956214775833),(1293,106390158035981836896362528),(1294,111229772159303515055644720),(1295,1589822351414583318),(1296,13909340484717530103846),(1297,129757741818020),(1298,8523265057397478129798),(1299,3449209),(1300,38387564200851427451019326),(1301,3383679),(1303,125906632245421),(1304,38387564232380474274332752),(1305,38387564223370525569056809),(1306,314470926117851349313292787760),(1307,15906676909),(1308,3121521),(1309,129757741351061),(1310,125906699059334),(1311,89464679944441726964629529),(1312,16712007833),(1313,2892097),(1314,1153058409308528824),(1315,136904701305001),(1316,1153058409979617496),(1317,176475777458198),(1318,2398355985748178763798),(1319,26296534932603932728623129),(1320,127558718529700),(1321,2150158270771006118235229424582662),(1322,500914421643819640010762882085025894088710),(1323,217896187293743957622208512008),(1324,1153058409308528856),(1325,140754200232119),(1326,4685968426419526008880),(1327,101715094208552),(1328,101715093749800),(1329,905324690440110216),(1330,72846340790327503503016072),(1331,120960776175769),(1332,16644571200),(1333,105563988983872),(1334,129757943210185),(1335,125907034898605),(1336,127558718398628),(1337,125907571646628),(1338,94568872706092),(1339,1121522216397775032),(1340,101166680973460),(1341,869289847181066376),(1342,136350314561656),(1343,1121528813736173784),(1344,36574175403855696391118880),(1345,1121522214787023001),(1346,136904768561305),(1347,102258675392541),(1348,103366442426531),(1349,594281344819634413499311063176),(1350,828762948092846230),(1351,127558718169252),(1352,7010591510957722460310),(1353,100616656674968),(1354,9187491964736656031880),(1355,2576128492272046993798200480104454),(1356,136904768561336),(1357,12953428137),(1358,91820294979716),(1359,1148524020201087126),(1360,36573843362462369485029408),(1361,101166412365958),(1362,89464680079549716725309476),(1363,1153058409308422345),(1364,136904768299161),(1365,1148519072331456662),(1366,1148554810352140489),(1367,103365704179860),(1368,1720444883154165822),(1369,103366643630143),(1370,9187307297360724541576),(1371,869297544769233046),(1372,136902688121001),(1373,9445881514501187559607),(1374,3137917),(1375,136902688047273),(1376,101166412439686),(1377,1031445275444060308),(1378,7969714102104837243016),(1379,1148520721666203798),(1380,125906430795924),(1381,1008900880973963325),(1382,837737704774410285),(1383,101167351906367),(1384,111225861386506744800010320),(1385,106390158108042179981795401),(1386,13208440776058034642985),(1387,111225344855152483302244369),(1388,111225344855152483302383633),(1389,2892105),(1390,1085496718383685828),(1391,209460656390166),(1392,1085496718383702182),(1393,11806488200064943972400),(1394,1035937872303824921),(1395,1085496718383702214),(1396,1148550411634647240),(1397,127558718136453),(1398,127008962584740),(1399,10469974044),(1400,106115422945444),(1401,106115422781593),(1402,1121528813735911608),(1403,31133566390147654909009961),(1404,20805238791),(1405,1396172513494884393),(1406,1693419987324706841),(1407,15237474524030059487254),(1408,1693419986854944809),(1409,36573843362444225194147860),(1410,12483518615),(1411,1396148323769245737),(1412,89464347790447414392070149),(1413,125907840114851),(1414,855785096552456355),(1415,1062976521021759652),(1416,140754200305817),(1417,37886689592892520061553273762077966377),(1418,84628054328766330044620820),(1419,1153058409174204617),(1420,106389641527147772021833753),(1421,2109588490735310581555671108599816),(1422,1080925489193361433),(1423,1414224295399751739),(1424,11806208975238779346969),(1425,11806208975238712238105),(1426,106389641527147773028802592),(1427,257511175503540295367609548808),(1428,1085497268072390820),(1429,125907840041101),(1430,125906699264148),(1431,125907034931369),(1432,257511175429753319072771342344),(1433,140754200232089),(1434,299612925157436709689146867741),(1435,127006345191593),(1436,1445712109395959849),(1437,12617973917),(1438,12617973913),(1439,140754199847065),(1440,140754200043673),(1441,75264487554935696261357680),(1442,299615645498825792032363225113),(1443,299615645498785259636723654688),(1444,106389051208817216625811481),(1445,13208332683068834390054),(1446,1396163717401862169),(1447,828762948092846232),(1448,732932442903541832069157298184),(1449,1121528811319918761),(1450,101166680932509),(1451,1582191373794443236556237485244420),(1452,1121528813467541688),(1453,1445703313302937625),(1454,215421214094099937019488895001),(1455,9187383881097264046233),(1456,869295894159401108),(1457,299612924825291730821159657504),(1458,17046683769),(1459,812120101421584147896101642248),(1460,1013420430231576724),(1461,139653278580861),(1462,70729171052472615723876506),(1463,217897094172621145327458762760),(1464,136901949841558),(1465,1085495068914647213),(1466,76775977033002737227792568),(1467,102815948374164),(1468,139654620758141),(1469,869298093518258324),(1470,74961665948353913049776276),(1471,2941225),(1472,1337626270846468134),(1473,11474271148208413655048),(1474,217903743338447527280149446664),(1475,1121499122895134844),(1476,1143983580557942809),(1477,12138380987250208456726),(1478,257519941175138855090450382916),(1479,1148550411701772486),(1480,1540314091594899526),(1481,8781695123063833411648),(1482,84628054391824420939399176),(1483,12618009845614873600070),(1484,1040434329870999715),(1485,131403183644834),(1486,132506520756425),(1487,111225344855152483302449200),(1488,1080989263283986477),(1489,12953510045),(1490,1697905443869343766),(1491,96718234970215894344900633),(1492,1035937876733272169),(1493,99139185693987379016704008),(1494,1540314091997560919),(1495,11585037197538614534189),(1497,170434436194342),(1498,1008901435361042528),(1499,812120101089506725772176728089),(1501,886403455692537632953221963817),(1502,13577880060690558484528),(1503,1153061708111863998),(1504,1052318856164314291355876393040),(1505,767592948843667964506981982230),(1506,465527381592430225288310881750785798045702),(1507,13208440776058034790470),(1508,12752183431),(1509,140203706007647),(1510,89464348038150891455676424),(1511,1396163716931960857),(1512,13208440776058035019814),(1513,77077913200372033326022816),(1514,136902151209108),(1515,1860020734655848489),(1516,8855234388183685071007),(1517,1153058409979633880),(1518,17281749012667219031494766579553607688),(1519,11843206029682604670984),(1520,140754200363209),(1521,111225344855152482161532973),(1522,89464347821972611783745544),(1523,27038940035551093305113510616247447296829231792132),(1524,10957874945921974403120),(1525,111225344855152482161369129),(1526,1932092624492609558),(1527,1400667868462891030),(1528,314463368523481624088825462792),(1529,1582191373794258791633498526580740),(1530,140754601893951),(1531,99136086609449551411879961),(1532,1121524408642224200),(1533,1764762774112797123438590556241924),(1534,1153058409979633848),(1535,103366442459299),(1536,1116981778567045240),(1537,2695465),(1538,742796666782169733297973993489),(1539,3122224120148755144278218918196238449356472324),(1540,89464679944432381115793433),(1541,84628386437713650757304337),(1542,2150175607069896720337866078683142),(1543,10921224649951181832200),(1544,13208337187766832390185),(1545,2292179711696442697310855957446664),(1546,3763460089245669244944),(1547,1720444884228038718),(1548,1121523315909402808),(1549,2576128492272047016320048250077190),(1550,38387564200831634563891241),(1551,38387564200831634429665328),(1552,61149538700571441563366353491154763824),(1553,1724930340235698246),(1554,9372026982013452738758),(1555,136902083813440),(1556,136901815623844),(1557,136904768684215),(1558,12349243453),(1559,1121526065091354788),(1560,1035923583082487973),(1561,75264118602047520544956566),(1562,28413003779731519931858964),(1563,128656552149046),(1564,1008892082800304153),(1565,12819038359),(1566,101167352037528),(1567,101167351922727),(1568,1080995318115123374),(1569,49187115374348156415745987398179430408),(1570,11806353092076256993309),(1571,8782738975627823879990097253441544),(1572,2271892346101135253292025345753104),(1573,172880391634971897449285331096375063085062),(1574,128656552230976),(1575,1153058409375342775),(1576,693303852728149318016837033992),(1577,45943867127314020116799512),(1578,1720444884228038750),(1580,1157562001888378944),(1581,1148554809546907849),(1582,101166680875132),(1583,125355600879656),(1584,11073978412),(1585,1121499673590202412),(1586,1121496916891770939),(1587,14093884491596093202491),(1588,846777896626495621),(1589,124830151204862000592543799),(1590,17047478427),(1591,25636626511),(1592,210015244001311),(1593,11806208974139200757801),(1594,11806208974139200626713),(1595,10921269685947455553572),(1596,1585320401054588960),(1597,1657386792259280944),(1598,11007066173),(1599,140754200109240),(1600,1261056276323049479),(1601,89464347903035205851840537),(1602,11806488200064876781609),(1603,89070979162136),(1604,11806353092076257107997),(1605,9372067513853228417064),(1606,84628054292737532555853841),(1607,106115490046116),(1608,864785694038827049),(1609,140754603065407),(1610,103369946803080334313971775),(1611,84628054184644544429195281),(1612,15705145468),(1614,140200686051494),(1616,102815948415124),(1617,10920940892388331905032),(1618,11806208975238779363353),(1619,89464348029139843910148101),(1620,119686534126683053747281926),(1621,89464347821974261319671843),(1622,540417582215828345356596821566431277760518),(1623,1860035030454681622),(1624,84628054328761381772492817),(1625,6346436628220253446184),(1626,564532698138107373520033136656),(1627,15369281580),(1628,106115556016156),(1629,11843278096073809510408),(1630,1008910226822627356),(1631,11806208974137992618001),(1632,594245072691046850945888796688),(1633,1720444884026351671),(1634,1071984270166646947),(1636,71946574860353840919886549875855400968),(1637,3732416491514292774933750411034669),(1638,1153061708514549982),(1639,210022760964190),(1640,119686534117683002794442758),(1641,111225344823623436009480237),(1642,4685981958108927680553),(1643,9187343342102675169341),(1644,140754200363233),(1645,1148554809747972280),(1646,4685909891718998056985),(1647,4685909891718796730393),(1648,703177749821822150881258446868),(1649,136901479923860),(1650,900808995915759644),(1651,842273189500649500),(1652,1035930725477875740),(1653,3247018808627060588566),(1654,69521684250037466046447688),(1655,38387564200829984826531862),(1656,11806479192865823367209),(1657,8560329690579020873890),(1658,106115221397652),(1659,1121522213578973341),(1660,6004209792437798451035541013176328),(1661,49187115535280360932369464942370430984),(1662,1720444884026662999),(1663,54503135050321405615291169881274523656),(1664,828731055275483176),(1665,2892057),(1666,89464348038150891925479432),(1667,257519941175138855090450382856),(1668,14056927951404959334448),(1669,2576145825246207174060566898851862),(1670,9445881510099382755490),(1671,36573474423075646063558681),(1672,1058448727910678691),(1673,100616455266454),(1674,84628054184646193965113349),(1675,2941239),(1676,33249297426078882578489385),(1677,140754200232129),(1678,26598397344520481106198536),(1679,9408924976504311513222),(1680,102816686645417),(1681,1153058408301600951),(1682,140754602934383),(1683,140754602549415),(1684,136901748433065),(1685,3023169),(1686,11843318661460032880688),(1687,18777536198219978401174215792364224537),(1688,309519165813032273039031902240),(1689,11806353092076257116191),(1690,2048741269480400219812491260272662),(1691,299612925157369155694736310301),(1692,1661888742619406406),(1693,3800421132487614578713),(1694,1860043827621445670),(1695,31133086873886977576738838),(1696,140754200355017),(1697,15495557789980689825824),(1698,136904566972564),(1699,41376075482247446975263051255745536073),(1700,31132238211059700178690080),(1701,1860056471602651198),(1702,84628386433217747979804692),(1703,26599578080260235085398024),(1704,12349243429),(1705,31435650307131915578294289),(1706,111225344864159682825420845),(1707,127558718398627),(1708,111225344864155832655814697),(1709,140754200109225),(1710,5192928279889528504252182466789408),(1711,1153058409308160169),(1712,1153058409375408312),(1713,1153058407294894249),(1714,1860038329056813126),(1715,3732416491514292774933198105059369),(1716,314466089639638481471992438806),(1717,129757943210201),(1718,140754200436937),(1719,12618009847264073670681),(1720,36574175403855696256901152),(1721,140754602934335),(1722,136905037226185),(1723,106389641527148872540430368),(1724,12617678885),(1725,11806479192865823391789),(1726,106115154419876),(1727,140204444229785),(1728,140203907358895),(1729,1121528813735936164),(1731,13208440776058035019846),(1732,812122821726039217393512292360),(1733,38387564205356125449076774),(1734,16711753897),(1735,106390084249006641569308697),(1736,111225861386506744732852297),(1737,574464631308560197744541761685),(1738,217897094246462164817825415176),(1739,12617996333166656479257),(1740,15369576617),(1741,1153058409979617464),(1742,1153058409173942441),(1743,1153058409173934249),(1744,1148519072331473055),(1745,12618036865563303157782),(1746,272378244514546306219145355289),(1747,29319919527920164951162950),(1748,140204444418241),(1749,11806353092076122742801),(1750,1121523316177961144),(1752,118757188673605),(1753,7969862735736215904406),(1754,1121522215793655977),(1755,101166680973469),(1756,140204444491929),(1757,140204444623017),(1758,1148554810352271544),(1759,1860056472676524094),(1760,140204444623049),(1761,38387564223371075928965168),(1762,10330847735215691055112),(1763,257510268550921167363928932360),(1764,11437445230550092947478),(1765,38386973864503724363726880),(1766,860287595661549730),(1768,1148554810352263366),(1769,188569935462422),(1770,127558718357541),(1771,136904298733752),(1772,9187564039926101622977),(1773,1148554810351878313),(1774,172881887523589297107181947861687311925254),(1775,9187316311155169304637),(1777,1661879945452511254),(1778,11806353092076122800153),(1779,12618036868861905264713),(1780,1148550411634647238),(1781,1459221259950268425),(1782,125907034775613),(1783,1121526064956678313),(1784,1085493417231065254),(1785,132506655170733),(1786,65288783480748355504734344),(1787,1148550411701772454),(1788,22972247214591635689095172),(1789,14130669884555758592073),(1790,106390158035981287140098077),(1791,74960116210164944627499156),(1792,3800421132487614603289),(1793,93700237207002643710795817),(1794,11584834533905108541466),(1795,125906699354275),(1796,9371783744745506840637),(1797,84628386370159656816549908),(1798,11806425149670295044137),(1799,1121523315305283753),(1800,108312969625734),(1801,628948804444721803116758360198),(1802,1026882844763127853),(1803,792349331961843436333950115868),(1804,1085496718316322982),(1805,990902432094724249),(1806,84628386370172851560062996),(1807,13208377724013984391206),(1808,38386973832960382815485977),(1809,1080973869852729385),(1810,1121515067961434281),(1812,1157562000948854848),(1813,1157562006384918640),(1814,1144003376062832766),(1815,1153061708514181295),(1816,1067482317055287450),(1817,9482747939263225921600),(1818,14093884491596093153335),(1819,1157562000948772928),(1820,1157562008532287552),(1821,1157562001888510016),(1822,1157562001754292288),(1823,8412580083305594781745),(1824,8486367059600433004593),(1825,990910678767403141),(1826,905319193217540233),(1827,131952738082928),(1828,9187505472237002850332),(1829,14093884482798926389303),(1830,139649319477374),(1831,1117023015085121656),(1832,1720444883556638767),(1833,136905372737720),(1834,127558718095469),(1835,1616840650576674838),(1836,309517654397539374763851620377),(1837,1044961022195302549),(1838,1044961022195466404),(1839,7084252354570109820987),(1840,12349374621),(1841,309519165960682791220285775897),(1842,10872856710),(1843,12349530247),(1844,684600475647549464),(1845,34156213174255431560331334),(1846,89070643617816),(1847,684603773108674584),(1848,91820294963324),(1849,11342749820),(1850,101167352037535),(1851,1860056471602659395),(1852,72544035579971646431961142),(1853,13023824702788266934294),(1854,15369281660),(1855,106389051208817216156344337),(1856,2535556245424471101235251376267289),(1857,2576175535807002408701627459674137),(1858,1878069771338743868),(1859,13208332683067894841382),(1860,4685981958111478079561),(1861,136904567234744),(1862,869297544769233062),(1863,1040457421292904614),(1864,1040457421293019305),(1865,1265547233580154912),(1866,65288783480757152201777297),(1867,1711498158918041660),(1868,9187564039927108141225),(1869,217897094246408121622296969236),(1870,812122821726079750339444654148),(1871,1042405963944572395698539233305),(1872,101166412365957),(1873,72544035579957352780800028),(1874,127008962584710),(1875,126455314186407),(1876,136355146989688),(1877,132507057823868),(1878,136904298733751),(1879,136905372541112),(1881,314474552489409750589858365469),(1882,1040432681274597528),(1883,38386973864488879211905049),(1884,9371972910221762240575),(1885,102815948243077),(1886,1085496718383685796),(1887,1085496718182088868),(1888,16644489270),(1889,869298094390616118),(1890,12953518237),(1891,125906699059333),(1892,7379517314305567694857),(1893,13540261456164526620678),(1894,84628386437713650757320721),(1895,869296445122871350),(1896,125906699182228),(1897,125356540403766),(1898,15369347229),(1899,12214640694),(1900,15302311990),(1901,9187564044322872467510),(1902,9445818464106941358256),(1903,9445746394416463216788),(1904,1396176911541395503),(1905,1148524020469555370),(1907,1031427680975953974),(1908,1260143204043472814577201588117687783630356484),(1909,1396185707433091110),(1910,812120101421584147896101838865),(1911,9482747975546706985060),(1912,9482743415871583944800),(1913,1116958684258836505),(1914,140754200354985),(1915,1080989268317118505),(1916,1080990369708310633),(1917,11275116584),(1918,15302197288),(1919,1117002666804453401),(1920,11611168925),(1921,15301845078),(1922,1867862),(1923,125359358976096),(1924,15302656096),(1925,2292179711696774707165239630397465),(1926,8855446054062535483441),(1927,126459139039334),(1928,9187451440589568508040),(1929,17047519358),(1930,125357211492416),(1931,11275280424),(1932,2941209),(1933,16643981413),(1934,16644866168),(1935,1860020734655774742),(1936,11842953824254979899400),(1937,594271669280497854515320791065),(1938,136901815509155),(1939,136904768544952),(1940,7010609527556194746520),(1941,1116985073611890761),(1942,128658431582372),(1943,9150670558377967132792),(1944,136902151209124),(1945,26296534919090384597655577),(1946,103366375317668),(1947,1148547113099509926),(1948,96717644530287597777657881),(1949,1720480069539602519),(1950,1396146123604926483),(1951,125906632155284),(1952,102263104741439),(1953,1121528813937238199),(1954,11806353092076055748637),(1955,103366375186580),(1956,100616321048724),(1957,1080987069898653871),(1958,1117019164847710249),(1959,828762947824410776),(1960,1148548761897123998),(1961,1589806406616612896),(1962,299612925157436709688140177437),(1963,11806479210458210877469),(1964,1121523316177813670),(1965,1157565308677783648),(1966,812120101642945084477399400456),(1967,11806425149670160785455),(1968,1117025214645706872),(1969,1116996073963200632),(1970,1058471819668201636),(1971,95118830092422),(1972,7969822186296669536391),(1973,8449581673792694198408),(1974,136350784594040),(1975,436961110308485313192465169904955302289428),(1976,4685909891719199416349),(1977,900812295525097609),(1978,136354811125880),(1979,16644350072),(1981,1116993324244476024),(1982,1116981778298609784),(1983,60453338465722316868493460),(1984,14094150211672099004481),(1985,101166076862597),(1986,12349243513),(1987,100615582810233),(1988,126459206475878),(1989,743183004729876541),(1990,103365704056965),(1991,12885893184),(1992,1121526064956907684),(1993,11806208974138261184544),(1994,136901815509140),(1995,8264916016938707460137),(1996,11806208975237772812317),(1997,17047683198),(1998,1031429880133353536),(1999,8855468582511939133552),(2000,977366891315003420),(2001,15301836921),(2002,4868332952793571112843185219928123),(2003,1867897),(2004,100616656593017),(2005,991318),(2006,1080932637562380349),(2007,7969822202789545296020),(2008,12349374485),(2009,8120967257),(2010,8892362086603887812806),(2011,136354743689336),(2012,69217903034436185089179676),(2013,136351791128696),(2014,132507057823948),(2015,16175112393),(2016,103916399198252),(2017,125905155440772),(2018,125907303178374),(2019,12282175609),(2020,37222765357876624705280241754222755976),(2021,1031447471044444256),(2022,72542928649196196112113708),(2023,38387564200831634429665321),(2024,1860047126223708198),(2025,1080952981548081264),(2026,594280736777470713157460123689),(2027,1121522213914599468),(2028,118759538106521),(2029,12618036870511575359561),(2030,707148714380460056),(2031,837769594772398143),(2032,15369281576),(2033,1071984270166769703),(2034,13208364209366676987945),(2035,1117018614286942328),(2036,74959193760347626012155965),(2037,89070442086428),(2038,136904701452441),(2039,38387453349228756997611561),(2040,136901815410841),(2041,1116974629257576476),(2043,837764093053476908),(2045,819724959491825727),(2046,1116981778029936668),(2047,1932097572362117152),(2048,101713147510824),(2049,129757943210147),(2050,118477608307068424572575750),(2051,11073323048),(2052,11342749740),(2053,103912170799148),(2054,9187559537972519706665),(2055,136350515789864),(2056,13208440776058034905161),(2057,1121523313090568344),(2059,1612349146718330947),(2060,131956764614768),(2062,136901479923865),(2063,136351053029496),(2066,616563661211475944365702447272),(2067,111225344864159682825560109),(2068,65288783422205408773832849),(2069,70124486763723117422739619),(2070,752191857950228508),(2072,75262532182057176959123484),(2073,131956697178224),(2074,89464347903039054343880729),(2075,75264118620061916168241180),(2076,217899512208781867314525159441),(2077,9187505470039321772060),(2078,9187505470034422366236),(2079,8539350060384003834902730238009352),(2080,6511109100018836792508005109407752),(2081,8892375604547849469996),(2082,1085495068913745964),(2083,842265492248133660),(2084,250478230436384092399212890167092812390408),(2085,10367642162315531624473),(2086,4868347804447264907406019033112604),(2087,4868347809282968185864535731961897),(2088,1121520015763759273),(2089,55012323470493675854413889),(2090,38388006967746290789081129),(2091,9150616450849195786268),(2092,614087475100948039991111925804),(2093,1035883993280905244),(2095,792333615151501756252408750105),(2096,125906430664837),(2097,125354527137816),(2098,4685936918815998287934),(2100,9482711952804116488421),(2101,8855509141299817447594),(2103,1117018614018506872)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472781,get4 s2472781 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472781 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x384a087c15901e1 0x17946ba4149927a 0x5e62028574829f 0x2f6a1cbc4e50591) (w 0x64c34b44398d6e 0x2b8c3ae89bb1456 0x14761bd85ad0327 0x150e15b895f11aa)) (q (w 0x61c4dfc5dd185d 0x312a4e6cc250aea 0x1a4c2b54a1186fa 0xfe406884b28d27) (w 0x3460688e42945b 0x1a525d8c20f05f9 0x28b453e4bb99016 0x315e1ff89629897))) (q (q (w 0x326e0f989bb05e1 0x40a64fcebd1e59 0xd7405f88212096 0x4140ba8c2919c6) (w 0xdec0738360998f 0x361627584b686c3 0x36be26884cb12b5 0x2cea6e7c5131d6d)) (q (w 0x32f64418cbd061e 0x7cc1dd89b50451 0xc3c5b8830306da 0x10e626c84389bc3) (w 0x29d24a0c9410e21 0x338c45f80db1d6a 0x3d40e181cd198e 0x12ca709c30f020a)))) (q (q (q (w 0x3642828ce31c22 0x394c81288891d6a 0x1f4a713c30f09b2 0x2d3c5518eb181b6) (w 0xc3c73390251ca6 0x10e44534ee589b2 0x3e52772cee52026 0xd7c59d4f7986d2)) (q (w 0xdec7ef88771feb 0xdec0738d689fbf 0x405680381ce9ff3 0x228444f8ff91125) (w 0x30f406d902ca037 0xc3c6168c291676 0x106a810c3550686 0x1e5a811c53915b6))) (q (q (w 0x73a3cbcb9709ea 0x22e44408f011f16 0x3c047b381ce9f17 0x3d9e41588b510fa) (w 0x21f4441804b06c1 0x2ed4565502d90ee 0x411a565c34313f6 0xd541a98d01064a)) (q (w 0xadc8208a18976b 0x30ac729858112ee 0x3652817c4d9061e 0x40bc46c8eb901ce) (w 0xd7c7a0502f82ea 0x389c3c885812092 0x87407a830f1856 0x389e26c80d9020a))))) (q (q (q (q (w 0x22f46e381f902a5 0x25dc77b8369056e 0x25d40b38439028e 0x3ae40738e011b2a) (w 0x12cc0128e2711b2 0x40bc44280d90a0a 0x132c41c869109b2 0x24bc082804b12ba)) (q (w 0x22f44f6903a82a7 0x2dbc38782a90f5e 0xdb45b880dd0202 0x144c1b08eb711b2) (w 0x132c0a989690306 0x24bc082804b12ba 0xd54379882082a7 0x54c7a0c34906a6))) (q (q (w 0x22f471f8cca82a7 0x39944e74e3f876a 0x163441c8a931c7e 0x25d44978e9912ee) (w 0x38fe19284d91c1e 0x39c60b8bed101d 0xffc71f88d91d72 0x3a64707897712ea)) (q (w 0x132c07a869109b2 0x2fb6192892f12ba 0x25d471fc7931bcd 0x132c6c78a470f56) (w 0xf2c410502f8a26 0x40bc4428b3b06be 0x25a42898325125e 0x4140a988a317da)))) (q (q (q (w 0x3ae475b43cb92ba 0x25a428986910796 0x4140a988a317da 0x2ed46ef43cb92ba) (w 0x19d40a988a30796 0x2864713888c82a7 0xadc81f87611092 0x136481284391312)) (q (w 0x1684187804b043a 0x4144b284cb12f6 0x1f321e5c153126e 0xd0c1738bb581b6) (w 0x13648128eb50796 0xc3c10e810501ea 0x250408043cb82a6 0xbfc06e8e1303e6))) (q (q (w 0x12c2658b711a8e 0x4140c1830f0b42 0x1d9c1dd49418a26 0x4140c1894106da) (w 0xaa459847678a26 0x338c46281c31283 0x1d9c44680d918ba 0x24dc2d0804b12ca)) (q (w 0x1d9e0828183061e 0xb9406d8e711879 0x25c43b3834305ce 0x41407a830f0796) (w 0x1caa1e5c15312f6 0x1d844dd8733194e 0x16841dc90390eba 0x2fb674981008ecf)))))) (q (q (q (q (q (w 0x14140a380250965 0x59c0ba888d01b2 0xadc3b3834317da 0x25ec26c84391312) (w 0x12c265892312a6 0x38044c180e706f6 0x25c23b3c93712ca 0xf2c470876706c2)) (q (w 0x24dc08289650096 0x34a4410436182a6 0x202c8138c67118a 0x361c4e187c50fae) (w 0x16644c183ff0c42 0x41407a8ee52026 0x22ac4b2893712f6 0x31121e5c15306c2))) (q (q (w 0x23146b2836d0eba 0x260c69483ff1a8e 0x132c7b88a471042 0x1d9e0828513064a) (w 0x20444d78c2d13c1 0x2e1c4108f8106ea 0x25c43b3888d1fd6 0x41407a8a930796)) (q (w 0xc944b2893712f6 0xf2e0a983611156 0x383c4c48a291305 0x2ed23b3c4d91d32) (w 0x35a41a18c2d1e4a 0x3fec073876712e2 0x22ac19283cb11c2 0x25ec082896506c2)))) (q (q (q (w 0x318a0a9c153126e 0x12da1b0c34306a2 0x60c7ff43cb8d26 0x1a4e637893f101e) (w 0x2bfc3b3c70b01f9 0x35e06b81469453 0x2592622c0e712c9 0x1d741dd4c5d969a)) (q (w 0x22241878f9e98c7 0x361e18790309ad3 0xd7c6148e071f95 0x332a709c883061e) (w 0x332e45288910562 0x359c81b835f110d 0x1ccc3b08a191b0e 0x389e18782b70456))) (q (q (w 0x5d41548cbb0781 0x15447138d691182 0x22d265dc30f145e 0x12c67689331ace) (w 0xc3c51781051976 0x332e66588a69977 0x1d840258ae5207d 0xadc60e83b91262)) (q (w 0x37146714ced861e 0x2c9c3b081c30e1e 0x12c0ba8f990552 0x33b44998d691182) (w 0xc0c17f80dd06da 0x16046658cbb03e6 0xc3c6158dad145e 0x2c9e08284d914fe))))) (q (q (q (q (w 0x2c9c1a183531fad 0x40448294b2782a6 0x233c32787d71386 0xadc4cd858f0c42) (w 0x12043954cbb8bf2 0x1ccc3918b090caa 0x1d743b087631376 0x236c2d3837b15c6)) (q (w 0x32ec4988947123a 0x1ed265dc2b70bf2 0xd7479f80db0f06 0x266c60e88af06da) (w 0x1ccc12886d89ad3 0x2b8c06d87610f42 0x12c2d381eb1e7e 0x35a449888bf11b6))) (q (q (w 0x258236cc2b71976 0x25fc46e81fd1a76 0x224236cc6d91266 0xac40ba8cbb9f72) (w 0x20444d78ae30776 0x224c310837b0d2e 0x1b6636c88a7114a 0x28426b4c35f1dcd)) (q (w 0x1c8c11586550902 0x1d843b181c50e66 0x21dc0ba8a191662 0x207402585a71ad2) (w 0xadc1bd88cf11a2 0x169c30c8b509423 0x1b7452e87330096 0x17e450883b90ec2)))) (q (q (q (w 0x3cfa508c2b70aca 0x22ba477c1eb11de 0x296415b8a110a3a 0x284626c85ad11de) (w 0x28ac34b861902f1 0xdec15483b90eba 0x23bc50888dd1182 0xdec0c941798b5a)) (q (w 0x224445388930562 0x1b642d688ef02f2 0xdec154889482f3 0x136453f81788327) (w 0x1b667008f8a82f3 0x21d44fd8405030d 0x32ea44ac5ad11de 0x3d9c44a8ce90db2))) (q (q (w 0xd4c1aa834319ce 0x54c0828b2702f2 0x310c2658fd482f3 0x24cc38787330096) (w 0xaa46428ced0ec2 0x1b66187834906ea 0x24cc0258b1d198d 0x8aa44ac10520aa)) (q (w 0x24c44bf804b056e 0x1ccc1d981f3112a 0x36c59180070ec2 0x33dc0f589cf209a) (w 0xdd408286d9209e 0xed473388210692 0x36b461585810d22 0x1baa1d9c153061e))))))) (q (q (q (q (q (q (w 0x33dc4088873135e 0x22944538ccb182e 0x30ac6d685810766 0xdd40a98105061e) (w 0x7cc61043b39042 0xeca36cc22b0386 0x5e426c815314fe 0x24cc7008fd48767)) (q (w 0x136453f489591ba 0xd2482a889491df 0x26ec5a68542912b 0x25fc15b8ae30eba) (w 0xdd4477889511b6 0x1b6451f45438692 0xadc2d6804b0b4e 0x1b6428e88ce8db3))) (q (q (w 0x1d843b187330e46 0x222228ec2b70772 0x33c437588c11daa 0x147446e8c6b0eba) (w 0xdd42a185ad0872 0x73c439451d8692 0x26bc44886eb03d6 0x305c60f88110562)) (q (w 0x3b54448454386ea 0x2b8c37582b110e6 0x22942d68c6b0eba 0x224c47788a70a86) (w 0xecc1a483750a3a 0x54c08281791042 0x13641928db482f3 0x22620bcc15302f2)))) (q (q (q (w 0x5221d9c58d0b1e 0x12c16e41498b5a 0xaa428ecc3916de 0x28bc06e88bb0a87) (w 0x2256450830f16e2 0x2dc2477c5131fb5 0x1c2a28ec51d01ba 0x40428983ff1aca)) (q (w 0x37445f88b90096 0xc3c5b88a2f05ba 0x30e41b6851d0552 0x227c74188a4939f) (w 0xd5444a89cf1132 0xaa428e49cf86da 0x273c43990211b0e 0xdb4260855101ea))) (q (q (w 0x28461878ff48a3b 0x3e5c67d451d8a3a 0x24b4025830f145e 0x175c7288c1a963b) (w 0x1a3c29d895f1256 0xd5427f8e771562 0x2c9e51586970d32 0x32045938b1d1141)) (q (w 0x276438787330f66 0x1d743af87610eca 0x373a58ec3550776 0x384c593c8812042) (w 0x130407a8c39163a 0x363a28eca110a3a 0x16162898cfd0b0a 0x22e42a1c0dd0a85))))) (q (q (q (q (w 0x227c1878a2f16e2 0x4ac1aa88950b0a 0x2dc42a188748b0b 0x21cc1879021145e) (w 0x161450884c101ea 0xeea2a1c4c106da 0x16160ba835513be 0x384c50880f5164d)) (q (w 0x15d430c85430b0a 0x1476202851d0b5a 0x124423b847f1bb9 0xffc2ca87972046) (w 0x61c52845438a26 0x150c46d87978b5a 0x235446b804b0306 0x224c46788cd103a))) (q (q (w 0x10141bd837f06fa 0x25aa44ac4c10d26 0x24b44ad88d71c02 0x257c0c99044964f) (w 0xd4c1aa8f8a8327 0x414c4b085bd0326 0x14740c9c8d512be 0x22bc06c8b2c96a3)) (q (w 0xd54394902d1ade 0x3adc407834306a6 0x2c9c5a885131562 0x2254504851d112a) (w 0x14743cb84c101ea 0x70c6c1451d880a 0x37425a8de107c2 0x5d45918d95135e)))) (q (q (q (w 0x12d6025834906ea 0x32f415490411909 0xc3c7d28595096a 0x24b44ad896b0096) (w 0x70c6f044b58692 0x2fc6ca8ce301ba 0x24ac70e85950096 0x1d84289870f12be)) (q (w 0x12d40c189e11d6e 0x32f225ac34906ea 0x278244ac3751fde 0x16141ba889513be) (w 0x12d42d685750c32 0x12d61a48375080a 0xcfe18780d9067d 0x228444f8eb310e6))) (q (q (w 0x12d61ba84b51132 0x26ec46a8afb12bd 0x278475b875d0a26 0x22561a48375164e) (w 0x26bc4f08e1705d5 0x161434b84b11022 0x15d40c386190abe 0x12d480d88950b5a)) (q (w 0x147441083750692 0x54c08284c1080a 0x273c58e451d82f2 0x384c6d78a1102ea) (w 0x4ac4e74585925a 0x28442de8ea2939f 0x16144e789df9856 0x36bc263892a939f)))))) (q (q (q (q (q (w 0x273c58e89de96a3 0x16162c2818316a2 0x273e6d78b511259 0x29642ba90690d85) (w 0x10142c289df8b5a 0x150a2c2c691076a 0x235c46d804b0306 0x233c466881d11aa)) (q (w 0xdec1bf837d1126 0x2822349c9cf0d26 0x273c07a86930326 0x39e42de90428327) (w 0x203c1a987291ade 0x64c2898ab11d6e 0x3d43498a09164e 0x19646174193939e))) (q (q (w 0x29642ba81870d86 0x10140c986938b5a 0x64e2c28691076a 0x225225ac9cf0969) (w 0xed4202901b0d26 0x208425a83490d22 0x54c082851d0326 0x18242ac419382f2)) (q (w 0x79472d8ce2896b 0x1a28ec5c5113a 0x3d45a78e6715d6 0x23222c2c5c50632) (w 0x34a417288bb06be 0x1d72349c1e5064a 0x251434981f31e3e 0x256c46b837b01ce)))) (q (q (q (w 0xdec66e469381ea 0x278427f8fde912b 0x1c3c4ec87610d1e 0x90401f81030e1a) (w 0x2fc2ad85e50cc2 0xc9468086c305d2 0x1a4c0c1861703ca 0x171410e8691139e)) (q (w 0x220a2c2c3b50b0a 0xc943ae86eb1cc2 0x235c5a689bb03ca 0x2512330c37512b6) (w 0x144c4dd88d50e0a 0x19844f08eb70eba 0x377c28e837501ea 0x5e40c985851042))) (q (q (w 0x28620bcc153020a 0x40fc446876106c2 0x12c15b830f1422 0x136453f89890b4e) (w 0x1c8c36c41938996 0x260c3b087630e66 0xdd46328fcf0772 0x64c4b24361856e)) (q (w 0x26241b08821126e 0x24dc0a9810514fe 0x27320c9c17909b2 0x38044c185ad0872) (w 0x22ac49b840512ca 0x1a44455819311c2 0x64e0bc8153020a 0xd860738bef05e5))))) (q (q (q (q (w 0x171444e88e106f6 0x24dc26583ff09b2 0x15d411889be8b0b 0x10e47078e8f184a) (w 0x260a118c5c509b2 0x10144b282310b0a 0x54c0c981050d22 0xaa467d419382f2)) (q (w 0x3594462870b0e5e 0x3804470830f145e 0x12c268818307fe 0x8c64b28513126e) (w 0x5242518eab0ab1 0x5262d683b513be 0x23841bd80e714ad 0x16b42bd81f30292))) (q (q (w 0x13440c182311306 0x259420289370096 0x27820a4c69112e2 0x204447089af18ca) (w 0x20847c0837519be 0x25c40a989650292 0x22ac08281790326 0xdec0b0414982f2)) (q (w 0x13444b2851d11c2 0x64c0a4893712e2 0x526082815302f2 0x54e36d878d0911) (w 0xd544458ff31fd1 0x222c7f9824e82c3 0x5e61a983551186 0x29f20c9c1cd1281)))) (q (q (q (w 0x77c17480db169e 0x93e5a689628463 0x258a244c30b1fe9 0x52478e45859b9e) (w 0x3d341ff83ca8cc3 0x37521e5c9351302 0x261c112862f0586 0x16042d381f30aea)) (q (w 0xf2c2b28205060e 0x1e4c4e1870f0e66 0xf0406e875d0ec2 0x253c421817516de) (w 0x19841be836d0096 0x4144b184cb080a 0x8161548149126a 0xf2e1af8f7513f5))) (q (q (w 0xd7406d878314f9 0x81444546939e7e 0x230c4c681790796 0x524330836d0d26) (w 0x18643e8898682f3 0x150c67e8d771302 0x24844b184050a26 0x1ecc49a894f1086)) (q (w 0x37943ae87651456 0xd4c4b7818309a2 0x1a4c46182a902f2 0x24d4082804b131a) (w 0xdf41bf836d0292 0x67c4aa41798cc2 0x5240bc88a8840b 0x16047f18f4c82f3)))))))) (q (q (q (q (q (q (q (w 0x150e0e28ca3044a 0x1b6630085ef0f11 0x4cc3c485d904d9 0x1b5c36c868f0a02) (w 0x34545b7810301c2 0x222a280c2a902ea 0x18642a185010796 0x1ccc34c86970a32)) (q (w 0x28ac3a089d90e1e 0x33c43ae875f0ec2 0x253c42189210552 0x10140258661131a) (w 0x24d408289630996 0x2f7c1dd47058292 0x415c79f8175017e 0x12c33087051186))) (q (q (w 0x4144b184cb0666 0x4162382c149126a 0x2634382878d86a6 0x5e419986610292) (w 0x9c20bcc1491152 0x1c6c00c80130db2 0x40c07081230d9a 0x2ec07f40139b2a)) (q (w 0x401438b812301c2 0xcdc19a82450026 0x146430c85430a02 0x1ccc34c86970a36) (w 0x28ac3a089d90e1e 0x1d743af87610ea2 0xd241ba82a9190a 0x261c2c08b728027)))) (q (q (q (w 0x29f451f822907f2 0x40d881b5036e 0x345419a82830bb2 0x28ac38787330d2e) (w 0x1d743b080e10ea2 0x24840ba8b231b2a 0xd241ba804b1086 0x646181050996)) (q (w 0x230c0008ed51115 0x258c20284cb0026 0x19844a788431242 0x24d408288a90096) (w 0x5244c681791042 0x2a4406e8a288003 0x2fc06d817514fa 0xc2c24482e91116))) (q (q (w 0xdd4410836d03ca 0x24d408289630996 0x42028e911302 0x230a009c6610292) (w 0x1d741de82b10462 0x364c2e089871b7e 0x29f4445820702ea 0xc2c17480db01b2)) (q (w 0x260408280f503ca 0x400984051d22 0x1e32000c6610292 0x36c53e40138692) (w 0x1984009800082f3 0x33c2000c149131a 0x2d520dac37b16b6 0x222c0da88c303d6))))) (q (q (q (q (w 0xcc40258d9502ea 0x132c07a83b51152 0x237c1bd801301ce 0x158a0dac105131a) (w 0x2ebc31542318586 0x2144fc87d51042 0x5fc158829f1116 0xee434b83ff02ea)) (q (w 0x1d7440584bb0776 0x26ec50787530e52 0x2d3428d87470e9a 0x79426588431426) (w 0x253c1bd801301ce 0x73c4454333820a 0x1d741dd81750913 0x79419988c30dce))) (q (q (w 0x4c49a8963036a 0xdec082898d0cc2 0x60a4800111be 0x220443b8e01110d) (w 0x6d67038fd28293 0x235a199c0d91f29 0x27e2280c96b10fe 0x2a4c53e45199eda)) (q (w 0x21141858aa301b6 0x2d6419284068a87 0x359c60c89748cc3 0x2d344ae46cd861e) (w 0x228c3668eb911b2 0x41400086910cea 0x10c44c146cd9376 0xfc23a862107c2)))) (q (q (q (w 0x64c32a90270aa6 0x22ac2fa859b039a 0x1ee43ae86cd12f6 0xf043b187230ebe) (w 0x25d2218c0010562 0x1a4433a8eb9182e 0x1c5e37389648e0b 0x30643828ffb11c2)) (q (w 0x28ac218832520a2 0x415883c10eba 0x40cc4c44431820a 0x433084310f1b) (w 0x22f2218c10501ea 0x10c47e087d18cea 0xd741a1810502ea 0x221433a888c8863))) (q (q (w 0x10c61af843110ff 0x17d42cd81cd0aa5 0x1ee4366897b1156 0xac41dc875d0ebe) (w 0x2da41f089a50f1a 0xed4131836b01b2 0x3d4000866109c6 0x20841ba8343020a)) (q (w 0x3ccc4ae46cd8862 0xadc2db8c2b11b2 0x319c33a88a312ea 0x414375875d1456) (w 0xda4442489d8002 0x227644e8675117a 0x1d745158c671e1d 0x138c4d2889c9193)))))) (q (q (q (q (q (w 0x3ccc4b2489d8002 0x22ac4708941856e 0x260c2db89a51856 0x1bac3ae8a2b18ce) (w 0x22744628369111a 0x2084082800109c6 0x19843c686cd0862 0x10c608280f50002)) (q (w 0x29da366c5c314e1 0x421886cd05b6 0x3f3c6598c1e8863 0x26fe33a8942913b) (w 0x1a441bd8ed71d71 0x260c4cd88e0939b 0x28ac382899b9156 0x296c4e683bb0eba))) (q (q (w 0xed436183431872 0x1c161af86430d22 0x296c1dd88c91335 0x190c36183431872) (w 0x277e1ba8691076a 0x23244b58e411bc9 0x296c1b4899b113a 0x1374382882113be)) (q (w 0x408283431a82 0x10c41da86430d86 0xc9434547058d22 0xed432186c309ba) (w 0x1c142e686910862 0x170c5f047058002 0x190c3618705113b 0x43488431076a)))) (q (q (q (w 0x3ae46e7895c8e0b 0x41478386750d22 0x30ac4efc3431193 0xed436185c909ba) (w 0x282600086910862 0x284e4708ff912c9 0x172450489711856 0x13741a183b50d86)) (q (w 0x1a4408280010862 0x137452d89de9413 0x277e50480010862 0x277c4b88a5b1425) (w 0x10c426e83431412 0xee24efc1050002 0xaa4504c37b16b6 0x2dcc61588bb11ae))) (q (q (w 0x414450895b12da 0x13742e184310686 0x1562218c00107de 0x197e1f78fb50cbe) (w 0x28a626e85c31855 0x28be46e8ff912c1 0x197c01e8ea50811 0x10c45148a2f1ada)) (q (w 0x170c3828343020a 0x363400084dd13be 0xac445344318002 0xa540788b708e0b) (w 0x277e1878c3d0126 0xc3c60c8c3d1862 0x2c4c7874a299852 0x26224e6d033139a))))) (q (q (q (q (w 0x273462f499b9336 0x33bc82349cd9336 0x3e2c1bd80e71f5a 0xd544108ce720b6) (w 0x266c082834906a6 0x28f406d805e9337 0x10b42138037015e 0x2734517c5c307de)) (q (w 0x198426e84091336 0x3d400084311452 0x2d6c4ae499b820a 0x3b4c1bd867515c6) (w 0x198481982b7020a 0x273608280f50002 0x262447082b71411 0x433089cd12ca))) (q (q (w 0x28a477e810501ea 0x41407a80010862 0x208433a86f2939b 0x1bce1a4835306aa) (w 0x61c20f8c6d0a8d 0x141406c814516d2 0x59c0ba888d13f6 0xadc1bd8b5b077e)) (q (w 0x1bcc4b2898911c2 0x10c4514866109ba 0x16dc348810501ea 0x5164e680011336) (w 0xd4c1aa90471041 0x27340a288ab0692 0x107e01e8ea4828b 0x16dc0a28aed030e)))) (q (q (q (w 0x41407a8a291336 0x2dd20a2c0010862 0x284c4b84547861e 0x220a330c1051192) (w 0x339c1bd8cdd1596 0xd4c1aa88211f16 0xbda379c1050692 0x7f41bd80e7116e)) (q (w 0x25944c188e1098e 0x198245bc9711156 0x102445b86f3145e 0x151c082843101ea) (w 0x1a4400084dd028a 0x107c32f4431876a 0x259444a88e08cbf 0x197c33086f312e2))) (q (q (w 0x10c42db8d410d86 0xed426e81450a8e 0x51600081050d22 0x2bc02f801f14e1) (w 0x17e1f7842d084e 0x512218c4dd0b86 0x51600084dd134a 0x7745ce8ebd1d51)) (q (w 0x30047f345478b7e 0x29f22a3c35f0a8e 0xfce8018f7507e6 0x2114732901f16ed) (w 0xdd4410835d0f06 0x3c7232fc14506da 0x28744c04661828a 0x17e47ba8aed14e2))))))) (q (q (q (q (q (q (w 0x10247ba8aec8de7 0x261c44ac4931f6a 0xf043b187230de6 0x5d46cc88a90552) (w 0x197c1e588c31116 0x4c00084d7020a 0x20840a2898d0cc2 0x135c44a43cb86ea)) (q (w 0x307475289808cbf 0xf2c454865f130e 0x4c00088451b32 0xf2e0a2898d0cc2) (w 0xfca44ac1df0661 0x222c27f868f0bca 0x1bcc4c385bf0a8e 0x1d7c3b189d90e46))) (q (q (w 0x1a4c46182a91bca 0x25bc1b683751042 0x22a44c680130796 0x51400086611b32) (w 0x25bc0828585020a 0x5144c680130796 0x39c4b140018cc2 0xf2e2638a1a86eb)) (q (w 0x93a1f9c901090d 0x1f1a127c75d1376 0x3f7442744878006 0x21bc42b835506a6) (w 0x16161a98acc8a8f 0x36ec44f46619fee 0x54037469392c6 0x3b1a136c26d04d6)))) (q (q (q (w 0x3547c646f381aa 0x22de0de8b9a90af 0x1a9435185231a3d 0x393c46148c98d62) (w 0x3aa42218a529203 0x266e4908843129e 0x27362cd81cd044d 0x28262f082930c79)) (q (w 0x1482509c36f11c1 0x225417345218f52 0x18645e547a985d6 0x235a44ac6530a72) (w 0x1482476c8ed06de 0xb92290cd77008e 0xc2c40c4a1b9c9a 0x26dc1dc4a1d9cce))) (q (q (w 0x3cd24dbc2b70b4a 0xe9c17f4a2983be 0x1cf639e8418945f 0x36f24efc9df042d) (w 0x270c4d14a578b92 0x29fe4d488c894ef 0x25946a681a30775 0x38ba0d1c17511c2)) (q (w 0x2fea548c0990756 0x2b2e651822b03f6 0x582403c80714fd 0xd4c803416186a6) (w 0x3722566c21d1ce6 0x1a748354ae381ce 0x2c7651b85609627 0x21e61aa834910f1))))) (q (q (q (q (w 0x22a206ac0d50f15 0xd7c19945198a32 0x2d462e58cd88667 0x193a5aaca4918bd) (w 0x2d6615890271c2a 0x22ac4fc8fe118bd 0xeea5adc5190666 0x237c1b7824f849e)) (q (w 0x2e7635688ea96eb 0xbc44b481f31289 0xeec3ae86751376 0x2e74476897111ae) (w 0x198407a8325157e 0x1d74373889e975f 0x2ebc449836f0776 0x2d6c410866116ea))) (q (q (w 0x2934073895a8dcf 0x1fea5adc8ed11ae 0x232431882d31e5e 0x368a169c8450d46) (w 0xc945ce47fb8e52 0x170475e899a9193 0x13b433a897903ca 0x92412282650d1e)) (q (w 0xcd419b83b91326 0x26ec3a989d90eba 0x20841b782f30e8e 0x1b9c0bf816d0a32) (w 0x263446183531152 0x2512132c8df06ea 0xee44b4875d1936 0x2afc4b682b10cea)))) (q (q (q (w 0x22ec1b783251b76 0x13b607a88c912e2 0x13b44b4c8c911ad 0x13b619988210cc2) (w 0x296445387df17c5 0x1e6445287230872 0x132c5c684b907fe 0x12cc1f084211132)) (q (w 0x11d42c080d901ce 0x153c341889f0a1a 0x141426c86ad0a92 0x224c45588a11122) (w 0x1b9c0b3826509da 0xd4c0c1824e84cb 0x263428c882106de 0x93e13288c311be))) (q (q (w 0x6f40928b9b1ea1 0xd7c19d833d13f6 0x10861b6836f1042 0x13b644f80d91a89) (w 0x1d744dd8b4d1e06 0x10840c183530776 0x2d744b245198a52 0x208433089890562)) (q (w 0x14644558b871b76 0x13b445e45198306 0x1d744dd8675169a 0x22441998ddf0776) (w 0x14a42108519118a 0x3aac4c443338306 0x13b61ff899e8843 0x93a28cca4f12c9)))))) (q (q (q (q (q (w 0x2362132c2650666 0x36419286751592 0x93c132889311c2 0x21141858ac0849f) (w 0x34b2132c24f1152 0x11f41588ba70b1a 0x244c74e891c8667 0x2b02373c3df07ba)) (q (w 0x9941278319143a 0x264e26c8a5a8fbf 0x1f7c455833f18bd 0x400a127c265049e) (w 0x349c10d42659e5e 0xedc01f829b0476 0x2184385875d0202 0x15944b184cb07fe))) (q (q (w 0xdb449a88df06ea 0x170475e82d304ca 0x197c574898103ca 0x261c348896f1de2) (w 0x13446cc89348477 0x1aa432c823084cb 0x14dc2868d731d7a 0x1ecc7ab836d04ca)) (q (w 0x1a3c4018801135e 0x261c2e0823b09fe 0x794461835102ea 0x1b2c30a82708463) (w 0x10c06081330dea 0x26ec5b780fd2072 0x1c3c3af87410eba 0x5d41a883c10ec2)))) (q (q (q (w 0x366449a8ef30267 0xdd4179837706f2 0x1d7c4dd89d90d1e 0x8c415883c10eba) (w 0x237c490894f1086 0x8c6461835102ea 0x17e44c385c10ab5 0x26340f282310bca)) (q (w 0x8c612788c31116 0x3eda11dc4c712c5 0x40ca118c98d0462 0xb4e2e582658b8a) (w 0x36ec0f28a51134d 0xcfc6dd9032867f 0x2622169c23105a6 0xb4e11882d31b76))) (q (q (w 0x4ca19fc8c91105 0x39c179837706f2 0x24fc419895b139e 0x2afc5ce892d1232) (w 0x2764347875d1376 0x5d415883c10ebe 0x4ce19285f906aa 0xc940998b9d1175)) (q (w 0x23244b8413392d2 0x221a099c33f0266 0x163430c8f270aea 0x11f432a86510b02) (w 0xc943918abf10fa 0x17e41588ba70ec6 0xcfe446887506a6 0x17e45d389db0d1d))))) (q (q (q (q (w 0x7cc2b68e408c2b 0x794617864b0c8e 0x26bc45e8de5128a 0x1edc2f285f11386) (w 0x13445928e630f56 0x3d41928abf116a 0x13fc30a8183076a 0x3ec46a6464b86aa)) (q (w 0x334c4bd81e512ca 0x23841928abf126e 0x1d8c39187610e1e 0x184a328c351174e) (w 0x1944462465f88ba 0xb4c099833f0c96 0x3a1a099c24f0462 0x2d54453423185de))) (q (q (w 0x3d5c5fa8d8e85a7 0x1eac16984d91142 0x22941ff88610eba 0x227c20284cb1ba2) (w 0x229c3558d6d1132 0xbca169c8a91126 0x186444f80e71926 0x1ab466c85810c9e)) (q (w 0x1c8c34784ff1142 0x1d7c3b189bb13b2 0xac42fc905f0eba 0xd44454889305a6) (w 0x93c09988731122 0x13445de8d5c85a7 0xb4c45542ef88fa 0xb0c25a41338266)))) (q (q (q (w 0xcfe7328aa285a7 0x22a409980f50a85 0xd4427f8614896b 0x192e2f88e628a87) (w 0x2d3c18c8a1d067d 0x12d409980f50632 0x27242de8c5e867f 0x194609984b5067e)) (q (w 0x229c2a189931141 0x21cc25a81330ca2 0x22ac19f8891049e 0x19d47774133867e) (w 0x22842a188a68ca3 0xcfc43988911156 0x12d409986ad0d56 0x77c2444133849e))) (q (q (w 0xcfe1618560849f 0xf961f280430e79 0xd745bb87831cc9 0x12261b6836f1042) (w 0x21141278175149a 0x77c46f896301ce 0x22a4099898d02c2 0x2c8c01f8f20849f)) (q (w 0x39d406e836d03a6 0x29f41038a8d161a 0x208405f80db02ea 0x73c1ae82e91116) (w 0x93c7b1830b03be 0x29320e9c1331152 0x77c671424f86de 0x74c6948132896b))))))))) (q (q (q (q (q (q (q (q (w 0x1cf61928db68a87 0x24b4476850118c5 0x192c46c450192b6 0x1f7e43b88dd119e) (w 0x24ac14081210a41 0x40c63c888112c2 0x38c1788337066a 0x1d4438787b3169a)) (q (w 0x1d743b087651376 0x1f7c1b7802f0776 0x36746af8501005f 0x14064e78c391bbe) (w 0x377c6da802f16b5 0x3dba017c9cf1872 0x23b45ae83bb0536 0x398a290c8d712b6))) (q (q (w 0x237446787df1caa 0x13fc59247df90ee 0x22044b0892b1067 0x1d944dd87b3169a) (w 0x1f7c1b783bb0eba 0x1404017867b0a42 0x1cf455f8c39139e 0x23241928dbb03be)) (q (w 0x4cc2a188211bbe 0x68a017c1d30d22 0x20844468971068e 0x34a439e8b9d0912) (w 0x2124470832503be 0xbe0e98133005e 0xbc05f832514f1 0x1e6a017c1d30266)))) (q (q (q (w 0x1f3c3cf877b0c96 0x147406d8eb10f9a 0xc6455f84b50e7a 0x2d3c694882118ca) (w 0xbc18c8b9d1bb6 0xbe0e9813301ea 0x2a3a0d1c6070ab5 0x93a0efc1e10b8a)) (q (w 0x201473241e181ce 0xd740f58f3f13f2 0x20640998c5f049f 0x292218cc02f1156) (w 0x98c80a44898d56 0x26ec3ae8b22896b 0x224c1b7889f169a 0xc6601783191042))) (q (q (w 0x4cc18c84b510e5 0x28dc51d4319805e 0x317c0f58ce3096b 0xbc45581d30266) (w 0xa7c6bd402f8632 0x19c4017413386ee 0x23dc73989f883a7 0x16444c1450186de)) (q (w 0x3ed2290c93715d2 0x135c2498aed0812 0x19e41ff8ba48a87 0x24dc57485211306) (w 0x260a290c9650a86 0x168c2c5893715da 0x26ec2808b4c8a87 0x19e40ba87e7111a))))) (q (q (q (q (w 0x14844c48543168e 0x13340738fa703ca 0x27e2280c02f12ca 0x19841a8888d159a) (w 0x238446285010a43 0x37a44bd450183a6 0x10142c8859d1306 0xde4652459d926e)) (q (w 0x3e9c0f285428e7b 0x1e4c2764543968e 0x2bf46f487e71306 0x259449b84050b3a) (w 0x3e9c0f285c114e2 0x134c0c185431312 0x231447089710a42 0x74e017850103a6))) (q (q (w 0x13b62358ecb0c59 0xbfa0a8c14d02a1 0x16442b745018612 0x2914686452187fe) (w 0x2644000890e8a87 0xbfa2cec3a70726 0x1704120462d8376 0x8cc05b47df83ca)) (q (w 0x26a40dd81f1045e 0xb6c18083031cce 0x50c0a38b0506d2 0x399c54e8302828f) (w 0xc2c50e8aa2845f 0x232606c8233843a 0x184423087f50881 0x2cc10b825b1ba2)))) (q (q (q (w 0x5644aa44618116 0x1c0148461035e 0x30f41b48141027e 0xc3c3c88ce31cce) (w 0x232406c8ba31422 0x6be7d38f1c827f 0x1f32230c0d90f22 0x1bcc0ee8f750ce2)) (q (w 0x3643c889fb08c2 0x23b61858ea088c3 0x29f4003830f1ccd 0x173c7a582169233) (w 0x1fd4109825a8b9f 0x46c3088c3d0b9e 0x30ac00f81ef0d56 0x23b41878ce314b6))) (q (q (w 0xba40f78f1c84b7 0x261c75f89788b9f 0xb6c43686150cea 0x26342e7893f861a) (w 0x96c486896f1186 0x24fa12dc3431232 0x77478e45cf8686 0x230c4c685cf05d2)) (q (w 0x110412d890d12de 0xda40a084a70942 0x1414284846106be 0x173e06c8ba309e6) (w 0x6f40ee86ab1625 0xc3c6718a5b0c5a 0x2e8c06c825b0b9e 0xda41af850509e6)))))) (q (q (q (q (q (w 0x128425384610282 0x3e1212dc5090882 0x1a8a250c25b01b2 0x180c2ee86c51576) (w 0xb6c7d385cf8ac2 0x110412d86770942 0x14142848461094e 0xd34472425b9746)) (q (w 0x1186330890f1166 0x50a250c2a90e09 0x2f247e14603960a 0xd7c1d389f90de6) (w 0x224033802a8cc3 0x1aa209dc1290276 0x14fe31c8bbf0a7e 0x50c015819f00cd))) (q (q (w 0x110429f85d2833f 0x67c0398b2b14fe 0xc3c1858b690276 0x12cc3798661061a) (w 0x7bc2af825b01b2 0x2cac015453f87f2 0x13a42e784250882 0x67a212c3f90abe)) (q (w 0x14fc09d89a900e6 0x7bc259842516d2 0x36400386f307f2 0xc3c185825b1746) (w 0x212209dc661061a 0x3e9c09d819f8ce2 0x242467888a4884b 0x3d7229fc983117e)))) (q (q (q (w 0x240c47e86f38096 0x1c163f58cf110b2 0x27840b388071141 0x1c1444b88510776) (w 0x259437989368e0b 0x22d2403c8ab10de 0x22e442988910de6 0x1c9c29f88070e0a)) (q (w 0x1fac3f887ef135e 0x101479b85d30cf2 0xf841f784a30fd6 0x177c80185610b02) (w 0xeb417d81c104be 0xc3c185825b06da 0x3b543308461061a 0x10940ee80051746))) (q (q (w 0x195c351453f9f4e 0x195e5be85d30d62 0x3cdc2bf829304bd 0x2bb410884050382) (w 0x310404985248527 0x2da436286a30d4a 0x15842af86090cae 0xc2c5d182c30882)) (q (w 0x36412d830d061e 0xfbc5b485ce8de7 0x158432b855e8b9f 0x19c440389828caf) (w 0xf8433c87ef0e4e 0x173c3f58ba90cae 0x77429f82930de6 0x3e9c76a8661084a))))) (q (q (q (q (w 0xc2c12d8ba301b2 0x3c74212c30d061e 0x177c12f453f861e 0x1c161d682fb0382) (w 0x1c1432b85cf0de5 0xc341858ba30ac2 0x77406c825b0526 0xc3c21288450276)) (q (w 0x173e29f8ed50cc2 0x7cc04d89a9060d 0x2c2411580dd1596 0x1dfc3c987390976) (w 0x132c1ff84190eea 0xfbc49a8f4d0096 0xa4c4c085cf07c2 0x230c0ee82a912c6))) (q (q (w 0x14fc76a86610276 0x2e8c486830b1152 0x21b4490894f108a 0x4ee187830d084a) (w 0xc0c251805b01e1 0x18b40dd83af1352 0x4ec73380d905d2 0xb9c1b48abf03e2)) (q (w 0x36409d82e90052 0xeb40c5405b835e 0x8bc316815901e2 0x11440a388c903e2) (w 0x96c02d802507f6 0xb9c1b4835f1cce 0x36409d82e90052 0x399c06c82e91f8a)))) (q (q (q (w 0x2aac09440258276 0x138409f814302be 0x8c259835f173a 0x2a8c173836903e2) (w 0x399c12d8025138e 0xa606c813b05d2 0x63c555815f0285 0x3c4102814280b7)) (q (w 0x16e274805b0252 0x42608486030221 0x424202802900b5 0xda40f8801f0046) (w 0xba473389c71546 0xb9c1af80250966 0x8e06c825b0276 0x12cc01184dd035d))) (q (q (w 0x399c12d8025138e 0x8e06c813b05d2 0x6ec61e84e1035d 0x9425989c70046) (w 0x96c09d82e91cce 0xdbc57d402381b2 0xa601c8f68804b 0x74a02dcdf5022d)) (q (w 0x270c56a4109843a 0x4fe15689cc8277 0x7740a3c7f3120d 0x240a0c5c02714d6) (w 0x353448141af9d12 0xcd4141869683a7 0xffc4814205870e 0x96e7008902845f))))))) (q (q (q (q (q (q (w 0xa0e18789df1879 0x1102149c5c50ab9 0xd441e0430787d6 0x186c2b543af82fa) (w 0x10964fc884e87f7 0x12f2228c67110dd 0x2bac505453f8a26 0x125c336455d95da)) (q (w 0xbbe0c182ee892f 0x173e19d8a090d45 0x1a3a301c76d0f1d 0x51a32bc5f906ae) (w 0x37345df46619f3a 0x380448446979e6e 0x101c5ed88fd0de7 0x101e44b88590d6e))) (q (q (w 0x296447e825b1211 0x232c6138859113a 0x1c161928897061e 0x2e4a403c1470cc2) (w 0x101416185dd1c02 0x29c42af855b11fa 0x201c33e8903138e 0xc944658897028e)) (q (w 0x21644128661061e 0x287c1e54661984e 0x20944e38f14900f 0x12c46c148c999c6) (w 0x363a49fc18b1233 0x24fc46449558f56 0x242c2de86891c7a 0x232671e8f15061e)))) (q (q (q (w 0x24fe4818cdf1195 0x38a461388591192 0x23924b4c8e51c76 0x3a5c8014993927e) (w 0x36c43d8a6b09fe 0x19fc330499b81b2 0xd7c4d3c0d91676 0x200c37281d29353)) (q (w 0x1bca0e9c0bf1336 0x23f40f288970f2e 0x137479382e91206 0x21ec0e986610cfe) (w 0x38a471e85bd1352 0x1aac164885912d2 0x3c541768e391216 0x74e46488cb1c7a))) (q (q (w 0xd0c1ab89a710f5 0x74e71e88b303a6 0xd74780885714d5 0x19841ae88048cc3) (w 0x29ac06d8f8c8cc3 0x38a44c9835d0cc2 0x216446481d31c76 0x38e448586ab0592)) (q (w 0x240c5a8840683a7 0x242c26c81d31196 0x309c4858e53061e 0x15d42898cce8593) (w 0x24242d98b8f1222 0xb24482890b1c02 0x101e61388591196 0x28ac20389dd112d))))) (q (q (q (q (w 0x36443d8d4d0e16 0x309c42c8903080a 0x2fc0e9890b1196 0x101e16489050816) (w 0x7cc38a8f191695 0x16cc61e887b1212 0x2fc18789c901b2 0x274c42c82c9120a)) (q (w 0x74c48589b9112e 0x242a164c903080e 0x1a0c0c589071232 0x242c16489070b7a) (w 0x374448442c983a6 0x198626e88fc880f 0x242c1648d6d11f9 0x74c6b642c983a6))) (q (q (w 0x74c341467f9216 0x1a940b1833c8de7 0x19821d5c3ab1522 0x309c42c89031c02) (w 0x74c4e488cb0de6 0x1bce2ca90348cc3 0x11ba146c48d0519 0x128c52c446f81c6)) (q (w 0x10147008406900b 0x23f446588971206 0x215e5fe890a880f 0x242c464c5c91ac1) (w 0x242433088969233 0x2dfc114466190ae 0x5524b4c5951696 0x145408e84bd13d2)))) (q (q (q (w 0x264e6138c3a82ab 0x144c14b86a71221 0x351c17f82170a1a 0x241c48289930c5a) (w 0x338c619890b0b7a 0x240c70088cb0592 0x225c4848c2710b2 0x136442b88fd0cc2)) (q (w 0x242c4ee89190d0e 0x91a330c3250593 0x11c438548578c66 0x132c02581770202) (w 0x27e2238c51301ce 0x2394238887b030e 0x232c700890919be 0x16cc21c8905112e))) (q (q (w 0x101c70089111212 0x19fc47e8903080a 0x309c18788591196 0x242c1648661112e) (w 0x181c62641d383a6 0x34e432742c98c1e 0xae411544078c42 0x7ec2b844398092)) (q (w 0x2e4418144718c46 0x19fe01789668cc3 0x17fc138844d0aa5 0x138471280b4889b) (w 0x419471b40b591a6 0x24cc6bf898b12fe 0x1e3248cc3b51c52 0x138419689191b5a)))))) (q (q (q (q (q (w 0x23aa3c6c32d13a2 0xcb41da896d1c52 0x34c19682e69233 0x1a3c0a789769327) (w 0x13fc40489d90cea 0xd944c488891562 0x24646bf898b0686 0x1e364b0878d1326)) (q (w 0x1e3448cc6b91681 0x1a6e611869a8f1b 0x26b24c9c4ff0cad 0x24324cdc1c50396) (w 0x7f429049a783a6 0x14241f58e1a9353 0x19dc0178868939b 0x27ee33a898293bf))) (q (q (w 0x282e4c28c5b12ea 0x2612508cbe517cd 0x107250ec001005e 0x1abc3524a1f807e) (w 0x1d603a80d6949b 0x24c206bd01d1301 0x1c544ba85e51f22 0x276438786750d1e)) (q (w 0x21a450c875f0ec2 0x25fc4c184ff01ae 0x2fc00089850d56 0x36444382e50686) (w 0x35e4c0830f05d2 0x1d841e083551305 0x277c498804b207e 0x261427084dd10d2)))) (q (q (q (w 0x1a142c086770002 0x5f418786870982 0x20f40d48f0e949f 0x25d253fc98314f3) (w 0x35c45f867503d6 0x13fc15b8615149e 0x44c28023110e 0x366c78740d78cee)) (q (w 0x21a406b897f0d56 0x19dc000898514fe 0x22944c18343061e 0x13c609084f081af) (w 0x25fc527caf51e1d 0x13c45294a7f9212 0x189430e8389152e 0x193c4c2848308f6))) (q (q (w 0x13742c08da90caa 0x28ac39189311532 0x17e43fb87ff1cc6 0x20ec53f82ad1326) (w 0x24241878947123a 0x1543d0438989fe 0xba408d85d10c5a 0x6a41e483d10d72)) (q (w 0x138450a89d101a6 0x221c45f838910d2 0xd641b2836311e2 0x20f445280d71212) (w 0x35e4c18343061e 0x24221c4c4e11fb1 0xd9423dc9850002 0x287448444f18046))))) (q (q (q (q (w 0x25d4325897f16a6 0x24c41c488690a3a 0x260c06b821d157e 0x13c44438343061e) (w 0x2e7423d40d78cee 0x19dc06b896b1d5a 0x3d3c3d040d7861e 0xb94173802701a6)) (q (w 0x260a06bc30f01ae 0x35c4c083898ce2 0x11ee338898081af 0x13c64ba8f8905c9) (w 0x17423d0c0db05c5 0x2296599868509ce 0x260a278c9fb09e1 0x25d64c1847b149e))) (q (q (w 0x11ec4fdc4dd1b51 0x221c1a18e631262 0x25d44bf85f906ca 0x13c41b188bf1306) (w 0x25ac35a88ea943b 0x260c3388981143a 0x19c46eb8980943b 0x5dc6e54a4f9306)) (q (w 0x293c4b584ff0a26 0xe144af8365110e 0x35c46d835911e2 0x260c4348a1d130a) (w 0x375c4b54a1d89e2 0x19c44c08a1d098e 0x28764af898310d2 0x25ac4c98abd1561)))) (q (q (q (w 0x35c46d8385149e 0xd94443835911e2 0x13c41b188bf1306 0x13c64af897512fe) (w 0x260c3388d7f1301 0x13c62788985143a 0x260c278832108f5 0x25d61c58bd689e3)) (q (w 0x2faa50ec2ad1611 0x2d744af4a4f8bf2 0x2ec3654a7f8306 0x1bd419b8b0901fe) (w 0x1b8438981f503f2 0x371c0b6817f0ea6 0x2d743a3874b0e9a 0x257c5728b4d01ce))) (q (q (w 0x282c2c089310096 0x247441d86ad19b2 0x260c1a4836f128e 0x35c46d886911e2) (w 0x26144c089df0552 0x13c448483890002 0x2ec53f896a8177 0x23c44c183490552)) (q (w 0x44c2898113be 0x13c448488690712 0x257a05dc0d711b6 0x27843ae89bb1c06) (w 0x23c44c1834906de 0x44c2898113be 0x13c448488690712 0x178a0b6c0d711b6)))))))) (q (q (q (q (q (w 0x3b7c22086310c0a 0x40407f8167017e 0x35b44988ae50096 0xcd4706824312fe) (w 0x26ec3a987130eba 0x2d3407387470e9a 0x25ac35684d912be 0x277c05d88bf02da)) (q (w 0x35c46d836f10d2 0xe2400089851302 0x260c27889090692 0xe244c08a7911e2) (w 0x12c5b740bb9306 0x5d457282a902db 0x21a44ef893101ce 0x35c46d8db918b6))) (q (q (w 0x242433b8001130a 0x24c20fcc95f09e2 0x131c21882a902da 0x3d418c80e70212) (w 0x257c20480d711b6 0xd4c0fc896b02fa 0x261412788bf1306 0x13c448486770002)) (q (w 0x20f44e389f9110e 0x20f40d488690176 0x260c23d89831e1e 0x35e2de8f428177) (w 0x4261ad83930875 0xf5c1ed82d50729 0x7e615b8de482db 0x2c9218cc17d1065)))) (q (q (q (w 0x276c32b435b9ea6 0x102607787248713 0x229c4b08f2311b9 0x15fc41e443b90d6) (w 0x207c01c8d1288f7 0xec61e44f18076 0x207c18784f1103e 0x13c4338884489e3)) (q (w 0x34ac6f244f19092 0x1c962f8864c8dc3 0x1e7a40fc1810a75 0x60404f483381b2) (w 0x20ee0f58f64813f 0x1dc2434c04b1799 0x4c408048878a12 0xb442e0866e8263))) (q (q (w 0x67c26c8844917f 0x20641958e9891b7 0x3764243882b1c02 0xdc0028039152a) (w 0x67c42284f1007a 0x211435588ea91e3 0x2c4440a48eb833e 0x67c42284f11c02)) (q (w 0xdc2e4842e9213 0x24760cf8845007a 0x23ac017832f1029 0x2064002800314d6) (w 0x123c48e882b1212 0xf46e880bb11e2 0x2114355883111b6 0xcac532448f833e))))) (q (q (q (q (w 0x21142e5803b006e 0x36ec42248db833e 0x380441848eb833e 0x14498c48711e3) (w 0x349468c494789e2 0x20c429283ff1ae6 0x123c35584f1011e 0x23ac6e880bb1032)) (q (w 0x123e01e819f108a 0x1aac2478d6d1055 0xa32247c19f108a 0x15ea146c43d0b92) (w 0xf401d895f8b66 0x2ea4b5c19f108a 0x209446d8819128e 0x2d040cf884d0002))) (q (q (w 0x211400280031c66 0x213400088250c86 0x25ac146882b033e 0x123c42680011c66) (w 0x67c42280050006 0x15ec41e428d8c86 0x160401e803b0b2a 0x29ac000884c891f)) (q (w 0x1400188db11d6 0x137448e4825833e 0x2064247882b091a 0x67c422828d104a) (w 0xfb61f68558851b 0x20e4246c6751091 0x3a2441843ed87da 0xc01c8a950f9e)))) (q (q (w 0x67c4228037000a 0x20ac49888db909a 0x142bc80bb07da 0x18fc278803d0076) (w 0xa344208091087a 0x170c478882a87db 0x2114278848d1072 0x144c5dc448d833e)) (q (w 0x20e45e888310f8a 0x236c3e7882b0b86 0x7f42468815152a 0x1400180390c42) (w 0x21340cf8845006e 0x18fc1f6847b09e2 0x10f4048803d0076 0x1f6c28d1082)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8523808833),(7,10920940892388331929605),(9,9150616453602135777341),(13,126033025614159698469126149),(17,17114259613),(18,11437445232199628939305),(20,972878684850651271),(23,1148483880039546905),(25,196819561537543),(38,49186790657690541945617043362045624329),(39,65288783381669163501232261),(40,58337459959424590292328581),(45,7969822202239789465736),(47,70126147119322284827148440),(48,900803498022609028),(49,900812294115631236),(50,900812294652502148),(51,900812294652559497),(58,8117414164280642871429),(59,66498484090646673965162644),(66,14942214005766452543494),(70,869292046204256390),(74,314470925933212748697324224541),(75,1121517266648899732),(76,95668115996806),(79,871594416043372474616028250129),(80,111225344864159679268397065),(81,4103490942106170473622198015292821898514333702),(82,1062181872851422762905601449992),(90,616566683378342932061227393177),(93,1884262),(94,1950072933779144723),(99,19948530528350729278636036),(101,9371774746894181539966),(104,990910678767444101),(106,1144003376331268222),(107,1121528813735911607),(111,1396146123604959251),(113,1396148323769114649),(118,10256777044239291965458),(120,10604445847),(121,12215107735),(130,69827041959960),(132,7121285486199331594393),(133,109961968525449),(135,10805772439),(147,103366643761308),(152,693274532771876569179268227080),(153,11806479192865353621549),(157,15237582624166085320745),(158,10604470301),(159,10920981453922304860198),(162,136897721466945),(163,15302393920),(164,69519949945285684618297369),(165,12986944727638819987479),(167,136904567234669),(168,10330573032681254363144),(169,2271867584580155762065474714730502),(170,16118674516359951631117386919283236886),(171,103366643687583),(175,10403119255),(176,1116961435118215229),(182,633898145016036474154646765702),(188,136350314700920),(189,125905155670140),(195,8560329690579020873893),(196,1947304459941199242945950717706246),(197,105564190449728),(200,869290396399902854),(201,257522055946651336867326459912),(207,1106041),(209,1058473471150235812),(212,136904566841478),(215,58033125323460311863861312),(217,13208337187766832242723),(218,72543998632441405009731696),(220,15237276342003666550819),(227,71946554610135212425623432577906188313),(228,257522661737771761182796259363),(231,11611177117),(232,247607956756579826726766428164),(233,136902083477568),(239,136904567005353),(240,26296534923596183718068249),(246,129757741424773),(252,96718234970215894344867865),(257,10847144907794861588519),(258,14094726672420107149359),(261,7010586999660439797894),(266,819750800968704162),(267,1035923583082487970),(268,1035927981531660455),(269,1035927981531652258),(279,864747758203494464),(280,886396201694758457678284382231),(281,12282306708),(285,1116958684795838489),(286,574464631308560197744541761668),(287,8560230603689764896913),(291,1153061708312830135),(293,2292174757820739162940200003551238),(295,125906632155270),(298,89070710726780),(300,584378731420946396319946408099),(301,58032239699579345414987801),(304,128655344099495),(306,9187559540722372681840),(310,49851485795126144171606686325478227984),(321,9187514477238241476760),(325,105015240040582),(326,132506990518407),(327,100067035119783),(329,9187541524126652276905),(338,13577312601638340780073),(349,11806425167262682415121),(350,11806208965891655467037),(351,869292046472691846),(352,1085464828586475654),(353,15705350341),(356,1067479018654507072),(357,9408960980013569802374),(358,9445818464105129156753),(361,1085496168627871949),(363,58337681405931764137042073),(366,16711745608),(375,61149680734348241008511365373942431769),(386,6789226070776595603479),(387,15705120965),(396,871547570758171728896317726749),(397,1153058408301519001),(409,2292179711394543252270929460699161),(415,129758077427876),(429,2292152473388800928571324677619744),(432,3247018808627530489881),(442,1116958681976741911),(452,11843372707403534802973),(458,869299743993495686),(459,1144051209113960601),(462,77380144655277889642823814),(466,1040434330542137494),(469,77380661380284735892357254),(471,11806353092075317469213),(473,900812292034994279),(485,106390158035981836828803097),(498,2109620689266770942332214974791685),(499,1459208065542299652),(500,1459221259950268420),(502,9372008951669406621737),(505,58492846981491014088465040423315046416),(507,7969849226587675009158),(509,13208377722364784074822),(512,179226167279687),(513,179227241021511),(514,1638599),(515,38387564223371075929030704),(516,869299193969369241),(518,871613154393567495822410063941),(520,794791661212995920788770365481),(527,127008962584775),(528,130307496837232),(530,842263300472537112),(536,9187509983536232071320),(540,89464680084057713459642385),(541,72542928694254735662645351),(543,12953551001),(544,1917132),(547,101165338427432),(550,7221280614359363798183568682098724),(551,128452353245149422426816524),(552,10201538584),(555,1044961022464073892),(560,105565599924285),(561,96718677764131256136867865),(566,408551647433832443026168086536),(567,421963096293707725014234013504468852801540),(568,108203030288100960288235561),(569,31133566489232894494957609),(578,12396644407632368042000),(579,89070643503128),(580,1148554810352247000),(583,74224081903657),(584,38387453524891685003911241),(587,77380144857964063338397841),(589,1008921229187940496),(590,1080978822957408400),(591,1080987069898653840),(592,1080956273908129837),(602,125905692557461),(630,311994743918519630106273644550),(632,1105974),(640,106115624263846),(643,7464758664006427647793953608433680),(648,1720444883154198590),(652,37479098764039252594655257),(654,136904567087273),(655,14462814860124271362078),(656,13208413748961638686758),(658,15034212510),(659,17047478430),(671,103367843486943064869093398),(673,633902378322625107546609082530),(675,1031407881914130456),(678,14020088508100255383581),(686,8560329707622726180998),(702,9187550532425552830630),(706,102258943959085),(718,860290345446899832),(743,77380661375804226210857147),(749,15495773987504701005869),(755,119687825596956837415600194),(761,11806488226453558517792),(769,2761029),(776,131957302001836),(778,309519165554831899202492407833),(779,140754200338601),(783,153826074712310752356334116195437035700228),(789,13503521126143666995246),(790,855785096552423587),(798,1080995317913796782),(799,1144046262788374702),(800,1144045712696983726),(805,309519165702428374188352053273),(808,9482747975546707091568),(811,14020088508101261893661),(815,1080994218402095276),(816,103369946803119916732571718),(817,9408924973208125759665),(820,14020088508101597700156),(831,4649119985813453864985),(838,1153058409174204585),(841,1148550404184391720),(843,633902377806125288379517304994),(845,38387453479847441721770046),(867,14351864145614343290884),(868,224496517633718386492145986908729745885438107503951876),(869,14499438098204019703812),(870,136904567234724),(871,14647012050793696116740),(872,16711491737),(873,14794766178158820032578),(874,14610172612439680614406),(875,15089733908562725355524),(876,123315045777652445849600045),(877,14351918195407746891782),(878,17248616520),(879,2892119),(880,13614134011299658858521),(881,3514653),(882,3547417),(883,99140403611455553110999107),(884,2760969),(885,11806488200064876650521),(886,3219725),(887,1211510086036922372),(888,3350797),(889,89464311009550906924777497),(890,14462598659850004201478),(891,1878052727834763290),(892,14794640053176776130566),(893,15237506060223909421101),(894,15089787958356128956422),(895,3481929),(896,3481959),(897,10219793473103403728900),(898,77380439965328049347960896),(899,1744450650320982405170890815881220),(900,3252503),(903,3449113),(905,3514649),(906,84628386370159656615223316),(907,1860054819986137113),(908,1058441031329284259),(909,3350811),(910,3416349),(911,14499618272979467206722),(912,3547421),(913,3481969),(914,111225787599531549473415248),(915,3514697),(916,3514711),(917,6287740115727710018373574700695556),(918,3252519),(921,3449129),(922,36574175336292354722398233),(924,3547433),(925,3186987),(926,11806208974138932191257),(927,132506990715081),(928,3416365),(929,3547437),(930,227052842434582),(932,31434100636496944452255752),(935,3547447),(936,3383611),(937,3416379),(938,3547451),(940,3350847),(941,58337681405925716353327257),(947,15200513451097743081492),(948,3252551),(950,3252549),(952,15705145479),(956,3449161),(957,109962035494984),(958,92369849450536),(960,1085473624947933318),(961,855787295844180131),(962,14610298737421724516418),(963,11806208975238712369193),(964,15053020595190753755202),(965,139648849444990),(966,1121502420355907646),(968,136901815623828),(969,3383639),(971,75264155698216344906809512),(973,125355198283876),(975,89070911914012),(976,103366442385541),(977,140754199969881),(978,14757827656764711682078),(979,10872717398),(980,74960485212608110414463124),(985,3514721),(986,100066430844982),(988,3416421),(989,3449189),(990,3481957),(992,106389641527147773028442129),(994,3449191),(995,89070643478552),(998,10872717436),(999,123156175028320),(1000,125355869315116),(1001,131952268050544),(1006,812122821726079750340384202820),(1007,8892362069009554022536),(1010,1148520721598988442),(1012,3088753),(1013,109961364316249),(1017,12885729344),(1018,1148547663124029610),(1020,37782916796574630708518941),(1021,15827770334388765138966),(1026,1153058409308528837),(1027,2576106208444534865832577618616342),(1035,12215083159),(1039,106389051208817216625778705),(1040,1523770),(1042,16174620807),(1046,11806208973589176516653),(1049,89070442151964),(1053,129207985799341),(1067,9445881516150924730551),(1072,15237406969484752117785),(1076,732891939128613175295111102489),(1084,837755300987019325),(1087,15302098972),(1091,128657692795015),(1098,500954135311920854818591356039379395412000),(1102,140754200338633),(1106,633900564601858820066032025753),(1115,131403183644837),(1119,77380144848955215286116521),(1124,1153058409979388088),(1129,136904701190297),(1140,128657692524572),(1142,100616656552069),(1143,12618144960201368461385),(1146,846777896022515845),(1152,1117023015084687404),(1156,77379554098212016862339113),(1162,756693258285949060),(1164,136905372475545),(1172,9445854494552153989304),(1182,127558852591751),(1183,58035154528355513948135449),(1184,307043284295520893648746291225),(1186,9187509982984530083992),(1187,684621367308001321),(1188,1121502422369615930),(1190,106113879220377),(1192,89464975272481545563455496),(1194,124523971543226079189901337),(1196,1148524020670529670),(1199,1121528813870170278),(1204,255046176679795860156679749640),(1210,1860056468783751209),(1225,14020088508101597437981),(1226,83571004678233),(1227,106389051204313617468227613),(1228,106389641527145573267013661),(1229,17614096554156082120578501895277133830),(1230,13208377720715449131055),(1231,12618009843414642122777),(1232,11342749830),(1233,13208364209916567019561),(1234,136903694819497),(1235,105561170247744),(1236,108203325431493744122060841),(1237,227061969379350),(1238,2150158270771006118228631549427716),(1239,3547457),(1240,1582191373794258791636246970105860),(1241,25942680003081725013854013281011702741382419578886),(1242,2629929),(1243,36574175403855696391274537),(1244,1153058409979240617),(1245,3383607),(1246,2629943),(1247,15301845071),(1248,869299743725060230),(1249,3383655),(1250,140754200363177),(1251,15369281670),(1252,140754200363191),(1253,9445602264933595480233),(1254,112713432015001),(1255,123158724812825),(1256,140754199969945),(1257,140754199961753),(1258,17046683749),(1259,11806353092076257017881),(1260,3416445),(1261,3121473),(1262,140754200436905),(1264,11806353092076257116185),(1265,17181909145),(1266,1121528813735747748),(1267,93699130181673592589459481),(1268,3449175),(1269,8560118009301034098824),(1270,106390084249006641569333277),(1271,132506722279597),(1272,1153058409979322537),(1273,77380440019362448849567784),(1274,136352864641096),(1275,487302628425351562695454515688255405555718),(1276,12550701213),(1277,140204444295361),(1278,1396151622572630038),(1279,10330793722806957973526),(1280,10330901836139807842326),(1281,77380661380303428462518344),(1282,1148547113166889158),(1283,12349374617),(1284,131957436235947),(1286,1724930340235698198),(1287,3449143),(1288,3300651859808483069471864088856859972223434756),(1289,819723306264944699),(1290,136904768422041),(1291,1630311),(1292,96718234826097956214775833),(1293,1144017671794532478),(1294,89464680084042320296747013),(1295,99136972084698533870510148),(1296,13909340484717530103846),(1297,129757741818020),(1298,8523265057397478129798),(1299,3449209),(1300,103366375350441),(1301,3383679),(1302,1031445275443667077),(1303,1148520721666203814),(1304,38387564232380474274332752),(1305,38387564223370525569056809),(1306,314470926117851349313292787760),(1307,15906676909),(1308,3121521),(1309,129757741351061),(1310,125906699059334),(1311,89464679944441726964629529),(1312,16712007833),(1313,2892097),(1314,1153058409308528824),(1315,136904701305001),(1316,1153058409979617496),(1317,176475777458198),(1318,1148554809076883646),(1319,111225787599528249327460393),(1320,127558718529700),(1321,2150158270771006118235229424582662),(1322,500914421643819640010762882085025894088710),(1323,1148554810352017592),(1324,1153058409308528856),(1325,140754200232119),(1326,4685968426419526008880),(1327,101715094208552),(1328,101715093749800),(1329,905324690440110216),(1331,120960776175769),(1332,16644571200),(1333,105563988983872),(1334,129757943210185),(1335,125907034898605),(1336,127558718398628),(1337,125907571646628),(1338,94568872706092),(1339,15237506058024617697321),(1341,869289847181066376),(1342,136350314561656),(1344,36574175403855696391118880),(1345,1121522214787023001),(1346,136904768561305),(1347,102258675392541),(1348,103366442426531),(1349,594281344819634413499311063176),(1351,127558718169252),(1353,100616656674968),(1356,136904768561336),(1357,12953428137),(1359,1148524020201087126),(1360,36573843362462369485029408),(1361,101166412365958),(1362,89464680079549716725309476),(1363,1153058409308422345),(1364,136904768299161),(1366,1148554810352140489),(1367,103365704179860),(1368,1720444883154165822),(1369,103366643630143),(1370,9187307297360724541576),(1371,869297544769233046),(1372,136902688121001),(1375,136902688047273),(1377,1031445275444060308),(1378,7969714102104837243016),(1379,1148520721666203798),(1381,27038940069582819687243708848268124998504821096452),(1383,101167351906367),(1384,111225861386506744800010320),(1385,106390158108042179981795401),(1387,111225344855152483302244369),(1388,111225344855152483302383633),(1389,2892105),(1390,1085496718383685828),(1391,209460656390166),(1392,1085496718383702182),(1393,93695551441260201340379161),(1395,1085496718383702214),(1397,127558718136453),(1398,127008962584740),(1399,10469974044),(1400,106115422945444),(1401,106115422781593),(1402,1121528813735911608),(1403,31133566390147654909009961),(1404,20805238791),(1405,1396172513494884393),(1406,1693419987324706841),(1407,15237474524030059487254),(1408,1693419986854944809),(1409,36573843362444225194147860),(1410,12483518615),(1411,1396148323769245737),(1412,89464347790447414392070149),(1413,125907840114851),(1414,855785096552456355),(1415,1062976521021759652),(1418,84628054328766330044620820),(1419,1153058409174204617),(1420,106389641527147772021833753),(1421,2109588490735310581555671108599816),(1422,125907236135076),(1423,1414224295399751739),(1424,11806208975238779346969),(1427,69521499670006186899742745),(1428,1085497268072390820),(1429,125907840041101),(1430,125906699264148),(1431,125907034931369),(1432,257511175429753319072771342344),(1433,140754200232089),(1434,299612925157436709689146867741),(1435,127006345191593),(1436,1445712109395959849),(1437,12617973917),(1438,12617973913),(1439,140754199847065),(1440,140754200043673),(1441,75264487554935696261357680),(1442,299615645498825792032363225113),(1443,299615645498785259636723654688),(1444,106389051208817216625811481),(1446,1396163717401862169),(1447,828762948092846232),(1451,1582191373794443236556237485244420),(1452,111229587628810733640753197),(1455,9187383881097264046233),(1456,869295894159401108),(1457,299612924825291730821159657504),(1458,17046683769),(1459,812120101421584147896101642248),(1461,139653278580861),(1462,70729171052472615723876506),(1463,217897094172621145327458762760),(1464,136901949841558),(1465,1085495068914647213),(1467,102815948374164),(1468,139654620758141),(1469,869298093518258324),(1472,1337626270846468134),(1473,11474271148208413655048),(1474,217903743338447527280149446664),(1476,1143983580557942809),(1477,12138380987250208456726),(1478,257519941175138855090450382916),(1479,1148550411701772486),(1482,84628054391824420939399176),(1483,12618009845614873600070),(1484,1040434329870999715),(1485,131403183644834),(1486,140204444491960),(1487,111225344855152483302449200),(1488,1080989263283986477),(1489,12953510045),(1491,96718234970215894344900633),(1492,1035937876733272169),(1493,99139185693987379016704008),(1494,1540314091997560919),(1496,7010591510958125113494),(1497,170434436194342),(1498,10872856700),(1499,812120101089506725772176728089),(1501,886403455692537632953221963817),(1504,1052318856164314291355876393040),(1505,767592948843667964506981982230),(1506,465527381592430225288310881750785798045702),(1507,13208440776058034790470),(1511,1396163716931960857),(1512,13208440776058035019814),(1513,77077913200372033326022816),(1514,136902151209108),(1516,8855234388183685071007),(1517,1153058409979633880),(1518,17281749012667219031494766579553607688),(1522,89464347821972611783745544),(1524,10957874945921974403120),(1525,111225344855152482161369129),(1526,217897094246408121622296969224),(1528,314463368523481624088825462792),(1529,1582191373794258791633498526580740),(1531,99136086609449551411879961),(1532,1121524408642224200),(1533,1764762774112797123438590556241924),(1534,1153058409979633848),(1535,103366442459299),(1537,2695465),(1538,742796666782169733297973993489),(1539,3122224120148755144278218918196238449356472324),(1540,89464679944432381115793433),(1541,84628386437713650757304337),(1542,2150175607069896720337866078683142),(1543,10921224649951181832200),(1544,13208337187766832390185),(1545,2292179711696442697310855957446664),(1546,3763460089245669244944),(1551,38387564200831634429665328),(1554,9372026982013452738758),(1555,136902083813440),(1556,136901815623844),(1557,136904768684215),(1558,12349243453),(1559,1121526065091354788),(1561,75264118602047520544956566),(1562,28413003779731519931858964),(1563,128656552149046),(1564,1008892082800304153),(1566,101167352037528),(1567,101167351922727),(1568,1080995318115123374),(1570,68173412114455),(1571,8782738975627823879990097253441544),(1572,2271892346101135253292025345753104),(1573,74961850415803443956621432),(1575,1153058409375342775),(1576,693303852728149318016837033992),(1577,45943867127314020116799512),(1578,1720444884228038750),(1579,1116958685198360647),(1580,1157562001888378944),(1582,1396184058366976025),(1583,125355600879656),(1584,11073978412),(1586,1121496916891770939),(1587,14093884491596093202491),(1588,846777896626495621),(1591,25636626511),(1592,210015244001311),(1593,11806208974139200757801),(1594,11806208974139200626713),(1595,10921269685947455553572),(1596,1585320401054588960),(1597,1657386792259280944),(1598,11007066173),(1599,140754200109240),(1600,1261056276323049479),(1601,89464347903035205851840537),(1602,11806488200064876781609),(1603,89070979162136),(1604,11806353092076257107997),(1605,9372067513853228417064),(1606,84628054292737532555853841),(1607,106115490046116),(1608,864785694038827049),(1610,103369946803080334313971775),(1611,84628054184644544429195281),(1612,15705145468),(1614,140200686051494),(1615,132506722279588),(1616,102815948415124),(1617,10920940892388331905032),(1619,89464348029139843910148101),(1620,119686534126683053747281926),(1621,89464347821974261319671843),(1622,540417582215828345356596821566431277760518),(1623,1860035030454681622),(1624,84628054328761381772492817),(1626,564532698138107373520033136656),(1627,15369281580),(1628,106115556016156),(1631,11806208974137992618001),(1632,594245072691046850945888796688),(1633,1720444884026351671),(1634,1071984270166646947),(1636,71946574860353840919886549875855400968),(1638,1153061708514549982),(1640,119686534117683002794442758),(1641,111225344823623436009480237),(1642,4685981958108927680553),(1643,9187343342102675169341),(1645,1148554809747972280),(1646,4685909891718998056985),(1647,4685909891718796730393),(1648,703177749821822150881258446868),(1649,136901479923860),(1650,900808995915759644),(1653,3247018808627060588566),(1656,11806479192865823367209),(1657,8560329690579020873890),(1658,106115221397652),(1660,6004209792437798451035541013176328),(1662,1720444884026662999),(1663,54503135050321405615291169881274523656),(1665,2892057),(1666,89464348038150891925479432),(1667,257519941175138855090450382856),(1668,14056927951404959334448),(1669,2576145825246207174060566898851862),(1671,36573474423075646063558681),(1672,1058448727910678691),(1674,84628054184646193965113349),(1675,2941239),(1677,140754200232129),(1678,26598397344520481106198536),(1680,102816686645417),(1681,1153058408301600951),(1683,140754602549415),(1684,136901748433065),(1685,3023169),(1687,18777536198219978401174215792364224537),(1688,309519165813032273039031902240),(1689,11806353092076257116191),(1690,2048741269480400219812491260272662),(1691,299612925157369155694736310301),(1693,3800421132487614578713),(1694,1860043827621445670),(1695,31133086873886977576738838),(1696,140754200355017),(1697,15495557789980689825824),(1700,31132238211059700178690080),(1701,1860056471602651198),(1702,84628386433217747979804692),(1703,26599578080260235085398024),(1704,12349243429),(1705,31435650307131915578294289),(1706,111225344864159682825420845),(1707,127558718398627),(1708,111225344864155832655814697),(1709,140754200109225),(1711,1153058409308160169),(1713,1153058407294894249),(1714,1860038329056813126),(1717,129757943210201),(1718,140754200436937),(1720,36574175403855696256901152),(1721,140754602934335),(1722,136905037226185),(1723,106389641527148872540430368),(1724,12617678885),(1725,11806479192865823391789),(1726,106115154419876),(1727,140204444229785),(1728,140203907358895),(1730,12617991831216364118086),(1732,812122821726039217393512292360),(1733,38387564205356125449076774),(1734,16711753897),(1735,106390084249006641569308697),(1736,111225861386506744732852297),(1737,574464631308560197744541761685),(1739,12617996333166656479257),(1740,15369576617),(1741,1153058409979617464),(1742,1153058409173942441),(1743,1153058409173934249),(1744,1148519072331473055),(1746,272378244514546306219145355289),(1747,29319919527920164951162950),(1748,140204444418241),(1749,11806353092076122742801),(1750,1121523316177961144),(1752,118757188673605),(1753,7969862735736215904406),(1754,1121522215793655977),(1756,140204444491929),(1757,140204444623017),(1760,140204444623049),(1761,38387564223371075928965168),(1764,11437445230550092947478),(1765,38386973864503724363726880),(1768,1148554810352263366),(1769,188569935462422),(1770,127558718357541),(1777,1661879945452511254),(1778,11806353092076122800153),(1779,12618036868861905264713),(1780,1148550411634647238),(1781,1459221259950268425),(1782,125907034775613),(1783,1121526064956678313),(1784,1085493417231065254),(1785,132506655170733),(1787,1148550411701772454),(1788,22972247214591635689095172),(1789,14130669884555758592073),(1790,106390158035981287140098077),(1791,74960116210164944627499156),(1792,3800421132487614603289),(1794,11584834533905108541466),(1795,125906699354275),(1796,9371783744745506840637),(1797,84628386370159656816549908),(1798,11806425149670295044137),(1799,1121523315305283753),(1800,108312969625734),(1804,1085496718316322982),(1806,84628386370172851560062996),(1807,13208377724013984391206),(1808,38386973832960382815485977),(1809,1080973869852729385),(1810,1121515067961434281),(1812,1157562000948854848),(1813,1157562006384918640),(1814,1144003376062832766),(1816,1067482317055287450),(1817,9482747939263225921600),(1818,14093884491596093153335),(1819,1157562000948772928),(1821,1157562001888510016),(1822,1157562001754292288),(1823,15237474527328661594185),(1825,990910678767403141),(1826,905319193217540233),(1827,131952738082928),(1828,9187505472237002850332),(1829,14093884482798926389303),(1830,139649319477374),(1835,1616840650576674838),(1836,309517654397539374763851620377),(1838,1044961022195466404),(1839,7084252354570109820987),(1841,309519165960682791220285775897),(1842,10872856710),(1844,684600475647549464),(1845,34156213174255431560331334),(1846,89070643617816),(1847,684603773108674584),(1849,11342749820),(1853,13023824702788266934294),(1854,15369281660),(1855,106389051208817216156344337),(1856,2535556245424471101235251376267289),(1858,1878069771338743868),(1860,4685981958111478079561),(1861,136904567234744),(1862,869297544769233062),(1864,1040457421293019305),(1866,65288783480757152201777297),(1867,1711498158918041660),(1869,217897094246408121622296969236),(1871,1042405963944572395698539233305),(1873,72544035579957352780800028),(1874,127008962584710),(1875,126455314186407),(1876,136355146989688),(1877,132507057823868),(1878,136904298733751),(1879,136905372541112),(1880,131952268189808),(1882,1040432681274597528),(1885,102815948243077),(1886,1085496718383685796),(1888,16644489270),(1889,869298094390616118),(1890,12953518237),(1892,7379517314305567694857),(1894,84628386437713650757320721),(1895,869296445122871350),(1896,125906699182228),(1897,125356540403766),(1900,15302311990),(1901,9187564044322872467510),(1902,9445818464106941358256),(1903,9445746394416463216788),(1904,1396176911541395503),(1905,1148524020469555370),(1908,1260143204043472814577201588117687783630356484),(1909,1396185707433091110),(1910,812120101421584147896101838865),(1912,9482743415871583944800),(1913,1116958684258836505),(1914,140754200354985),(1915,1080989268317118505),(1916,1080990369708310633),(1917,11275116584),(1918,15302197288),(1919,1117002666804453401),(1920,11611168925),(1921,15301845078),(1922,1867862),(1923,125359358976096),(1924,15302656096),(1925,2292179711696774707165239630397465),(1926,8855446054062535483441),(1928,9187451440589568508040),(1929,17047519358),(1930,125357211492416),(1931,11275280424),(1933,16643981413),(1934,16644866168),(1938,136901815509155),(1939,136904768544952),(1940,7010609527556194746520),(1941,1116985073611890761),(1942,128658431582372),(1944,136902151209124),(1945,26296534919090384597655577),(1947,1148547113099509926),(1948,96717644530287597777657881),(1949,1720480069539602519),(1950,1396146123604926483),(1951,125906632155284),(1952,1026889441228628029),(1954,11806353092076055748637),(1955,103366375186580),(1956,100616321048724),(1958,1117019164847710249),(1959,828762947824410776),(1962,299612925157436709688140177437),(1964,1121523316177813670),(1965,1157565308677783648),(1967,11806425149670160785455),(1968,1117025214645706872),(1973,8449581673792694198408),(1974,136350784594040),(1977,900812295525097609),(1978,136354811125880),(1979,16644350072),(1980,1121491426313740436),(1981,1116993324244476024),(1982,1116981778298609784),(1983,60453338465722316868493460),(1985,101166076862597),(1986,12349243513),(1987,100615582810233),(1991,12885893184),(1993,11806208974138261184544),(1994,136901815509140),(1996,11806208975237772812317),(1997,17047683198),(2000,977366891315003420),(2001,15301836921),(2003,1867897),(2004,100616656593017),(2005,991318),(2007,7969822202789545296020),(2009,8120967257),(2010,8892362086603887812806),(2011,136354743689336),(2013,136351791128696),(2014,132507057823948),(2015,16175112393),(2019,12282175609),(2020,37222765357876624705280241754222755976),(2021,1031447471044444256),(2022,72542928649196196112113708),(2024,1860047126223708198),(2032,15369281576),(2034,13208364209366676987945),(2035,1117018614286942328),(2038,136904701452441),(2040,136901815410841),(2042,12550865053),(2046,1116981778029936668),(2048,101713147510824),(2049,129757943210147),(2052,11342749740),(2053,103912170799148),(2054,9187559537972519706665),(2055,136350515789864),(2059,1612349146718330947),(2060,131956764614768),(2063,136351053029496),(2065,2109610787560398836092710112460808),(2068,65288783422205408773832849),(2069,70124486763723117422739619),(2073,131956697178224),(2078,9187505470034422366236),(2079,8539350060384003834902730238009352),(2095,792333615151501756252408750105),(2096,125906430664837),(2097,125354527137816),(2103,1117018614018506872)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2472781 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ee0cf8da91089 0xfd42ac448d87da 0x20c4700883d0b5a 0x236e0cf884509e2) (w 0x380441e803d1279 0x26ac1ec48eb89e2 0x34d411681670e5e 0x206c16c81cd055a)) (q (w 0x169c10e8091010e 0x13c4073804b1082 0x221c1b3807685b3 0x59c0bb80bf0f3e) (w 0x14001810101fe 0xdb45264077887a 0x1dc38589bb05e6 0x67c42286af05b2))) (q (q (w 0x1a0427880e70096 0x13643e7852511d6 0x211404780050006 0x13041f6828d033e) (w 0x20c446d8839091a 0x21144fd83ec85b3 0xb6616c882b033e 0x12360cf8d7f1089)) (q (w 0xb661f682d9102a 0xfb60cf84e11089 0x4640148c870359 0x20541f68db9064e) (w 0x23c04380370072 0x29ac000878b108a 0x14001819f05b2 0x1c8c3d788948053)))) (q (q (q (w 0x2fb4388870f06da 0x1e2c23e81830202 0x67c00080050006 0xfb626584f101ce) (w 0x143430c8de30c9d 0x1e2c1b68d730d46 0x67c00080050006 0x5d44198ede8d03)) (q (w 0x17c43408bed02ce 0x1ab452c88391092 0x132c41e83ed106a 0x13c44188e0101ce) (w 0x169c000878b056e 0x20ac025828d1082 0xc16c8a6b0052 0x1a060cf8845000a))) (q (q (w 0x13643e783ed1061 0x67c42280050006 0x169c014804b0d02 0xa3442082b71056) (w 0x1400182d914d6 0x1aa41b68e9a8053 0x39c26380bf0306 0x12cc3e785250c7a)) (q (w 0x114c24585b71062 0xfac26e8429085a 0x244047803d006e 0xc3c5843d09e2) (w 0x67c4228001000a 0x46433e86a0885b 0xdc01c89cd035a 0x43c5808f010e))))) (q (q (q (q (w 0x139c002800314d6 0x23c292819f108a 0xdc54585b70c7a 0x10f40488087007a) (w 0xadc216881509ce 0x140018a6b1082 0x20546dc819f108a 0xadc3c58029085a)) (q (w 0xc16c8a6b0002 0x21040cf8845000a 0x1aec3434029851a 0x67c42284d90656) (w 0x2cfc01784868233 0x29ac000878b0d5a 0x14001811905b3 0xa440c819f108a))) (q (q (w 0x67c6af8844885b 0x3a242be883c88a7 0xf401d884d0c7e 0x21040cf88450122) (w 0x367433a88388d03 0x1a8240dc19f108a 0x1a0435784530c7a 0x1f3c146843d0122)) (q (w 0x211419580050006 0x20c40148819033e 0x246216808f0a4a 0x67c42286af1389) (w 0x173426e8a8a88a7 0xf401b80911056 0xa340cf8845010e 0x24621680291032)))) (q (q (q (w 0x67c000802f0f15 0x2112146c0050006 0x3f22419c19f1552 0xdc01c84e1156a) (w 0x67c422808f010e 0xa3440a832f106b 0x2064216809114d6 0x211400280030052)) (q (w 0x13845334029833e 0x116422e819f108a 0x20f2048c8150052 0x209440c894712be) (w 0x24407a803d0076 0x3d62216c19f108a 0x67c422803d0076 0x1e2c2e28452902b))) (q (q (w 0x2ec7008e891032 0x13c40028003102a 0x206a426c19f108a 0x20643c5832b0d5e) (w 0x140018e011d12 0x206e0cf884509e2 0xcac34085b919b5 0x1c42340c19f108a)) (q (w 0x206402580771782 0x166440d883d0d02 0xec42688390c22 0x13442f2843d007a) (w 0x13c4014883101ce 0x2104424847d0122 0x1400187cf085a 0x12c24783ec80ef)))))) (q (q (q (q (q (w 0xc535828d056e 0x210403b83ed800a 0xc3e78831085a 0x10a203bc091000a) (w 0xdc03b882b09ba 0x11640cf8845007a 0x10a203bc02908aa 0x211401e803709c6)) (q (w 0xa422a8459033e 0x11ec293409180ee 0x67c42286bb0a8a 0x1dc014845508ba) (w 0x2e743c5408f811e 0xc0478a6b0002 0x1dc0cf8845000a 0x39c2658c34885b))) (q (q (w 0x12cc05f810d090e 0xa422c845d000a 0x13c40b380911056 0x1514418850d085a) (w 0x43c586ad0a9e 0x14001808f14d6 0x115422e819f108a 0x211426c80770052)) (q (w 0x2ea014c077033e 0x15942e94077948a 0x2462d980ba811f 0x1902086c5ab0175) (w 0x18cc05d442d8aca 0x11ee2ba80ba88b3 0x2ea243c57b0175 0x15e405d45758aee)))) (q (q (q (w 0x15e62bf80ba8aef 0x18f210dc5650435 0x159410b457b8aca 0x8662b28218842f) (w 0x2ea2bfc5b50175 0x16dc05d45ab8b5e 0x16ce2dd80ba8b5f 0x2ea2dac5b90175)) (q (w 0x16b405d45b18b62 0x16de2b285d08b5b 0x2ea106c20d0175 0x18e405d45b98c5e) (w 0x174631d80ba8b77 0x2ea2b9c5730175 0x84405d45d38c6a 0x82610480ba8423))) (q (q (w 0x2ea109c2130175 0x2bb405d461194b2 0x18ce5c780ba8c5f 0x2ea31ac5651751) (w 0x1fd405d4639940a 0x18f666280ba8c77 0x2ea320cc2f0175 0x33cc05d4681944a)) (q (w 0x20666f480ba8feb 0x2ea415cdd10175 0x357c05d48319b5a 0x15f62be80ba907b) (w 0x2ea424cd410175 0x2b8405d484d9652 0x225661280ba910f 0x2ea46dcdf30175))))) (q (q (q (q (w 0x386405d48eb948e 0x247677a80ba91e3 0x3be2498cb990175 0x1594753493d8aca) (w 0x234e46980ba928f 0x2ea4afcf370175 0xe9405d496b9d6a 0x61e0c380ba874b)) (q (w 0x3a8a4bfc5651e99 0x3a9405d49818aca 0x261674880ba9307 0x2ea4d5ce0f0175) (w 0x2a9c05d49c5966e 0x9662b28258939b 0x2ea4efcbdb0175 0x1e5c05d49fb95ce))) (q (q (w 0x5262b281488f2f 0x1b9a502c565164d 0x159462046e78aca 0x28966fb80ba9417) (w 0x173a20fc41f0175 0x159414145cf8aca 0x201640280ba8507 0x2ea522cb0f0175)) (q (w 0x15946194a479fda 0x1a5e34b80ba94b3 0x2ea532cbfd0175 0x157405d485790ae) (w 0x28262b28a088abb 0x2ea2b2c5651149 0x210205dc839102a 0x67c4224815904a)))) (q (q (q (w 0x20e64af8770904b 0x1ab401e803b1212 0x43c587a7104a 0xc5358029033e) (w 0x19d43e64841800a 0x1dec58b88458f36 0x1e2c356877d1082 0x20940cf8a6b0002)) (q (w 0x346a420c003000a 0x210641288410d76 0x210410e82d90232 0x20940cf80050006) (w 0x1e9a08cc82509b2 0x1e7c7f887c707da 0x1f3c412834306aa 0xed400280030232))) (q (q (w 0x1f1c2708ac485b3 0x59c0be81830f3e 0x1f3c41280370072 0xfb600280030232) (w 0x13ec6bb8c0d0f4d 0x1f3c413802d06b6 0x1ecc00280030232 0xfb416c83c10eca)) (q (w 0xb426187a6805b 0x2ec0fe82a50872 0x356432a85d70be2 0x1d843b187330e46) (w 0xadc16c83ed0782 0x11f43be848f09e2 0x1400181190f9e 0x28c430c8578805b))))))) (q (q (q (q (q (q (w 0x3a2428980bb0be2 0xb453586af0f16 0x1f3c01e803b08fa 0x123c3d388250232) (w 0xa9600180050efa 0x38cc35580010f15 0x67c00280030fa6 0xa943e642d9904a)) (q (w 0xa96002800305b2 0x35fc3e38e011071 0x19d405d43ed8f16 0x1f3c3e687a71d12) (w 0xfb400280030232 0xec3e6802d14d6 0x209401484f1007a 0xc002877d0f4e))) (q (q (w 0x38044f187c6805b 0x209401e878b1056 0xa943d3877d09e2 0x14001802d0fa6) (w 0xcb406981168177 0x209401b803909c2 0xc0cf800114d6 0x23c43b84117800a)) (q (w 0x2ec08b87c71c02 0xa4278803d0076 0xb43e987a70efa 0x20d2014c0050006) (w 0x4643c58d7f064e 0xb60018005104a 0x1dec01684311089 0x1401e88250052)))) (q (q (q (w 0xdbc6a4402d8006 0x1e6c68587d28177 0x10c42e480e7098e 0xc84531868b0f8e) (w 0x1f3c01e80370072 0x1dec26e87a70232 0x453588250052 0x13c40fe819f005a)) (q (w 0xe600180050efa 0x20343cd870117a1 0x188454586950b86 0x7f401c82d90d72) (w 0x1df4043803d006e 0xa43bd84dd09e2 0x1f3c3d38513104a 0xb40008a6b0232))) (q (q (w 0xe60028003033e 0x16bc42486b91515 0xb40008a6b0072 0xc014877b09ba) (w 0x21c01e8037000a 0xa608c8825033e 0x29ac419828d0f8d 0xec2da8486805b)) (q (w 0xde0148825007a 0x87400280030059 0x209455c802d8052 0x3a243d340398052) (w 0xdc01c877b0077 0x1f3c40a84530f16 0xc01680290232 0xec3e7402d800a))))) (q (q (q (q (w 0x1dec01b88150232 0xa4412802d0b9a 0x20d201cc0050006 0x46401c878b091a) (w 0x209419780050006 0x206c3e640398052 0x1dec40a80370f4e 0x29ac08c87cf0b9a)) (q (w 0x87401c87c7051a 0x209400280030052 0x160038003805a 0x1e35c867b1129) (w 0xa628b8c710a6d 0xb64658ec310ed 0x3fa018c0310e0d 0x1b9464b804b1422))) (q (q (w 0x16b42af40378e72 0xee33889888073 0xe5201ec0030131 0xc3c040878006) (w 0x45e00182c08133 0x256208cc0030415 0xc145419f8006 0xa2e00189c08417)) (q (w 0xe72146c003057d 0xc34042a58006 0xb0600182ca857f 0x232165c0031341) (w 0xc0d4408d8006 0xb660018e648353 0x2a8a0c8c0030321 0xc51e43958006)))) (q (q (q (w 0xfb60018982873b 0x93a1fbc00307ed 0xc708424f8006 0x123600189c688a7) (w 0x15721d5c0030755 0xc0b6448f8006 0x5b633889868007 0x13c64c3878d10d5)) (q (w 0x49e1288f01024d 0xa240ac80b10079 0x144c4b040b187ae 0x7cc71088f284a3) (w 0x10ec0f2894515e2 0xc8446e896110d6 0xed47158e290352 0x21ac700802e8abb))) (q (q (w 0x242c000898b0352 0x24cc33b88dd0aba 0x3746a7455d92c2 0x296467145c996e2) (w 0x387408080bf01ba 0xdb44f087610e1e 0x30e444483550b92 0x26243568f5b0046)) (q (w 0xffc33b80011316 0x12c4b084cb061e 0x2554444467b914e 0x38a45d185131aca) (w 0x19ec4858e3d1c76 0x6a4435851d0996 0x24cc4b083ff0aba 0x38f433a89770abb)))))) (q (q (q (q (q (w 0x1a067238af08cf7 0x59c27080d30229 0x1eac6c789ed10d6 0x25dc11888dc8e0f) (w 0x1a641b6855d16e2 0x130c38389c31456 0x144c06e893307fe 0x21ac07388dc8463)) (q (w 0x8c426e80b51c4a 0x19ec34340b5942e 0xcac4d583b5157e 0x222405a88ea8463) (w 0xc0a05ac96d12c2 0x2e8c05a455d841a 0xed46278e3d1c76 0xcac4b080e711ba))) (q (q (w 0x19ee0238b66816b 0x1c1e27b84fd1981 0x2e5c09086f70f29 0x1c1c29a84771982) (w 0xe1c314869a8a6b 0x189c567869a870f 0x1dd43d5867b0a6a 0x38fc1ff838702ee)) (q (w 0x94655b88f304a2 0x9444c5839f16e1 0x16042da8ba31112 0x39407380b511ba) (w 0x2584435893312da 0x130427084dd09b2 0x2d619580dd0462 0x21ac000802f1315)))) (q (q (q (w 0x19dc195832f1216 0x2b6c5fb4231843a 0x38407f42519632 0xe1e53b872e865f) (w 0x20f229ac32b1b39 0x1014243469b8656 0x3fc0b98b568e0f 0xe6c08c47718206)) (q (w 0x4621cdc1910342 0x29b202cc0590516 0xddc1df41198b56 0xd445a342a7854e) (w 0x1e3618690608f03 0xba3e3c5a915f9 0xd541e047d3843a 0x40fc4418c390ec2))) (q (q (w 0x2814025830f0046 0x285c218892d139e 0x3c344b8896d0b1e 0x3d43e988a10912) (w 0x20566d489050cee 0x16b40c386391e59 0x206e20f84048c73 0x20542d68c2b0c72)) (q (w 0x19dc6d489050fa6 0xab42fc8406902b 0x17142de88a112da 0x22ec4b989710b02) (w 0x24b41ff868914de 0x448283211062 0x20544ad867712e6 0x20944d28430904b))))) (q (q (q (q (w 0x24141908831142e 0x19dc40a89730002 0x101c4b9481581ea 0x2f641ec482592da) (w 0x150c107810f01e2 0xe7c3578b710a02 0x22ec2fc82ad104a 0x25c457a8a6f12da)) (q (w 0x40fc6a1420f9142 0x3c347ad8d9a8a87 0x17241b68543056e 0x8c4418c3906aa) (w 0x83c482800112e6 0x2284502804b0b2a 0x130407a867712e2 0x256c26e892d07fe))) (q (q (w 0x1f4c4b9420f902a 0x362a2a1c6770002 0x2bc42c68821070a 0x150c4828c591c52) (w 0x14744a288d703e6 0x3d4107861703ca 0x256c26e892d07fe 0x2814450420f902a)) (q (w 0x1374107830f064a 0x1234528420f902a 0x83c2e4c5ad0a87 0x1982107cf09102a) (w 0x1c2c08046618f26 0x6f41398b9a902b 0xe6477183d50d46 0x2a92139c3211e62)))) (q (q (q (w 0x370a412c7cb0e72 0x209e2c785f9055a 0x1f3a419cfcb1e11 0x219419388331f06) (w 0x77478347cf841e 0xc9c4b880d305d2 0x83e3e7820f10ca 0x2b1a3e7c3271679)) (q (w 0x1a223f2c7e502be 0x19c44b748338b5e 0xe52107c971041e 0xe5241ac31f01a6) (w 0x68481448398646 0xf9c3018484907b 0xc241744603888a 0x8ac02286d49083))) (q (q (w 0xc2c1744845995a 0xb1c1b189ca90cb 0x22862f286409107 0x3622452c32d1429) (w 0x36c75d48bb8996 0x2016402803891af 0x14ea0d7c1af11f9 0x1562478c47709f6)) (q (w 0x23ce23d88950bba 0x15aa482c8490809 0x22d2484c46708d6 0x24b646188c11b82) (w 0x341a4aac4c91bcd 0x119c232804b0b2a 0x20947f2495988d2 0x256e00088fe904b)))))))) (q (q (q (q (q (q (q (w 0x255a4afc683129d 0x1ab435d895b92b6 0x17c4735496d929e 0x17144a5894312df) (w 0x119c23285810b96 0x3ab4107497188d6 0x255c35788fe92e7 0x31e463789838306)) (q (w 0x1e4c4f487ab1016 0x268633b896d041e 0x374073855d11a1 0x24ec4e789a1097a) (w 0x16d423484671532 0x277a2aec67712da 0x138c10749ab8d56 0xf8432c855889c7))) (q (q (w 0x11945fb84171296 0x31e220bc04b08ce 0x28ac3d786951306 0x11a423587750ef2) (w 0x196633b896d041e 0x123a4b6c4051031 0x135c107448f8b66 0x16ce356820e89af)) (q (w 0x83a26cc4d9041d 0x1aec10746ad8d6a 0x1396272820e8d6b 0x83a26dc4db041d) (w 0x1af410746b78d6e 0x66e0cd820e8d77 0x83a282c505041d 0x122c10746b18d62)))) (q (q (q (w 0x140e281820e8917 0x83a29ec53d041d 0x124c10745238a46 0x125624a820e8927) (w 0x83a24cc499041d 0x69410745418a82 0x6560ca820e834b 0x83a0c7c18f041d)) (q (w 0x153c10741a7834e 0x15162a2820e8a9f 0x83a2a4c549041d 0x14a4292420f8a96) (w 0x127e294849e8a4b 0x1b1224dc5290935 0x14a4274454b8a52 0x142e294850a89d3))) (q (q (w 0x6aa0d6c5290359 0x14a435f41ab8a52 0x14a629486c28d7b 0x20f2068c4df01a1) (w 0xd4c79c43298652 0x10e62d384388d7f 0x19ea238c58f08e1 0x1abc139467b89a2)) (q (w 0x16d64b885b484e7 0x21a230ac3530c29 0x166420846c38b2a 0x1e35780068823) (w 0x15920aac16b02a9 0x134420b416b864e 0x2642e9866c882f 0x153c0ae81a7007a))))) (q (q (q (q (w 0x119c6b2415d8a8a 0x1394343456588d2 0x152405985448d8b 0x119c232896e8167) (w 0x253a2a2c95308d6 0x169c2d1889b123a 0x1a3241ec3ed124e 0x163c4a7889b09b2)) (q (w 0x249a41ec83d0b16 0x16642c1894f1092 0x20f641e89430b2e 0x23fa434c67512a5) (w 0x250a4abc9571b52 0xadc4ab486990d2 0x1f5c4058c7b18de 0x7f42b889c30f8a))) (q (q (w 0x1a3430888d11136 0x11ac23384d914b6 0x19c44a7483d907a 0x254c4a58869107a) (w 0x255e3388952907b 0x253a4b8c4d9129e 0x21a441e89571492 0x16cc4ad483d92e2)) (q (w 0x20e2434c94f0d6a 0x19c4434495b81a6 0x252a41ec953107a 0x30ac75785810a8a) (w 0x15164ab894f09ba 0x1c044af85811211 0x39c25e87991342 0x11a4233854511a2)))) (q (q (q (w 0x131c4ab894f09ba 0x1374419883d1276 0x31e22a2c957129e 0x23440c180e71cf6) (w 0x119c190830f11fe 0x131c4ab894f08d2 0x285c2184869907a 0x32d44188d8d11ff)) (q (w 0x3d449d88690a8a 0x10cc041808100fe 0x253c26e8437086a 0x6a44df454592ae) (w 0x253c4a9854510be 0x36c46d3454592ae 0x34c5208581171a 0x11a4233846509c2))) (q (q (w 0x24ec2618957129e 0x242641e8545124e 0x252c4a187db0e49 0x106c04885ad0ef2) (w 0x16d444d804b12b2 0x11ac23384650b02 0x130c4ab894f12a6 0x20f42a289271276)) (q (w 0x1eaa235c90910be 0x106c07b8c790aca 0x268425e865908ca 0x217c434846b0d0a) (w 0x130c4ab894f1212 0x20f42a289271276 0x250a232c46908ce 0x23442ae851d0b0e)))))) (q (q (q (q (q (w 0x253c4d084bd01ce 0x119c41e84c312ae 0x119e49d885f08d2 0x168465a841708f5) (w 0x1194233889b12b2 0x21a423586850cb2 0x1014261890910be 0x20c040807f1276)) (q (w 0x20f421b84350866 0x15144938957129e 0x8341e2823880ff 0x16c40f28b2f138a) (w 0x188c15086528103 0x8e63f786788107 0x10a2150c5c113dd 0x144c62a4417892a))) (q (q (w 0x1a1c19688ca8867 0xab439a431b8636 0x10de0d3828a886b 0x85a232cc470fe1) (w 0x1fc4d944678376 0x11ae03f8b5688d3 0x1b5224ac07f180d 0x1fc3c2454580fe)) (q (w 0x159603f8bf28abb 0x2122dac07f0db5 0x1fc37a408580fe 0x1b5603f86f88cb3) (w 0x1e2236dc07f0df9 0x1fc38f46f580fe 0x1b4e03f86d28df3 0x294a364c07f0d91)))) (q (q (q (w 0x1fc39546fd80fe 0x62603f81888e3f 0x27da392c07f19a1 0x1fc5fd472b80fe) (w 0x1e2603f89b08f0b 0x32a20e3c07f038d 0x1fc0a9483d80fe 0x217e03f89ac82a7)) (q (w 0x2b2a36cc07f0db1 0x1fc4cd486980fe 0x234603f8c489137 0x179a237c07f08dd) (w 0x1fc01b45e780fe 0x1dc603f8770806f 0x151203fc07f1089 0xbc46348458d9e))) (q (q (w 0x242600082b70562 0x1c2272c4e51665 0x30da005c00b0896 0x5d415e40718a06) (w 0x24ee0698aae924f 0xf9c2aec76d0ab9 0x252e2c58b449287 0xcc444b86770289)) (q (w 0x253e1908af4828b 0x398c4a9c4d91a35 0x346a4abc5f906ae 0x255e4ab893909ba) (w 0x255c4c5894f16d5 0x256650b8fb492af 0x257e069831f0229 0x25c6069848d05d1))))) (q (q (q (q (w 0x1be20dec1bd08a5 0xa4401e45fb8bf6 0xa74155846a8523 0x1b0c3798be50396) (w 0x40fa14ec1fd0096 0xc3c52d85810982 0x69c01e49839392 0x45c335499b832a)) (q (w 0x19ae08583da822f 0x9dc054815b0521 0xa341ea427784f2 0xf5213cc39f1b42) (w 0x6540d3828d033e 0xa3659c8e0c833f 0x34ca148c34906de 0x101423d437386e6))) (q (q (w 0x58e0b185249343 0xf541eb81570119 0x138c3454157863a 0xff42bc468b8b9a) (w 0xd4459049ad83e6 0x26ce4da86f29363 0xdbc01289bd0f0d 0x33342918116936b)) (q (w 0x180c32a41178c62 0x180e39187bd0aa6 0x2a2472680d516c1 0x1a1206ac365063a) (w 0x34a470447bd9916 0x21c44ab864b118e 0x136410e87bd12b6 0x185c4be83250d0e)))) (q (q (q (w 0x35444789dd1316 0x27f447c49579322 0x1f8466988c71a52 0x255c48887fb0e9a) (w 0x13644be898b01ce 0x185c4ee89670982 0xc9448e86870f7a 0x238c4ad8871043a)) (q (w 0x79475e47bd9f36 0x244435a8b7892af 0x256c438817502ee 0xe524dec9910f7a) (w 0x19c44c789bf864a 0x26444de888f01b2 0x3f405f8394937b 0x132c4de87610e1e))) (q (q (w 0x39c1928abf1272 0x256c43888e312ce 0x40401f8bc29383 0x1b624e2c70f141e) (w 0x1ff43d7868f132e 0x172c35b84ff138a 0x2424157898b0db6 0x4cc39e83c10536)) (q (w 0x34a444788c71382 0x39c0f088f91fea 0x24e44b383430996 0x263c1928abf1436) (w 0x1ef447189251096 0x256c43889bd1322 0x4cc33b8b788267 0x398c49c41339322))))))) (q (q (q (q (q (q (w 0x31647158abf0bf2 0xd0c1b188c716f2 0xc7406a8a1b111e 0x1ef44c881331222) (w 0x1e2a06ac95b10e2 0x256c43280db169e 0x35672680d50616 0x219406d8a930009)) (q (w 0xabe26c8a5a8267 0xda478080750f15 0x223c19380ca80eb 0x32e0c1817d10e2) (w 0x1e2c19381e905d1 0x76450346d99c5a 0x1d236cc3270db2 0x21c40ba888f0a0a))) (q (q (w 0x1d60b380cb0db2 0x1e22065c0b70079 0x1594060810102d2 0x29920b4c1f50ee2) (w 0x3b1443b41f58d72 0x1e7c0f487a08db3 0x1b4e36987a48e7b 0x1cf23b8c2b51a09)) (q (w 0x34c7a4473d97fe 0x15a42c084868f17 0x203c39484b707fa 0xbc40f986790a26) (w 0x131455888110e9e 0x12178cd4b0fce 0x2a2416c44b783aa 0x1e9616582ea8ad3)))) (q (q (q (w 0xbd433c856719f9 0x27a43a787e71016 0x131425c879d0f26 0x1b7c1e545678a26) (w 0x1ef622e84408dbf 0x3e1216bc31f05ad 0x15da3fec31f01a6 0x160449b8619083e)) (q (w 0x19e43e38cfd03e6 0x1d3c3f3880b05ea 0x12e43ce879313d2 0x1ff443780e70ace) (w 0x243c1ac8b2f1156 0x131433888211f4e 0xbc41c2837b0a26 0x159e0868c9e85e3))) (q (q (w 0x122bbc73d10e9 0x75c53943f187e2 0x1ff620289848e7b 0x203e4b284c9126d) (w 0x148247cc6bb130d 0x261626483ff1cae 0x26f6069831705d1 0x25924c0c981111d)) (q (w 0x12da4e0ce890cea 0xc5c08d89bd004e 0x9e27080590736 0x3dea02cd00f1379) (w 0x136c08d4027804e 0x3ea40134317834a 0x12de34f8a028737 0x1bf205bc499016d))))) (q (q (q (q (w 0x4524dec121023a 0xc040ad8f7f09be 0x56e18680ef01a6 0x124e2c30d1f5d) (w 0x3c4a4e3c1e903b2 0x10142bc49c98352 0x16602c88a89397 0x2192106c20d1879)) (q (w 0x16454949cf82f2 0x403c45489cf1152 0xbf408783d880b3 0x1aec4cd83d885fb) (w 0x403c0bc8b7a939f 0x277e454831d1512 0x1ae446380011165 0x138c4e649e18d56))) (q (q (w 0x43e988c693df 0x1abc7e688c693ef 0x1ad45a049fd8d72 0x27864f088c29407) (w 0x22f2502c6751189 0x230c4298a050352 0x28461cf8a4c90a7 0x379c37c80e50a3d)) (q (w 0x132c1ff8d850976 0x380418788ae8a3f 0x227430888b51172 0x1a1c4fb8891117a) (w 0x231c2d9885309b2 0x281446188b30002 0x2f4c33186848df3 0x380426c86108cc7)))) (q (q (q (w 0x230c19086f89437 0x1be446186b50d0e 0x29d237cc8c309b2 0x24143194a3d81b6) (w 0x281445e40918122 0x230c45a889d0c67 0x275c66488ae949b 0x1f8c3ed89af1306)) (q (w 0x224446186f90306 0xbba4c1c85313ee 0x169c4c185a7056e 0xadc526804b09a2) (w 0x44fb88c71122 0x2cea177c6f910a6 0x5dc4c1c8751972 0xc8437c88531632))) (q (q (w 0x293617788b31186 0x1be452684ff1305 0xbbc4598321118a 0x1dc3e84a4d9186) (w 0x1ebc45c87791b12 0x11f426888c5149a 0xc84429804b0df2 0x293646182ef1166)) (q (w 0x22cc52685351121 0x18ce31988c305de 0x18cc45a8c7f1185 0xbbc45988c30642) (w 0x38043cb861085df 0x22bc06b87d08c67 0x214c45c88c51c02 0x2304461832114ca)))))) (q (q (q (q (q (w 0x232445a479785de 0x230446183210f2e 0x366c3e8479785de 0x24470088af061e) (w 0x22cc00088c7125a 0xbbc46088c50f2e 0x1e5e42988b91186 0x230c3cb89dd1121)) (q (w 0x1f42177c2ef1182 0x230c4628a990b86 0x230c4fe86f88f2f 0x169c5db48c985de) (w 0x16b42ac889107c2 0x17943bc88c911d6 0x2c6473188bd0f5e 0x22d4268847d0c96))) (q (q (w 0x21d427f81770f2e 0x230446286f910a6 0x230c177831513c2 0x53c45a47979746) (w 0x23144618b190d1e 0x1ecc3af89d90306 0x27dc44881f90eca 0x1e5c45986f910a6)) (q (w 0x22f417789e11182 0x8c43a414f940a 0x1e5c294814f09fe 0xbbc4f088c50df2) (w 0xd3c4a488b2829f 0x28f443a81bb06aa 0xc3c17287911676 0x53c1a188c51186)))) (q (q (q (w 0x1e5e26e8832829f 0x22540c385dd0c81 0x163c5dd489588f6 0x39c28988069193) (w 0x13fc0bb88b9098e 0x231c37c88c510a6 0xc844c1814f115e 0x278446186f90a52)) (q (w 0x35d445e480785de 0x2c642f285f1116a 0x1d944ec87b30d1e 0xd5427f84630ebe) (w 0x230437c8183118a 0x22cc4fb889113c2 0xbbc46188070d5e 0xb6c54c48b990a6))) (q (q (w 0x22f62e186cd073a 0xdbc32085e51a5d 0x27e445884610522 0x22f445a85a7091a) (w 0x242437c88af118a 0x22444f088c1029e 0x21d406c88b313ee 0x230c40386af1172)) (q (w 0x23143e8885305de 0x1a8c45b833a829f 0x12cc0de833a85df 0x118633888c4837b) (w 0x124c26b895907d9 0x1be60ba8d148927 0x12ca11cc7130471 0x2d3c16c43f187e2))))) (q (q (q (q (w 0xc2c16582e901a6 0x201e0e18c0e8fa3 0x2db2429cb0d05b1 0x57e078815f0126) (w 0xa1e143827f0771 0x2620a7c461029d 0x56401e4099832a 0x2c605883d482b3)) (q (w 0x1aec1eb809907a9 0x6562d48c828133 0x118600680190451 0x157c2b0810d0c25) (w 0x1cb6396854490eb 0x2246021804708d5 0xbd40c480c302d1 0x1f9c4dd80e3160e))) (q (q (w 0x1fc4372810101fe 0x3fe2f0857881c7 0xbca026c04d12a1 0x270c4ce416986f2) (w 0xbce1bb8ee08313 0x2d32274c4e90965 0x345424a45e186da 0x22be27f8b48892b)) (q (w 0xb9a458c78905e9 0xe8c29248b3863a 0x195245ac6a10d46 0x16446f48b78902) (w 0x17d45f48c0880b3 0x1344267886c9173 0x230e0878bb09183 0x702462c2b315ad)))) (q (q (q (w 0x1014047821101fe 0xb0c1f783f9000a 0x3fe246855b0ac2 0x1962463ce570ad5) (w 0x14e20c2c171030a 0x1512484c53b09d6 0xfa2496c6cf01d6 0x1a1a2aec3dd0aba)) (q (w 0x2566195894989b2 0x1b5a4c1c6b51291 0x24a236bc6f50362 0x37c03f49298d72) (w 0x1f5c3f189bb0e72 0x209c327838b071a 0x163c0fe85f9055a 0x276c706407f8c42))) (q (q (w 0x6243ae49db8d1e 0x1bc437a41899ebe 0x45e30281168de3 0x3942a282a310d1) (w 0x31ca4f0c0e10d9e 0x26ce15181fb1366 0x362400c848113c1 0x1ccc3bc81031946)) (q (w 0x2cc41e087610e1e 0x132c02585a71a9e 0x39c3fd401987fe 0x27de73d8d7693c3) (w 0x2252458c38d1161 0x177423d48958b5a 0x281626c8a4893fb 0x146c0728a0d0d31))))))))) (q (q (q (q (q (q (q (q (w 0xe1419a451b899a 0x28e5cf80a28d33 0x14e2213ca17084d 0xb9a0a6c515029a) (w 0xc841b18bff05b2 0x60c0f08f04941b 0x224e7648892947b 0x2162526c2b706b5)) (q (w 0x418c4374a51984e 0x296632588fc94a7 0x29964378a3d11c1 0x1fca53aca3d1db1) (w 0xb245114a77941a 0x28344e38a77120e 0x2ddc09382d88593 0xc945034a0d86ba))) (q (q (w 0x36d425782e894ef 0x1f4c53b8a53064a 0x12be4e386770592 0xba53bc4a919c5) (w 0xc9c5034a798cee 0x12bc53c885114ff 0x2142257c9c70592 0x271c0e74a79805e)) (q (w 0x19d453f88669517 0x2a3453f886e951b 0x2a4633a8988951b 0xdbc14888a113b5) (w 0x228453b88549143 0x6a42a3886f10d6 0x208435584f3151a 0x12bc4e382c9141a)))) (q (q (q (w 0x54020822c93b7 0x48408f81b110be 0x160409c8135000a 0x338c61580bf01b6) (w 0x246c41b888514ea 0x17a436e84dd0d9a 0x1ecc3478b190bee 0x1d9438e89d90e66)) (q (w 0x19d40fc875f0ec2 0xadc0c184f30692 0x22341a38a64802b 0x295436785e68dbb) (w 0x14090811f0362 0x2fc06d8ce1026a 0x1b741878ce30f2e 0x3d44bd859b194e))) (q (q (w 0x1c744918847056e 0x1c8c3b087330ebe 0x1ecc58c89370ec6 0x22341a38a190eca) (w 0x23822f3c18309e6 0x170c3178c2b0176 0x2c6449b84dd0bce 0xd1c50c87650f66)) (q (w 0x13cc15b8015111a 0x276474b40158306 0x3d1459c875f0c82 0x237205dc34906de) (w 0x208427980bb14ee 0x26244448651141a 0x12bc54589db002a 0x271c3558a0d1042))))) (q (q (q (q (w 0x5633b82c90002 0xb2626881831499 0x89c1d781c30849 0xffc69e872f0eba) (w 0x2442ca81fd10c6 0x19dc000887110aa 0x28e434744258552 0x2082257c5f9149e)) (q (w 0x53c0f58a0d1142 0x13cc23e85a7095e 0x10944da88208bcf 0x16f42568b73029e) (w 0x179c43584890122 0x215444e854710ba 0x19dc000887110de 0x418a2a3c86f20c6))) (q (q (w 0x21bc2a388510c2e 0x2bc4f5821a8a8f 0x3b7424d823f0116 0x3a5210dc6190cda) (w 0xfac217849f0342 0x13742e68b5f00ba 0x6861958d6280bb 0x8fe156847d1171)) (q (w 0x168470081f51312 0x168411f43eb839a 0x18cc470423f839a 0xed471e898901ae) (w 0x128c344442f9156 0x16b444a88f3062a 0x101421786431d12 0x10be4b286910816)))) (q (q (q (w 0x7f42188d0b12f5 0x131c1908833142e 0x22ac1da86b51c7a 0x39c49b84dd01ea) (w 0x1cbc09f449b92ca 0x24a209dc1fd0276 0x25ec09d89890642 0x22ac24d889d1092)) (q (w 0x28d209dc93709ba 0x170c156897b0bea 0x1a2441986b51c7a 0x4ec47083151a46) (w 0x22ac1da893709ba 0x1ad411f813b92ca 0x19dc0008e3d121e 0x10bc09d449b9156))) (q (q (w 0x10be33b8001121e 0x243c35a849b12f6 0x25a224dc6770002 0x8fc4c481f5187e) (w 0x12c217897b039a 0x126c4a489650276 0x19dc000890f062a 0xfaa217c0f51156)) (q (w 0x448789650642 0x4ec4bd88e10cee 0x22ac33b8001121e 0x212477b43eb885e) (w 0x7cc51285b303fa 0x2412217c58103fa 0x212224dc82b0d56 0x291c77b449f83fa)))))) (q (q (q (q (q (w 0x17360fe89790936 0x53c44283f71041 0x1afc231834906da 0xefe0c18de5077e) (w 0x192429d84c712b9 0xc1a1fbc4ff0d1e 0xc1e25985750b76 0x13cc00a8615029d)) (q (w 0xfdc44280d9060e 0x1d944ec87b31e82 0x219c0c183bf0ebe 0x3bdc24f84dd0b9a) (w 0x7cc217849b12ee 0x25e4110858103fa 0x21240488ef68443 0x7f411089070d5e))) (q (q (w 0x53a110c97b12f2 0x28945484015802a 0x7f42c082210b36 0x3ff4173422183e6) (w 0x60c4308814860f 0x2b0a1dfc0e7098e 0x76c0a743f78f7a 0x10be482848683b7)) (q (w 0x7cc24dc81b090d 0x88424fc1fd0b02 0x39c2638b6e8443 0xfb449a45cd8306) (w 0xb0a319c5a70bcf 0x19267b08559110e 0x7f40f98633130e 0x10ba319cf1d0b02)))) (q (q (q (w 0x7f42c086330d72 0x1604520442f83e6 0x10bc0e9800110e2 0x10be31982210c86) (w 0x2174328c41f0861 0x21ac2cd85a710ce 0x7f42c0821d114a 0x241a3dec633085e)) (q (w 0x74a40ac97d0002 0x294240dc98b0002 0x6a443848338002 0x166c40a8833110f) (w 0x88421787bd1036 0x107c49c442f8c66 0x420f88fc8f7b 0x169c40a88950f7a))) (q (q (w 0xbb410e86430b36 0x1ef60fe86330442 0x259a24dc49b1029 0x121c00083fd077e) (w 0x168449c8d6d0d6e 0x74c40d80010936 0x88c2c081f30f7a 0x10bc0fe86330442)) (q (w 0x7f419087968443 0x1c1a110c2210c66 0x8840fe858103e6 0x88424f8fa68443) (w 0x106c6f584148443 0x144c28b872a8447 0x163c310847d0906 0x270c5158695077f))))) (q (q (q (q (w 0x9fc32644158c42 0x13bc378427f8caa 0x14ec04e800b0896 0x40c09c81350a6e) (w 0x5dc38986e30f66 0x2761ad885c8017 0x21746448a430631 0x4d626084dd09b2)) (q (w 0x4438848920c5 0x35d442e442f8cee 0x179415b835b0897 0xd6c6f7885086b7) (w 0x264c0a785e502fa 0xd5434785f110ce 0x21421adc85909fe 0x21741e082b7134a))) (q (q (w 0x20044d787b30632 0x5f41aa835b1006 0x10bc435435b90b2 0x112a1adc85906b6) (w 0x1a3c2f2835b1cd2 0xf043af89d909fe 0x21641aa817d056e 0x130426e809c885f)) (q (w 0x5f41aa82b7085e 0xc6204ec4ff10b2 0xa4c1f7885d1cd2 0x1a3c4c985e5029e) (w 0x1d7c3b289d90f66 0x13fc0be83550782 0xac40ef814e8633 0x216404e88510632)))) (q (q (q (w 0x1aac1928d9a813b 0x77e33b800110e2 0x33fc30c821f0ae1 0x1a3c14d85e50cce) (w 0x26bc4ec87790782 0x1edc3d687af1386 0x87e2ca83ff0f56 0x19bc18cc60b029d)) (q (w 0x15aa217c29b0552 0x179433286190f8a 0x1d7c3b089d90d1e 0x14ec23a842f0782) (w 0x77c4288595043e 0x218c202881907fe 0x37042de84c110ba 0x27443586ab0912))) (q (q (w 0x19dc000887106aa 0x27642c84ff02fa 0x20efc67110d9 0x20ec0a7421f88a2) (w 0xb4e1698440885f 0x112e58087e91ab1 0x17942fc8cb70ac1 0xb36166814e8913)) (q (w 0x2faa159c2b3116d 0xab46aa449b8bea 0xb947a78282893f 0x145e26e85b68507) (w 0x85a305c48d19c5 0x91c3f28297037e 0x87c42c41bf945e 0x3cf438180c4848f))))))) (q (q (q (q (q (q (w 0x1d3c5e740c588c2 0x164c1c344618f96 0x18ce547814e870f 0x7f42c984610ad9) (w 0x19967e887e688c3 0x118622884611f55 0x19e2337c19107b1 0x70c63b46958b26)) (q (w 0xb5e1b2894d05ae 0x7f42c986650d29 0x1c044d146659f66 0x1a5657d85930e96) (w 0x53a371c31f12e1 0x288433c46f1963a 0x124c49b84c907fe 0x7f42c9867312f6))) (q (q (w 0x19c44c489650cca 0x28615c80a08927 0x121624286e90099 0x1a541b6831f07a5) (w 0x118433281a50536 0x124c156814f06c6 0x124c1e9c2b7121e 0x104c24246958ce2)) (q (w 0x28432786530892 0x19e44d189c30fae 0x118407a81fd0b26 0x141a209c3870cca) (w 0x194c207804d0dd2 0x270c39185710142 0x1a5420987e70fda 0x118407a81fd0b26)))) (q (q (q (w 0x1361c384930cca 0xe1c02683d30455 0x19c424981fd0b26 0xab415584ec809b) (w 0xbd4622886e8143 0x19c43f389bb03fa 0xf4e1ef856e870f 0xd8c634893b0f99)) (q (w 0x4bc234440f863e 0x44419c826f02ce 0xfc06285d90bae 0x8a40dc80a10556) (w 0x3bac5838751044e 0x2bec1c182ed15f2 0xf4c4dd82f501ba 0xd2c07a81fd1386))) (q (q (w 0x34c207814f1aa2 0x94026890f063e 0x1c842c986711376 0x1f9c3f887390e86) (w 0x947c740a1870e 0x8a2062c7e71376 0x21f4531803f1aa2 0xc7c06988811352)) (q (w 0xbd406e87f10e72 0x7f43f389c31376 0x1fc439c82d70b26 0x1f9c4dd8afb06da) (w 0x284062859303fa 0x1b8c4ae40a1870e 0x1d22062c4c50ce6 0xba406e803f0386))))) (q (q (q (q (w 0xc7c069895f062e 0x3140d281fd0b26 0x13344b240c58982 0x19c4097c6790223) (w 0x19c44378593034b 0x164c0508679018a 0x6e63388110818b 0x21bc2c980a10349)) (q (w 0xfdc2b041a58ce2 0x7ac06983ef1076 0x9be264896483d7 0x26d40a781eb101d) (w 0x3140d2890f1f4e 0x28433c86710982 0x188402640a18b26 0x69613a814e818b))) (q (q (w 0x53a13aca111315 0x2a245a142d79a52 0x260a18bc23106ca 0x8c4507880b1562) (w 0x13c45a6838512c2 0xce64b08677070a 0x55639281550a89 0x30405e879d133d)) (q (w 0xf940aa86cf023e 0x5dc6a9820103fe 0x130443583ff1a76 0x1a6c4bb89330b02) (w 0x2afc3428687167e 0xce471d85351292 0x247c41f83171112 0x258405a83b50462)))) (q (q (q (w 0x2f43ce84ba8673 0x9d205ec11f0182 0x47e25e853f0a1a 0x32742808f3b1315) (w 0x3f405f8841046a 0x1e744f486e51016 0x313c4a48177023e 0xe6c43584cb016a)) (q (w 0x2afc49988eb07fe 0x1b7a08fc9610462 0x1ad427f853f02ee 0xffc08f8e3d1c56) (w 0x132c05a83b511d6 0x25841188abf1266 0x222205ac39b10d6 0xce446e80b5062e))) (q (q (w 0x20841188680816b 0x99450a40b5816a 0x206c3e9886b0462 0x262405a890b0cee) (w 0x47e1b3875a816b 0x8c605a803b130d 0x2cba11ac2990af5 0x34840a7426586b2)) (q (w 0x1e2445882f684eb 0xd6405842999d9a 0xbde1c98e8d156e 0xd940da901916c1) (w 0xc5e1b1814e836b 0x53a19cc369029d 0x7640a741e983d2 0xd761ae814e83b3)))))) (q (q (q (q (q (w 0x53a1b1c60d029d 0x98c1b543678c0a 0xdae307814e86d3 0x97212fc26304bd) (w 0x98c03c425d84c6 0x1ee131807a80f3 0x53a0f8c26303e1 0x181c0a742c7858e)) (q (w 0xe1e13186128707 0x1f2129c253029d 0x29ec0a7407d84c6 0xf965bb814e8727) (w 0x32421fbc2631735 0x29bc0a7440f84c6 0x11865b9814e8827 0x53a160c2c1029d))) (q (q (w 0x35f40a741cf839e 0x1216585814e88d3 0x53a249c783029d 0x28dc0a744c59e02) (w 0x15ee596814e8a0f 0x53a302cf3f029d 0x407c0a7460793ca 0x183e131905e8c1b)) (q (w 0x53a309cf79029d 0x68c0a7424f849e 0x1996514814e8347 0x53a340c7a9029d) (w 0x1c640a74695955e 0xa4e149814e8d37 0x53a32fc2630cbd 0x24c40a746df91b6)))) (q (q (q (w 0x1c0e5ff814e8dd3 0x53a25ac4b5029d 0x49c0a747079106 0xa86150814e824f) (w 0x53a38cc8d7029d 0x9dc0a747219bfe 0x7b60f6814e84ef 0x53a08bc117029d)) (q (w 0x1d40a747259536 0x9e613c814e80eb 0x53a395cca1029d 0x98c43a419f833e) (w 0xbbe13182ee8e93 0x53a0afc26302bd 0x7ac0a74263938e 0x47e08f814e83d7))) (q (q (w 0x1314259845305d5 0x136419c850501b2 0x1d6e0ec8452829f 0x18cc3c1c6751029) (w 0x12cc3ad82e90cfa 0x19f626c86b50cee 0x1e0a3c4c3491cbd 0xb6425581d90de2)) (q (w 0x1e0a3d4c6b50cee 0x140c2538441085e 0x1ad433b87a90cfa 0x1ea61318ce28cfb) (w 0x1eb635a867d121d 0x1eb4000867d1321 0x49c002467d8cee 0x1ef641087ad8e32))))) (q (q (q (q (w 0x7f447e8d3b1205 0xc8438247c5962e 0x19dc33e84d90f06 0x1c16190890f0642) (w 0x2c5c3f2c9d51029 0x433e84d90642 0x259a3f4c6770e0a 0x22b449c88e31c02)) (q (w 0x206633b800110e2 0x1fa440c86110fc9 0xc84382800109b2 0x19dc1878325064e) (w 0x19f633e89490cfa 0xb02382c0e717e1 0x16cc1908317033e 0x16cc4a4419f8cfa))) (q (q (w 0x286c48147e58cfa 0x19d44838b1711fa 0x294426c867d0b66 0xc3c4658325112e) (w 0x123f4c19f0fca 0x1a54175881983d2 0x13643088f148d2b 0x67c3f4890e9067)) (q (w 0x13643088f028fd3 0x110241dc67d0b66 0x1f2c2b68619059a 0x7f424c81c7022e) (w 0x245c46a892b12ba 0x16dc34983ab10c6 0xd5414641178b02 0x227c46a888112c2)))) (q (q (q (w 0x45c55685cf06da 0xc941878677049e 0x1a0c0a787e5064e 0x1fa433e85b309b2) (w 0xa4446a41179076 0x292458b843b113e 0x20ec08b88211e06 0x1f941938325061e)) (q (w 0x1fa433e85b309b2 0x219c239885c822f 0x71e43585bd1b82 0xad415185d909d9) (w 0x93e08e8f331fca 0x3804414887d125e 0x22241278976851b 0x1a441468aad107e))) (q (q (w 0x292458b843a849f 0xcd419b81c7049e 0x1d1c3a587530e02 0x1a0c1b78291004a) (w 0x71e1a4867714f2 0x71c3418edb11b9 0xc9426c814f022e 0xc9c187867d0b66)) (q (w 0x1e12127c7e90fca 0x2dbc6518d150902 0x224c26589b31b12 0x19d446c8b17119e) (w 0x1d8438787330ef2 0x5d412782b708c6 0x71c42a8877119a 0x1a0c2c0814f061e)))))))) (q (q (q (q (q (q (q (w 0xc9c53c85b309b2 0x19dc33e87e5064a 0x93e3f48349022e 0x1d744dd8b4d20c5) (w 0x5d45c1428d9c1a 0x12c26580e7169a 0xa34499886b1112 0x26ac3088ed306de)) (q (w 0xc3c1a4824f1092 0x29e42d9814f09b2 0x1f9419283270fd2 0x45e08b86770cfa) (w 0x93e13182d907c9 0x372433a80e710cd 0x40cc552872f1376 0x45e08b87bc8547))) (q (q (w 0xb364b28e01126d 0xedc15b89891b82 0xdbc01289bb0eba 0x11ce4a089888757) (w 0x20841a383ab1356 0xc9453c84d90f5a 0x5d418788e10cee 0x21bc33e814f111a)) (q (w 0x1fa43f28327022e 0x53e2d98832822f 0x53c33a87c5120d 0x294448788cb112e) (w 0x13644a48325061e 0x5d400c414f8b66 0x207446a88cd119e 0x10ec15b829110aa)))) (q (q (q (w 0x29e426c8a49162e 0x3b4a00cc6770b66 0xc3c00c8f03038e 0xd74410814f09b2) (w 0x67c08b83430672 0x16cc4a4832509ca 0x5d41d540198cfa 0xc3c00c88e110de)) (q (w 0xd74410814f14f2 0x13940cf81170686 0x19f42d98949064a 0x292444440198cee) (w 0x22340e382911e06 0xc3c26c801910ee 0xd74410814f14f2 0x13940cf81170672))) (q (q (w 0x19f42d98949064a 0xce443f40198cee 0xdbc1468f02838f 0x132c5c243ab9da6) (w 0x5d40258f0301ce 0xdbc1d5886b1266 0x11cc43743ab9da6 0x18440e383ab11c2)) (q (w 0x29e400c88491356 0x13641878325029e 0xd7441084e51292 0x16cc0cf81170686) (w 0x259200cc6770cfa 0x45e437818303c2 0xba20a7c01911c2 0x67e069832718c2))))) (q (q (q (q (w 0xd743d6414f829e 0x942239c8210757 0x262434b893707fa 0x5447488490122) (w 0xbc00c818309e6 0x19dc0cf886f0fa6 0x53c1a3888d098a 0x13741f844ed88e6)) (q (w 0x1c4c080804b126e 0x131c0738b4d0e9a 0x36426284ed12ca 0x22341b78183005e) (w 0x53c1a388e110de 0x19dc00c819f08e6 0x1416c8e42829f 0x71a276c4dd033f))) (q (q (w 0x7a43fa82eb0b5a 0x1f4c00282d9080a 0x173e27681c78cee 0x20ac428828d10d5) (w 0xce4309836f0af6 0xd24427885510c6 0xba40f4879e8af7 0x15ec3e783270672)) (q (w 0x173c1278821029e 0x39b20f4c4ed080a 0x7a62e781e901a6 0x49a127c34903c1) (w 0x93c440412786ba 0x213c0c181271042 0x764262887714fe 0x49e00c814f03d2)))) (q (q (q (w 0x13fc1aa80bb1479 0x16b40d182c283d3 0x7a476943498072 0xd248318677005e) (w 0x640ec8a7f03d3 0x7a21a4c127029e 0x53c00c81271032 0x206453f41278692)) (q (w 0x25da093c349024e 0x11ca0f4c92f0592 0x19d40f44127824e 0x24442484f306aa) (w 0x19dc4f18547005e 0x53c00c8127002a 0x222426281c683d3 0x278c2a380911092))) (q (q (w 0x7a400c8127002a 0x53e33a814e838f 0x94422083fd0d2d 0x221449784c50a12) (w 0x13cc0f481c7029e 0xbc0c1891d1092 0x5433b89e30a8e 0x1842017c019024e)) (q (w 0xbc65b8039095a 0xbe00c8127002a 0x338c06d896b0009 0xbc131830f14fe) (w 0x299451e8ed2805f 0x49c148886a824f 0x1b7441088791da6 0x52442741279042)))))) (q (q (q (q (q (w 0xb34437414990fa 0x9476c414f91c2 0x3b4a0e3c75d1376 0x71c0a48a651e8a) (w 0x32dc19f41c794f2 0x19dc0e3882083d3 0x1a1c1b78134838f 0x21bc42788551042)) (q (w 0x1f444ee8231039e 0x40243e982d7064a 0x53a09ac67713c6 0x19dc0e38a7910f2) (w 0x349c23382e8838f 0xc3c52d8c3d094a 0x36434a41cf93c6 0x233a166c33904a3))) (q (q (w 0x2ec04e843b0592 0x71c27f8cb70c0e 0x640a7814910f2 0x19dc53c8821076a) (w 0x35b458b8126838f 0x29e416681c709ba 0x278c09a83ab039e 0x4d633b802f0032)) (q (w 0x285c0938431038d 0x4d4355802f0032 0x49e1d5867714f2 0x6427f86752079) (w 0x2c2f4868e838f 0x40f43af876513b2 0x6433a81f91236 0x1aac0e38c5f2066)))) (q (q (q (w 0x345431187848017 0x1c3c70f80fd1816 0x7e43ae87611386 0x248c4c488ab12ca) (w 0x2c0c1888d12f6 0x2e63286ab0032 0x2c437835b109d 0x7cc1d588210032)) (q (w 0x12940d884b5017e 0x98c6718c3d05b2 0xbc09a8127061e 0x131c782400b876a) (w 0x338c25a800b14a6 0x2e093801904c6 0x21bc427809d14a5 0xed400587d3005f))) (q (q (w 0x2e00c8677059a 0x138453f875b0965 0x4d400a800b01a6 0x93c471400b8032) (w 0x98c4b388211852 0x21c44c880750756 0x2c33b80010f9e 0x25f465b80ba802b)) (q (w 0x406a88ad0cea 0x1d600c84ff0cee 0x1d447182d90f51 0xd744108339111e) (w 0x19dc0008991002a 0x227449c40758016 0x181c40d85290592 0x1d40ec867512fa))))) (q (q (q (q (w 0x223c27f89c910e2 0x264400a83430672 0x400580d5115a 0x2e00c8677076a) (w 0x1ebc24487791755 0x2c642d38e6308fa 0x227447e84d10096 0x74c528852902ee)) (q (w 0xc5c798401589fe 0x74c321801480eb 0x205200ac6770f06 0xc946ce8abf14b2) (w 0x19dc3c48015112e 0x190c2948a5110f6 0x131403a890f03a6 0x24fa00ac00b0032))) (q (q (w 0x208448882d919c6 0x54005801914a2 0x353200ac0751042 0x2760bb83cb1a06) (w 0x243c46584ff1206 0x21ec05f891114a2 0x27e41f280751852 0x2c00c801506ba)) (q (w 0x2ee66f8820802b 0x3ac200ac2630029 0xd3c700864b03ea 0x1e9c3bd879b0f6a) (w 0x9e44108c611cda 0x1c0c2bb84130efa 0x1abc160827300ea 0x5400c83210e4a)))) (q (q (q (w 0x137406c80db0f9e 0x49e6818e0a80eb 0x3c940bb88af112e 0x29ac43d88fd08fa) (w 0x1d40e98a51121e 0x2c00c84c109ba 0x1d606c80db017e 0x3c52093c1271631)) (q (w 0x243c0c58135896a 0x5400580751b52 0x4d448740158d2a 0x2c00a831705c2) (w 0x243c45e8f1480eb 0x5418b800b00ea 0x2bec3238cc8826b 0xc9444b804b1346))) (q (q (w 0x338c2c688cb05d2 0x32dc32089bb1386 0x241c2f287ab0f6e 0x13443258e631632) (w 0x13fc03a813511fa 0x74c528887b02ee 0xd0c18b8339121e 0x2e00c800b002a)) (q (w 0x5633b80011391 0x3af200cce0112b9 0x94c2f140758b82 0x71e11888a6826b) (w 0xc5454f810f0cc5 0x73e0a48872821f 0x1aac6c0832d0cdd 0x9e635589f084e7))))))) (q (q (w 0x219a160c01911b1 0x43a00cc8d90032 0x295c49782c10d56 0x9e4451832103ea) (w 0x336a13ccd7f10ce 0x19d40a742c18cb6 0x36ec205810f1df6 0x9e4355832103ea)) (w 0x22d2166cd7f129e 0x1aac4a442d78d56 0x16bc2d70642 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8523808833),(1,77380144655277889911455904),(2,1327236),(3,77682671442750254937022566),(5,2039852),(7,10920940892388331929605),(9,9150616453602135777341),(10,139654688088129),(12,68915487017480468155670569),(13,126033025614159698469126149),(17,17114259613),(18,11437445232199628939305),(19,869295344739098744),(20,115465402853035462873514015),(22,846776789799190556),(23,9187343325607920148504),(24,212945636025510547506212257796),(25,196819561537543),(27,4828252907569507753503134519829415295063326724),(28,1121522214451314790),(29,16107118704),(30,11678236816),(38,544996034964021289),(39,65288783381669163501232261),(40,58337459959424590292328581),(44,136347495350312),(45,7969822202239789465736),(46,41377089644822127687098511595354136673),(47,70126147119322284827148440),(48,900803498022609028),(49,900812294115631236),(50,900812294652502148),(51,900812294652559497),(56,1053963821054165046),(58,1085496718181867684),(59,1153058409173942374),(60,918813498284212269),(61,918820095555379245),(62,918820095353978925),(63,21104030014091577094719889767741464582),(64,8449478081654409207910),(65,111225344837137533896089645),(66,1823983139865886726),(67,106115691405456),(70,106114751733918),(71,9150666052577034305639),(72,1153061709051469926),(74,314470925933212748697324224541),(75,1121517266648899732),(76,8892199942722308997216),(78,314466089824204997550519033876),(79,871594416043372474616028250129),(80,544992183720534057),(81,4103490942106170416676956208165329253154619398),(82,1062181872851422762905601449992),(88,77378373754336014710923415),(89,9445732885817342435424),(90,136905305170032),(91,72844274606351017906864224),(93,6862760805904782123033),(94,217903743633613445208744312851),(98,4686017992406457573417),(99,19948530528350729278636036),(101,62870636657588969543925896),(104,120959769190533),(106,17047036030),(107,1121528813735911607),(111,1396146123604959251),(113,34437702885169290065440990462999171318568821260294),(118,10256777044239291965458),(120,10604445847),(121,12215107735),(127,9150666054228248027304),(130,69827041959960),(132,7121285486199331594393),(133,109961968525449),(134,132506789388390),(135,77380661416342670372429976),(136,68177841823769),(139,45943756374771090617491511),(140,129757741654118),(143,7121298989300357210156),(147,279803768724151291762180300820),(151,1693421637733253145),(152,693274532771876569179268227080),(153,100616656683160),(154,1071986469458173996),(157,616552476433593816851081961497),(158,10604470301),(159,10920981453922304860198),(162,58035265456556974279745576),(163,15302393920),(164,60453006298219400678154268),(165,12986944727638819987479),(166,106389051190802268360794143),(167,7379517368187208130601),(168,10330573032681254363144),(169,277327586008310771481005129734),(170,4415679593490701402746927489742404079704997894),(171,9445602264933595570345),(172,95668317380752),(173,100616589533337),(174,5192893615759578259755803716927584),(175,70729171052466017311842349),(176,1116961435118215229),(177,14966546529),(180,1396151622303997974),(181,77380440014874240707928167),(182,136355548995696),(188,136350314700920),(189,125905155670140),(194,14462684238689358585862),(195,8560181062994285076582),(196,34155991790787105546231855),(197,105564190449728),(199,88521357631584),(200,106114550341785),(201,257522055946651336867326459912),(202,89464975092333711976595481),(205,88521223381088),(207,120960776216738),(208,1153058407294967977),(209,1058473471150161964),(210,6936768498718703976492),(211,106113677795424),(212,16711983257),(213,5940563246247708852321),(214,7084274890716363227233),(215,60453375102475045199159360),(217,13208337187766832242723),(218,8855468585810474016880),(220,8120901657),(222,66498889928031742979252372),(223,633902376035026179873637072999),(227,16107044904),(228,257522661737771761182796259363),(231,60453006352264798518698012),(232,247607956756579826726766428164),(233,136902083477568),(236,11074297900),(237,125905155678252),(239,136349643415576),(240,26296534923596183718068249),(244,129758077427756),(245,1031443075413778476),(246,129757741097004),(248,8412471993069535789101),(250,1121528811319918694),(252,96718234970215894344867865),(257,10847144907794861588519),(258,14094726672420107149359),(260,92919941062758),(261,12819243169),(262,828762948092756070),(263,9445732885816805687392),(264,100616522457190),(265,100617059360870),(266,819750800968704162),(267,783718705347706983),(268,819750800968704103),(269,348489191426428266857371625505766454911073),(271,83571407069208),(272,57728051781671),(273,6653432566578965880628686281580614),(279,864747758203494464),(280,16107511920),(281,12282306708),(282,1080995317913477223),(284,154489504727128),(285,1116958684795838489),(286,574464631308560197744541761668),(287,34155881083305462564462617),(291,105563317854232),(293,2292174757820739162940200003551238),(295,37782141889192402234900505),(296,12617752620),(297,129204093214764),(298,89070710726780),(300,584378729834503880285938278503),(301,58032239699579345414987801),(302,1053937981793255469),(303,1053944579064422445),(304,128655344099495),(305,1351724),(306,125907034923177),(310,49851485795126144171606686325478227984),(311,68177841823817),(313,77078208564454943064719513),(314,102816686612524),(315,71333670860272776332451884),(316,9408961006405540126820),(319,13577312604388730732591),(321,75262569075545328942514279),(323,1441212908016468015),(325,106115691372688),(326,37886081115649022617438360089280307241),(327,100067035119783),(328,37783101291024319775170601),(329,9187541524126652244012),(332,28319716500493599397737310009564868852963006889988),(334,49183545469678380495379195807093956631),(336,132506520461356),(337,326708958325216570925142512458013490880548),(338,9445818439364976763040),(339,11806425149669825175584),(343,140754199961696),(345,111225344855152481691607057),(349,11806425167262682415121),(350,11806208965891655467037),(351,869295343665283174),(352,77078208564480232033550513),(353,15705350341),(355,106114751733804),(356,279803768724151304958199013401),(357,1384613),(358,1148554810351951945),(361,132506856521957),(363,1148554810352320705),(364,1327253),(366,16711745608),(375,77380661150601154896633901),(376,572023679639806007),(377,1396176911742722095),(379,1153027620029792439),(382,633883637795502617564223422616),(386,6789226070776595603479),(387,9150431838455825629212),(395,12953559084),(396,132507057823788),(397,9445854480804029661238),(404,7969862727489610219665),(407,84628054391807927929430024),(409,2292179711394543252270929460699161),(412,12684861484),(430,12685107244),(432,3247018808627530489881),(433,132507057627180),(435,132507057872940),(436,864795044787486765),(437,130307497500716),(441,11806353092076122890271),(442,1116958681976741911),(449,130307900350508),(451,1080994218401955885),(452,11843372707403534802973),(457,869287647956238380),(458,12349415572),(459,1144051209113960601),(461,106115154387097),(462,15369470100),(466,842273747377504358),(469,1531948),(471,11806353092075317469213),(473,900812292034994279),(479,7261417109033231368656794784440326),(485,106390158035981836828803097),(489,1612345848116043814),(499,1459208065542299652),(500,1459221259950268420),(501,616563054534515444858038362137),(502,15369576550),(504,990910678767517844),(505,58492846981491014088465040423315046416),(507,131403116462125),(509,13208377722364784074822),(512,179226167279687),(513,179227241021511),(514,1638599),(515,38387564223371075929030704),(516,869299193969369241),(518,871613154393567495822410063941),(519,864753254150807593),(520,97020466443138347389263913),(521,125907034898476),(522,1022576860013924956294701457414),(523,65289410742128094764662880),(527,125907571892326),(528,130307496837232),(530,2854834346696159651098772053625382922359218200),(531,8560262142083443753063),(534,1144045712696524903),(535,129207985799212),(536,9187509983536232071320),(537,14093884491596093464663),(538,36574175336290705454956569),(539,869299743725199456),(540,10920981438528873611281),(541,72542928694254735662645351),(543,12953551001),(544,1917132),(547,101165338427432),(549,36574175502952481117708329),(550,7221280614359363798183568682098724),(551,128452353245149422426816524),(552,10201538584),(553,13221798050),(555,1044961022464073892),(556,140203907735654),(560,1085495068914647084),(561,96718677764131256136867865),(562,7646924037823330336249051181424648),(563,783718705347731559),(564,106115154346028),(565,163424709612943488351884935172),(566,408551647433832443026168086536),(567,51508923621792879963710693824400588804),(568,13208377720163478659113),(573,130857454583910),(578,125907840032812),(579,127556637737062),(580,1031432075196899437),(581,114912724066400),(582,1876133),(583,125907571646566),(584,38387453524891685003911241),(585,855787295844098092),(586,381130873798179934303072853734262124519444),(587,77380144857964063338397841),(588,132505178087520),(589,111225344837136434384445481),(590,1080978822957408400),(591,111225344864159682825396265),(592,1080956273908129837),(599,309519165813086324480763338793),(602,125905088454700),(603,633902378027522247161166372936),(619,14564270176),(620,16711884896),(621,14563876960),(625,136903761928288),(626,140754199715936),(628,74961518284327128849875041),(630,136903963254946),(632,8855306416086881648664),(640,106115624263846),(641,14832738400),(642,14832345184),(643,15906676780),(645,121509726355553),(648,1720444883154198590),(651,75264487757630118777127015),(652,37479098764039252594655257),(653,4686017978110054752281),(654,136904567087273),(655,465527215438967893095715708206660276731929),(656,13208413748961638686758),(657,140202699120736),(658,14966571105),(659,17047478430),(660,1157564758318645345),(666,1153058409174016169),(670,141302211256416),(671,103367843486943064869093398),(672,141302076940384),(673,15571132633),(674,1783450743219552262),(676,9445732885817342558304),(677,1157561459783762017),(678,14020088508100255383581),(679,9445723876418527690848),(686,3911160153072286081028),(690,163424709428498565612926271492),(691,132506520420454),(692,103366442426517),(697,131407277252710),(698,130857454321766),(700,130855172620390),(702,9187550514281664790630),(703,132506789159014),(706,102258943959085),(718,860290345446899832),(725,128108474212454),(726,136904835899494),(727,136904835670118),(728,128108473950310),(729,141304358969440),(730,1751925545827958790),(731,8855486619451510816871),(732,132507192090726),(733,140203773485158),(740,136904567365734),(742,240186664156287367314655092744),(744,140203772993638),(745,132507191599206),(749,15495773987504701005869),(752,1396220893684228121),(755,1117018609723162696),(761,11806488226453558517792),(765,118781131232248614313541677),(769,578498801301793609075912408209317337104388),(770,125906631950380),(773,136904567087252),(774,136350515789868),(775,792332404196324117983283879961),(776,1153058409174204518),(778,37783101264017565820493849),(779,140754200338601),(783,153826074712310752356334116195437035700228),(789,13503521126143666995246),(790,855785096552423587),(791,125907571605606),(793,127558718095404),(794,900812292571865191),(796,77078208510414495778406502),(797,1148547663123529830),(798,1071984266945257574),(799,1144046262788374702),(800,1121526064956604518),(804,74962293191711555608051814),(805,309519165702428374188352053273),(808,9187509983534218674278),(811,14020088508101261893661),(812,1765436344710070278),(815,1080994218402095149),(816,124828380101279584583606342),(818,103366375317548),(820,14020088508101597700156),(821,633885753526385422555801624713),(829,99135754568056224639819793),(831,4649119985813453864985),(832,74960485212608109005144108),(837,9445854472559773687904),(838,1153058409174204585),(842,12617678892),(844,11585127268431583174698),(845,1058437182904361004),(854,141304358510688),(856,141304358903904),(858,141303955857504),(859,141303956250720),(861,141303418986592),(862,1157564758855909473),(863,96718677692073662367473689),(865,89464311009554755215458329),(866,1153058406153789536),(867,14351864145614343290884),(868,27404360062709431466254141568975897514718521327620),(869,14499438098204019703812),(870,136904567234724),(871,14647012050793696116740),(872,16711491737),(873,262472306053458114634186244126),(874,1805968741356404742),(875,403600492662010000414735384580),(876,869295895366516764),(877,1841997538375368710),(879,132506519912492),(880,13614134011299658858521),(881,15369511065),(882,3547417),(883,99139296414992465398530115),(884,842266049990410284),(885,11806488200064876650521),(886,3219725),(887,1211510086036922372),(888,125907236061228),(889,89464311009550906924777497),(890,1837526928123854914),(891,1878052727834763290),(892,84628054292737532824330245),(893,15237506060223909421101),(894,262470491963644309505084358662),(895,3481929),(896,3481959),(897,103366442377260),(898,314463369556517323107945578504),(899,1153027620230996012),(900,3252503),(903,3449113),(905,3514649),(906,84628386370159656615223316),(907,1860054819986137113),(908,12550447148),(909,3350811),(910,3416349),(911,767542773920603397479995670532),(912,74960116187644746662051884),(913,3481969),(915,3514697),(916,3514711),(917,102815679807532),(918,1328587180855132166),(921,3449129),(922,36574175336292354722398233),(924,3547433),(925,3186987),(926,125907571646627),(927,132506990715081),(928,3416365),(929,3547437),(930,227052842434582),(932,70730609975083652824743981),(935,3547447),(936,3383611),(937,3416379),(938,3547451),(940,3350847),(947,15200513451097743081492),(948,3252551),(950,3252549),(952,732891939128577146498091982856),(956,3449161),(957,109962035494984),(958,92369849450536),(960,299615645498785259635716915229),(961,1144039662563598456),(962,215421515808933400127878594564),(963,11806208975238712369193),(965,12282265753),(966,125906363555973),(968,136901815623828),(969,3383639),(971,136902688047206),(973,125355198283876),(975,89070911914012),(976,103366442385541),(977,140754199969881),(978,12617851028),(985,3514721),(988,3416421),(989,3449189),(992,106389641527147773028442129),(995,1693419985244069913),(998,10872717436),(999,16711647385),(1001,1148510821765619737),(1006,812122821726079750340384202820),(1007,8892362069009554022536),(1013,109961364316249),(1017,12885729344),(1018,8560181062994285052006),(1020,37782916796574630708518941),(1021,15827770334388765138966),(1022,1031434278112927846),(1026,1153058409173778534),(1027,10921224683490514378760),(1031,109959485268057),(1034,1144039662563557476),(1035,12215083159),(1039,106389051208817216625778705),(1040,1523770),(1042,279807698139019522913857773604),(1043,38388006967746290587639849),(1046,11806208973589176516653),(1048,1121522215793655910),(1050,12953395353),(1052,11342651540),(1054,14610114065644726198278),(1056,106115154346132),(1058,163421989087109479419942584324),(1060,140754200109158),(1062,1085497267937640550),(1065,855785096552456341),(1067,9445881516147971907686),(1071,262470491963644302907209203716),(1072,15237406969484752117785),(1074,100616656683156),(1076,3300651863962746514136990435403236947538280452),(1087,15302098972),(1091,1144051209918726168),(1096,180759195041038193900940091401),(1097,7379517376978602893321),(1098,628948804444712778873999523942),(1101,2150158270166174178968100162125830),(1111,106390084249003342497554457),(1113,106115489931412),(1114,1153061708312879201),(1115,111225344855152481691631633),(1117,812122821726034709945124069384),(1118,136904567234708),(1119,77380144848955215286116521),(1120,1116976276981882953),(1121,57430765657768960929833112),(1122,111225344855152483302219793),(1123,33249297426088779860983830),(1124,108203546837467420802080809),(1128,277330608654923735874344075280),(1129,136900540309606),(1140,128657692524572),(1142,100616656552069),(1143,12618144960201368461385),(1144,106390084249003342296588320),(1145,76775645027645354099114086),(1146,846777896022515845),(1148,9482743452705223475296),(1151,9187509983534218674279),(1152,1117023015084687404),(1154,140754200092774),(1156,12986944727089064575008),(1162,756693258285949060),(1164,136905372475545),(1166,140754199847014),(1171,11806208965891655442457),(1172,9187564034978299257016),(1174,14456693229382109350876470473903882244),(1182,1080989266169634919),(1185,32039854976034099578814468),(1186,9187509982984530083992),(1187,94019519832167),(1188,140754199969888),(1189,299615645461932303884944121881),(1192,89464975272481545563455496),(1193,140754200043616),(1194,12618117938603402911817),(1195,1085496718383685801),(1196,1153058406757900384),(1197,1384601),(1205,828762947690102886),(1206,1148550411500191846),(1207,309519166034501309207941873734),(1209,136902151168096),(1210,1860056468783751209),(1215,1117002665797935145),(1216,76775644883490027472691228),(1217,136902151176288),(1218,4464575984432985718806),(1225,14020088508101597437981),(1226,83571004678233),(1227,106389051204313617468227613),(1228,106389641527145573267013661),(1229,106114550341728),(1230,13208377720715449131055),(1231,12618009843414642122777),(1232,130857454600294),(1233,13208364209916567019561),(1235,105561170247744),(1238,130848729391143),(1239,3547457),(1240,11806208975237772714009),(1241,255037713387343281610289389593),(1242,3800322045599231090729),(1243,36574175403855696391274537),(1244,1153058409979240617),(1245,3383607),(1246,2150123604822501389363800002658310),(1247,16711491732),(1248,4685981958111746596937),(1249,3383655),(1250,972878135094853780),(1253,130855306838118),(1254,1153058408301666406),(1255,72844901930778955745706080),(1256,140754199969945),(1257,140754199961753),(1258,17046683749),(1259,11806353092076257017881),(1260,3416445),(1262,140754200436905),(1263,1116998823077412904),(1264,129661094579312764018679833),(1265,17181909145),(1267,93699130181673592589459481),(1268,3449175),(1270,106390084249006641569333277),(1271,1153058407294222432),(1273,77380440019362448849567784),(1274,136352864641096),(1275,2292152473993263901433432765628438),(1276,12550701213),(1277,1085496718383431782),(1278,1067482319873949798),(1279,10330793722806957973526),(1280,10330901836139807842326),(1281,136902150922336),(1282,1153058409979617376),(1283,12349374617),(1284,131957435752551),(1285,1080995318114664551),(1287,3449143),(1289,819723306264944699),(1290,136904768422041),(1291,1630311),(1292,96718234826097956214775833),(1294,89464680084042320296747013),(1295,99136972084698533870510148),(1297,129757741818020),(1299,3449209),(1301,3383679),(1302,1031445275443667077),(1304,38387564232380474274332752),(1305,38387564223370525569056809),(1306,314470926117851349313292787760),(1309,129757741351061),(1311,89464679944441726964629529),(1312,16712007833),(1314,1062975417483559014),(1315,136902687793254),(1316,1153058409979617496),(1317,176475777458198),(1319,111225787599528249327460393),(1320,136902083084312),(1322,500914421643819640010762882085025894088710),(1325,140754200232119),(1326,4685968426419526008880),(1327,101715094208552),(1328,101715093749800),(1331,120960776175769),(1332,16644571200),(1334,129757943210185),(1336,127558718398628),(1337,125907571646628),(1340,9408596165900206874664),(1342,136350314561656),(1343,16711450777),(1344,36574175403855696391118880),(1345,1121522214787023001),(1346,136904768561305),(1347,102258675392541),(1348,103366442426531),(1356,136904768561336),(1360,36573843362462369485029408),(1362,89464680079549716725309476),(1364,136904768299161),(1366,1148554810352140489),(1369,103366643630143),(1372,136902688121001),(1375,136902688047273),(1377,1031445275444060308),(1384,111225861386506744800010320),(1385,106390158108042179981795401),(1388,111225344855152483302383633),(1390,1085496718383685828),(1391,209460656390166),(1393,93695551441260201340379161),(1397,127558718136453),(1399,10469974044),(1401,106115422781593),(1402,1121528813735911608),(1403,31133566390147654909009961),(1404,20805238791),(1405,1396172513494884393),(1406,1693419987324706841),(1407,15237474524030059487254),(1408,1693419986854944809),(1409,36573843362444225194147860),(1410,12483518615),(1411,1396148323769245737),(1412,89464347790447414392070149),(1414,855785096552456355),(1418,84628054328766330044620820),(1419,1153058409174204617),(1421,2109588490735310581555671108599816),(1423,1414224295399751739),(1429,125907840041101),(1432,257511175429753319072771342344),(1434,299612925157436709689146867741),(1438,12617973913),(1440,140754200043673),(1442,299615645498825792032363225113),(1443,299615645498785259636723654688),(1446,1396163717401862169),(1452,111229587628810733640753197),(1457,299612924825291730821159657504),(1458,17046683769),(1463,217897094172621145327458762760),(1464,136901949841558),(1469,869298093518258324),(1472,1337626270846468134),(1476,1143983580557942809),(1477,12138380987250208456726),(1482,84628054391824420939399176),(1483,12618009845614873600070),(1487,111225344855152483302449200),(1488,1080989263283986477),(1489,12953510045),(1491,96718234970215894344900633),(1494,1540314091997560919),(1497,170434436194342),(1498,10872856700),(1506,465527381592430225288310881750785798045702),(1507,13208440776058034790470),(1511,1396163716931960857),(1514,136902151209108),(1518,17281749012667219031494766579553607688),(1531,99136086609449551411879961),(1532,1121524408642224200),(1537,2695465),(1538,742796666782169733297973993489),(1540,89464679944432381115793433),(1542,2150175607069896720337866078683142),(1544,13208337187766832390185),(1545,2292179711696442697310855957446664),(1546,3763460089245669244944),(1551,38387564200831634429665328),(1555,136902083813440),(1557,136904768684215),(1558,12349243453),(1566,101167352037528),(1567,101167351922727),(1573,74961850415803443956621432),(1575,1153058409375342775),(1576,693303852728149318016837033992),(1577,45943867127314020116799512),(1578,1720444884228038750),(1579,1116958685198360647),(1580,1157562001888378944),(1582,1396184058366976025),(1583,125355600879656),(1584,11073978412),(1587,14093884491596093202491),(1593,11806208974139200757801),(1594,11806208974139200626713),(1598,11007066173),(1600,1261056276323049479),(1602,11806488200064876781609),(1606,84628054292737532555853841),(1607,106115490046116),(1610,103369946803080334313971775),(1612,15705145468),(1615,132506722279588),(1617,10920940892388331905032),(1619,89464348029139843910148101),(1621,89464347821974261319671843),(1622,540417582215828345356596821566431277760518),(1623,1860035030454681622),(1624,84628054328761381772492817),(1627,15369281580),(1631,11806208974137992618001),(1633,1720444884026351671),(1641,111225344823623436009480237),(1642,4685981958108927680553),(1643,9187343342102675169341),(1645,1148554809747972280),(1646,4685909891718998056985),(1648,703177749821822150881258446868),(1649,136901479923860),(1650,900808995915759644),(1653,3247018808627060588566),(1656,11806479192865823367209),(1658,106115221397652),(1660,6004209792437798451035541013176328),(1668,14056927951404959334448),(1671,36573474423075646063558681),(1672,1058448727910678691),(1674,84628054184646193965113349),(1675,2941239),(1677,140754200232129),(1678,26598397344520481106198536),(1681,1153058408301600951),(1685,3023169),(1688,309519165813032273039031902240),(1690,2048741269480400219812491260272662),(1691,299612925157369155694736310301),(1693,3800421132487614578713),(1694,1860043827621445670),(1695,31133086873886977576738838),(1704,12349243429),(1705,31435650307131915578294289),(1707,127558718398627),(1709,140754200109225),(1717,129757943210201),(1720,36574175403855696256901152),(1722,136905037226185),(1724,12617678885),(1725,11806479192865823391789),(1727,140204444229785),(1732,812122821726039217393512292360),(1734,16711753897),(1735,106390084249006641569308697),(1736,111225861386506744732852297),(1737,574464631308560197744541761685),(1739,12617996333166656479257),(1740,15369576617),(1741,1153058409979617464),(1743,1153058409173934249),(1746,272378244514546306219145355289),(1747,29319919527920164951162950),(1748,140204444418241),(1749,11806353092076122742801),(1753,7969862735736215904406),(1754,1121522215793655977),(1757,140204444623017),(1760,140204444623049),(1765,38386973864503724363726880),(1769,188569935462422),(1770,127558718357541),(1778,11806353092076122800153),(1779,12618036868861905264713),(1782,125907034775613),(1784,1085493417231065254),(1788,22972247214591635689095172),(1789,14130669884555758592073),(1790,106390158035981287140098077),(1792,3800421132487614603289),(1794,11584834533905108541466),(1795,125906699354275),(1797,84628386370159656816549908),(1798,11806425149670295044137),(1806,84628386370172851560062996),(1808,38386973832960382815485977),(1809,1080973869852729385),(1810,1121515067961434281),(1812,1157562000948854848),(1816,1067482317055287450),(1818,14093884491596093153335),(1819,1157562000948772928),(1823,15237474527328661594185),(1826,905319193217540233),(1828,9187505472237002850332),(1829,14093884482798926389303),(1836,309517654397539374763851620377),(1838,1044961022195466404),(1841,309519165960682791220285775897),(1844,684600475647549464),(1847,684603773108674584),(1849,11342749820),(1854,15369281660),(1855,106389051208817216156344337),(1856,2535556245424471101235251376267289),(1858,1878069771338743868),(1860,4685981958111478079561),(1861,136904567234744),(1871,1042405963944572395698539233305),(1876,136355146989688),(1877,132507057823868),(1879,136905372541112),(1886,1085496718383685796),(1888,16644489270),(1894,84628386437713650757320721),(1895,869296445122871350),(1896,125906699182228),(1900,15302311990),(1908,1260143204043472814577201588117687783630356484),(1910,812120101421584147896101838865),(1912,9482743415871583944800),(1913,1116958684258836505),(1915,1080989268317118505),(1917,11275116584),(1918,15302197288),(1919,1117002666804453401),(1921,15301845078),(1925,2292179711696774707165239630397465),(1928,9187451440589568508040),(1929,17047519358),(1930,125357211492416),(1931,11275280424),(1933,16643981413),(1934,16644866168),(1938,136901815509155),(1939,136904768544952),(1940,7010609527556194746520),(1941,1116985073611890761),(1944,136902151209124),(1950,1396146123604926483),(1954,11806353092076055748637),(1955,103366375186580),(1956,100616321048724),(1962,299612925157436709688140177437),(1968,1117025214645706872),(1973,8449581673792694198408),(1974,136350784594040),(1977,900812295525097609),(1978,136354811125880),(1979,16644350072),(1982,1116981778298609784),(1985,101166076862597),(1987,100615582810233),(1991,12885893184),(1993,11806208974138261184544),(1994,136901815509140),(1996,11806208975237772812317),(2000,977366891315003420),(2001,15301836921),(2003,1867897),(2009,8120967257),(2010,8892362086603887812806),(2011,136354743689336),(2013,136351791128696),(2014,132507057823948),(2015,16175112393),(2019,12282175609),(2032,15369281576),(2034,13208364209366676987945),(2035,1117018614286942328),(2048,101713147510824),(2049,129757943210147),(2052,11342749740),(2053,103912170799148),(2054,9187559537972519706665),(2059,1612349146718330947),(2065,2109610787560398836092710112460808),(2069,70124486763723117422739619),(2079,8539350060384003834902730238009352),(2103,1117018614018506872)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2472781 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43a19fcbcf10b9 0x43e355839f04e6 0xb3435584b704e5 0x1d3c19f427385ae) (w 0x7f47f287cb04e6 0x9e4495810f119e 0x1864166832115ea 0x43e6e082d708b2)) (q (w 0x1aac0878dc113e5 0xc8416b82c1059a 0x9ce2718aac821f 0x2444a4830f029d) (w 0x1aac2728dbb1156 0x292433a801884f3 0x29e4355809109b2 0x190c08781d30cee))) (q (q (w 0x1aac2728dbb061e 0x1aac16e82791292 0x16f42e588a284f3 0xb3628184408583) (w 0xba139c27304f1 0x2352017c273021e 0x7f40fd88cd181a 0x13443798e7f13da)) (q (w 0x1d8439982a90306 0x26ec57c87650f66 0x1a3c30085ef0eba 0x13fc35f875f13b2) (w 0x279c46741fb86aa 0x1afc3ae89bb03f6 0x29e40a4814f0016 0x19dc01787d30122)))) (q (q (q (w 0x9cc321810f03a6 0x62017c6ab1b82 0x2b8c4954149891a 0x26ec33a8149119e) (w 0x1afc177875d06da 0x53c00589f906be 0x19dc3e9809114f2 0x9cc321810f03a6)) (q (w 0xbe01786ab1b82 0x217435584250015 0x74c139802f1b82 0xbc4288643021e) (w 0x35aa017c6ab13ba 0xc3c0df41498632 0x1aac01789b910ae 0x8c1b48282805f))) (q (q (w 0x26e4048800b061e 0x8e017810f0d56 0x72c3bc8eed0f09 0x2dbc5988761038a) (w 0x60c35f89b307fe 0x235444984d10b2a 0x26d44678855119a 0xd1453c814f0552)) (q (w 0x74c6dd800b0122 0x37041398643021e 0x8c33b802f1042 0x8e35589e30d56) (w 0x2752017c34d0015 0x74c40a80918002 0x19dc32189e30d72 0x3ac0b4410f8046))))) (q (q (q (q (w 0xc9c1cb868881d7 0x8c08785bd1232 0x238c67c8e0a821f 0x173406e870f0e66) (w 0x1afc1548b6f0ec2 0x406a88ad0096 0x24e41a981830cee 0x1a2426089671d5e)) (q (w 0x366c35b85bd1322 0x43c33b800110e2 0x16f434481490046 0x5a600089908293) (w 0x25220dfc0230cee 0x19d40df41fb8d6e 0x19dc1da8149102a 0x8c4c841498046))) (q (q (w 0x9ce26e8928837f 0x2c10e83eb037d 0x9e6087886f0aa2 0x3692141c10f10dd) (w 0x238449b85870436 0xb444dc81a10a26 0x6fc45589650b96 0x7d435c828304f2)) (q (w 0x686321814903a6 0x68435c8d9b12f5 0x1364321814903a6 0x5240e986b90d0e) (w 0x366c49741a18c86 0x86e33a81a0837f 0x5240e986b9037e 0x5240e982730c86)))) (q (q (q (w 0x86c4be41bf8c86 0x190c0a481d315ea 0x69c001421b8046 0x366c00c4003810e) (w 0x5240e986b9021e 0x1a1200cc1bf0c86 0x74c35c80190582 0x3a0200cc6430292)) (q (w 0x2e8c442408789a2 0x6840fd8513010e 0x5240e980d70436 0x25740df80190c86) (w 0x5240e9801901ae 0x5240e981f50c86 0x660d086750c86 0x1ae433a8d9b10cd))) (q (q (w 0x684321814903a6 0x281200cc10f0032 0x53c45540878d6e 0x19dc190878281af) (w 0x21e04380190046 0x238c4568e011271 0x68619080188293 0x21c0d0816903a5)) (q (w 0x21e01186770c86 0x74a0b4c3851041 0x68401186770122 0x17344b340918c86) (w 0x238c45e89390096 0x36445682a906a6 0x205406a800b061e 0x21c400c89910122)))))) (q (q (q (q (q (w 0x8c08786770002 0x21c32181a103a6 0x8940e2846a8123 0x2dbc38f856506ee) (w 0x134402580a50df2 0x26ec3b282a90306 0x1d84399870f0eba 0x1b320d3c3510d7e)) (q (w 0x69c49c88bd05be 0x276434785fd102a 0x249427f86bf0ebe 0xc3c471800b06a2) (w 0x644c886770002 0x223c043810f10e2 0x6840e980010122 0x21e01186770c86))) (q (q (w 0x8c04383251159 0x190c0d081d30002 0xb0a00cc0190cee 0x3f2011c5590b72) (w 0x226a043c0e10182 0x1c0c16c40918182 0x1bc2087c33105ce 0x30419741a183b6)) (q (w 0x18b402781f0834f 0x338c15f83c907a2 0x9c196800b1e8e 0xbb41da831b0cee) (w 0x75c0f3879e804f 0x1f4c554884e809f 0x19dc43d8001111e 0x27f432041bf8b8a)))) (q (q (q (w 0x1e4188077000e 0x3c9c0038abf1301 0x171466d804f0032 0x14d2027c1bf0656) (w 0x21fc0df804f0d6a 0x6fe2028894809f 0x223c000832110f5 0x13c0e741d78cee)) (q (w 0x223433a888511fe 0x2fdc43e41cf809e 0x18e43bc83fd083e 0x223400586bf0ec2) (w 0x222435785b310f6 0x213c02788730032 0x20120ebc1cf03ae 0x75c2d68905030e))) (q (q (w 0xc3c43f81cf009e 0x128c47941cf864e 0x73c4a441d79e4e 0x7d62d986c483cf) (w 0x7ee33a81a91109 0xab451985131101 0x2c2fc804f10e6 0x21f210dc0191112)) (q (w 0x1d8c3918b9f1d16 0x223c357887b0d7e 0x73c0fd884f0436 0x221400585f9055a) (w 0x13c439858f0cea 0x21ea0fdc0191112 0x16cc35a888f0002 0x79c0fdc67703f6))))) (q (q (q (q (w 0x12c45d888083cf 0x2e7c3ed877908fa 0x7ec34285c310fa 0x163c33a8885039e) (w 0x2c15685f903ce 0x64444804f10e6 0x13c7d0884e809f 0x73c33b81fb0d0e)) (q (w 0x16b400c81d6809f 0x150c41841d79062 0x19d4442804f0b5a 0x222a027c88d039e) (w 0x1a52027c04f15de 0x1ba416c41cf81a6 0xd7434a41e78e56 0x11f4267841c83f7))) (q (q (w 0x89624980048437 0x250a139ccb70969 0x14ec29b84450a1e 0xa0e246884084f3) (w 0xe35d80030131 0x2e7a15fcc5d10dd 0xc8467a42c18b4e 0x13c06c898f009e)) (q (w 0x17e41ab8e6285af 0x398c745893885df 0x25f44c885f906ae 0x644c5800b13aa) (w 0xb5e16b898f0642 0x30427b8ce10499 0x37e44a1873b0b6a 0xa140db85d90ed6)))) (q (q (q (w 0x127c1358c0507ce 0x329c2268553027e 0x7342cd85f519a6 0x1ee43a0871d06a2) (w 0x1c8c3b087330ebe 0x4fe15683af0ec6 0xfbc54c82df0abd 0x2420dbc5c3117a)) (q (w 0x28fc48484fd0bd6 0xb242688b9f0e2a 0x6dc49c85a708fa 0x1c8c3d9813f102a) (w 0x1d8c3b2870f0e66 0x212c1a883af0ec2 0x262c00582ad124a 0x354456898f0032))) (q (q (w 0x24616b89110306 0x17e435f8d2b173d 0x22f449c85a71322 0x22b400c898b055a) (w 0x3c4c06c800b01aa 0xb5c4888091009e 0x31644a94091931e 0x52444a424d9222)) (q (w 0x10142468ce30293 0x35406c88bd12ce 0x10140a442858032 0x40fa0a4c01912ce) (w 0xc3c50c87611712 0x24e42d3804b0292 0x22b400c898b055a 0x13c005835101aa))))))) (q (q (q (q (q (q (w 0x25f40db824d050a 0x221c4c7809113aa 0x309a048cf13131e 0x9440274015802a) (w 0x2465b2809081ab 0x1f7206cc0d9009d 0x6de1f081498986 0xb02126c47d095d)) (q (w 0x13a128c2ad0bf2 0x33402742858a0a 0x13cc27f84b30583 0x47c22d80788593) (w 0x205c02981650286 0x36cc194805b01e6 0xb2402780cd0332 0xe6c19684f309fe))) (q (q (w 0x285c02e892a80a7 0x234c1cd832d0032 0x28ac39184331b22 0x6411887f70ffe) (w 0xd0c3e7405b91a6 0x16e02d805d8d1e 0x16c03cc5f90015 0x64048823100a6)) (q (w 0x46c3bc8a1e80a7 0x3340cc892b0fb6 0x13c1f083ef15a2 0x13fc164852d0a56) (w 0x1c8c1df864c80b7 0x1743fb87ff1386 0x1884417807900b6 0x16e19688310b1e)))) (q (q (q (w 0x364416483ef1255 0x2764391807900ba 0x16c62a8809101a 0x38dc44f895d1062) (w 0x16e19686770002 0x2b4c0eb8797125d 0x200451587b30866 0xcb402e80910fee)) (q (w 0x50c0848b0480bb 0x22405680a701e6 0x8450a842300c6 0x3340cc8db30236) (w 0x13fc0274021865a 0x8627982c90042 0x14c010807900b9 0xcb400c81b480bb))) (q (q (w 0x484608838e80f3 0x1bf436a86f70eae 0x3bb4299802908ee 0x1bfc38087ab1016) (w 0x1e543cc879313d2 0x18a41ff84c30a26 0x379c2ca84910c4e 0x144c33b80010986)) (q (w 0x6441f891f038e 0x2b45418932815b 0x1e402788310032 0x16c02e84f112ee) (w 0xcb4048867701ea 0x6429480530042 0x3cc7b98a7e8043 0xf4408d8115004e))))) (q (q (q (q (w 0xcb43cb87cf01a6 0x14e1ac87ce804f 0x6ba010c6750041 0x1a0c33b80010b86) (w 0x19d44e8832d120e 0x16e04886770002 0x16c3088b411e29 0x16e04886770002)) (q (w 0x23741c280531041 0x274c02d890b09e2 0x400c80f50042 0x5450180910cee) (w 0x297c223401589c2 0x2592010c0150cee 0x270401340539d12 0x262427089371a36))) (q (q (w 0x3d433b800114a2 0x2592013c5510032 0x17d40138797146a 0x2c1568327043a) (w 0x24da013c0191312 0x6a44bd405380a6 0x845288a03004e 0x19dc00080f5002a)) (q (w 0x66c02740158122 0x9e7f082e88043 0x16e00a84e71b51 0x214202ec3ef0341) (w 0x35fc35789491cc6 0x1e600c81c70122 0x544288e631305 0xc841a180790d22)))) (q (q (q (w 0x22ac2fc8365009e 0x22a40058019038e 0x10c462f40799e2e 0x16c056c797142e) (w 0xc8445580791132 0x24202dcf171152 0x225c000807994f2 0x317a02dcf1700b6)) (q (w 0x3c5c454805b0352 0x17e4455405b9156 0x101a066c019038e 0x75c1d980f387fe) (w 0x227c056889918be 0xc8402d87cf019a 0x2c33b8001112e 0x24400c81c71156))) (q (q (w 0x3f843d0877c815b 0xc8462f805b1c0e 0x29e444b40cd9156 0x1f3c33b80ad019a) (w 0x33444b40ad80b6 0x6400580ad0942 0x51403c8896815b 0x1e633b830f0642)) (q (w 0x2b4066c6711151 0x640e341099156 0x2432090c8a9023f 0x94448541458002) (w 0xaa4207890a82cb 0x23f40b2890e8333 0x381412289bc82cb 0x18b4229419b866a)))))) (q (q (q (q (q (w 0xc0410981588343 0x174c333415985fe 0x25ec2478936835f 0x16942cb85a31156) (w 0xb5e2458440836b 0x1faa18cc2071b25 0x27ec169431b81ea 0x692194c40505a7)) (q (w 0x9861c982c704c2 0x13a001c3590005 0x3e9c000432d86aa 0xcfe1f689a0865f) (w 0x388a1a4c5a9126d 0x164c2c083ed0652 0x242194c0910002 0xfca194c329065e))) (q (q (w 0x1da40b7814d0f1e 0x14fc04f8403182a 0xbc4470409f8a26 0xc7c174414d92ca) (w 0x108453642f181a6 0x16947d38671126e 0x24ca197c5810b52 0xd3610e85950766)) (q (w 0x6449a85a112f1 0x647b0435b9dee 0xe3e197835b06ef 0x26821c9c28f0bc5) (w 0x644bf838f0046 0x8e197835b0b02 0xe3e49a85a7130d 0x6fa1c1c38303d9)))) (q (q (q (w 0x23f40dfc1d7062a 0xe3c194821d0b4e 0xcbc1ad8023069a 0x75c0df89a683af) (w 0xe3c1ad8329043a 0x8e011834d065e 0x6fe48585a711f9 0x540ebc651120d)) (q (w 0x4ee09d886e86b7 0x163c2cd832106b5 0x8c54c8329043a 0x1ecc04f435b8b02) (w 0xbd43a687130e52 0x131c66e80e70716 0x21ac205809112c2 0x27e00c88dd002a))) (q (q (w 0x88404f88ff1279 0x269c714831511ba 0x87454c868306b6 0x6419783290b02) (w 0x27e00a802309ba 0x1edc4dd86e50531 0x30c060838d0f56 0x39c04e8cdd1b1e)) (q (w 0x27627f8513098e 0x261c2cd83ed12f1 0x88604f832f0046 0x13a14ccf610231) (w 0xa647db43159746 0xcbc4c680230442 0x3d8439f4221813e 0xca650b842a8533))))) (q (q (q (q (w 0x163c4bc8299130d 0x8c04f82210b12 0x10dc04c4023865e 0x26618486bb054a) (w 0x2bca04fc1c114f9 0x3dd404f42219eea 0xa962f686fa813f 0xcbe069860d1e91)) (q (w 0x281a1adcf7d05d1 0x766306835b03b2 0x1d1c2f18753163d 0xd6e0478afb0c62) (w 0xd6c31d82530009 0x7b42b081e907de 0xc8c52f89010ab6 0xb6c1a181450122))) (q (q (w 0x243419788df06de 0xd7441081d9063e 0x5164c68fb7039e 0x73e1548411075d) (w 0x69618b82c70349 0x24422c86b31169 0x94e338897a83d3 0x5216dc1d50f35)) (q (w 0xa1c315432f9afe 0xd6e3588090850f 0x1b2425c81c51dd1 0x193c56c8b090a5a) (w 0x1ccc3ae87930caa 0x7e43b187230ec2 0x1bb4124826c8717 0x36ac63981850dfa)))) (q (q (q (w 0x13a136c3c102e2 0x188c125435f86be 0x17ac136438d8c36 0xebc15d83730dfa) (w 0x9b615883b906e2 0xe3c2c78f750c5d 0x25fc4b642bb930e 0x8e01182bb0532)) (q (w 0xc0214cc25d0681 0x2c618485010162 0xaee4908019123d 0xdc6436801910d5) (w 0x258a0a9c44502a5 0x6449943739c02 0x1243b8438f926a 0x11f42fc8936872f))) (q (q (w 0x299a1d9c6530c9e 0x39c3a243b989b6 0xf261f689ca877f 0x13cc282832d0d1d) (w 0x2d600c80b4865b 0x512082c6770209 0xa0410141458016 0xa061ac8f308407)) (q (w 0x18321e8c0db11d9 0xc9403c43e58016 0x560fa801480f3 0x9da040c3110101) (w 0x17044ab41f58416 0x55e1ac81568417 0x69213bc30905ed 0x433f41a5a012)))))))) (q (q (q (q (q (q (q (w 0xc46118843a85ef 0x18ca1f3c4d51629 0x166c24f41db83b6 0xfce2cd849a87d7) (w 0x1a0f5c4df03d5 0x168c10d40078b5a 0x100e15684108437 0x2f2207c1750f01)) (q (w 0x162c0da40bd81c2 0x10461a8860e836b 0x1a020b5c01902d5 0x2c39044218016) (w 0xa762ca829c884b 0x9e2087c00b021d 0xd2c0cd427987ba 0xf7635780908337))) (q (q (w 0x242215c6b30121 0x1a7c04843a7874e 0x10de34e80908867 0x24221dc4590121) (w 0x18dc04844478c62 0xe7e1cf809088b3 0x2421ccc3990121 0xeb4048445b8ba2)) (q (w 0xe861d08090875b 0x2421d1c3a30121 0x16ec04843a98752 0x122e2d9809088e7) (w 0x242247c6ad0121 0x1a9c04844918a46 0x127e35180908937 0x242251c6a50121)))) (q (q (q (w 0x1aa404844a58d42 0x12b634885268123 0x10b225bc6910c7d 0x1a44360442d8d22) (w 0x139634886bc898b 0x13a092c125009d 0x65c027436586ca 0x6760ce804e832f)) (q (w 0x13a064c0c9009d 0x504027407380e6 0x6360c6804e8283 0x13a0c7c18f009d) (w 0x50c02743398672 0x1ee095807a809f 0x142a03ec12b00f9 0x4ac0d641438256))) (q (q (w 0x6ae09581aa835b 0x1fea095c12b06d1 0x63c01e4369898e 0xf2059c5490166) (w 0xfec28f418f875a 0x13c61ff87931386 0xa5c25b85dd2005 0x64243847b0fea)) (q (w 0x8d425144878b5a 0x14342514235894a 0x13de23989ca896f 0x32602a80c90235) (w 0x62c2598541162d 0x170c1f784dd14e2 0x170c1f784dd084e 0x12cc22e8142884f))))) (q (q (q (q (w 0x109c6ba8a710316 0x62e26e83ef0b86 0x7cc33a8945120d 0x232c7008d3b112e) (w 0x23f448784e110b2 0x369a213c90309ba 0x19a460686fd09ea 0x30345c54505805e)) (q (w 0x58c04842238446 0x19341a18619067a 0xe9c11185f70cd2 0xfec33a850511ca) (w 0x23ec3e488010fc2 0x163423e890f0982 0x137447e8e8907fe 0x109c26c890303a6))) (q (q (w 0xda441186db0ede 0x163448183ff1aa6 0x21640e984dd11fa 0x27da0b1c4d909c2) (w 0x241a0b7c16f0a2a 0x225c2f285f10526 0x2fdc041827f07c2 0x32bc3ba87d70292)) (q (w 0x2164260816f02c6 0x136423e890f09c2 0x23f41ff81d30b1a 0xa4a0b1c90309ba) (w 0x20e041827f0bca 0x2e5c1fd88f10ab9 0x1f843c989c30f66 0x3dc44b80830fae)))) (q (q (q (w 0x22ec5fb83e10022 0x138442c84c10292 0x163426c847d121e 0x137447e83ff03a6) (w 0x194a041c9071206 0x270c3ed857104f6 0x3de31187750ef2 0x188c07b896f0105)) (q (w 0x163426c847d121e 0x137447e83ff03a6 0xe9c04840839206 0x14cc66b850d01ef) (w 0x1ddc4ec84fb0cd2 0xcda0b7c7790f5e 0x143407b88e519ae 0x1d6481181230722))) (q (q (w 0x1bd402381810e36 0x23ec411816f0dfa 0x39421382ed1d12 0x2e5c3a8808301c2) (w 0x1dd44e183fb0f26 0x22bc2c6890307fe 0x243c26087790f5e 0x23f423e84e110b2)) (q (w 0x20e0e984d909ba 0x270c04186190ad5 0xffc0e9858d0eea 0x20e48184dd11fa) (w 0x20c5fb851d112d 0x21640b18675120e 0x74c26c890f09c2 0x240c26e88fd07fe)))))) (q (q (q (q (q (w 0x2bfc3ba4083884e 0x3c5404185c88247 0x16b478a4083921e 0x58e041890f1856) (w 0x184462c8405090d 0x20c2058675120e 0x58e0b1821d121e 0x58c47e83ed1e29)) (q (w 0x37546044163921e 0x1f8c609873907c2 0x594025847d09a2 0x74c2fc8a5111fa) (w 0x2c00c8199121e 0x1fcc48385ad0ca2 0x58e10e8c2702c6 0x75a0b2c4cb1729))) (q (q (w 0x640b181bf0b36 0x58e10e8c2703a6 0x5be45e818b01b1 0x60647e825b14a1) (w 0x296c62c822f080d 0xd5c73181811196 0x243c2fc8a510106 0x163c00580190332)) (q (w 0x62e0b188fd03a6 0x36430581811195 0x3c540b1816f0316 0x36d40a34163921e) (w 0x225c0418c2700f2 0xa14259408382c6 0x4f41a041638582 0x60612c800482df)))) (q (q (q (w 0x62e1ff84cb0831 0x125a0dfc5dd1341 0xf8c22741d38afe 0x1b62ff84fd00da) (w 0x29602482ab0149 0xdc20d7c2c5035d 0x75e41089631c42 0x128a111c39f093d)) (q (w 0x1264030422f873e 0x1292120c66d0482 0x11747de425b86b6 0xe8c1d0803c84f7) (w 0xaae02688e08527 0x1f0c2b742c59156 0x26341bb8fb686b7 0x9ec7d383698032))) (q (q (w 0xe464ec832c84f7 0x26320cdc3850335 0xd7c17543a39f4e 0x7560ea902a87c7) (w 0x109e1a185691859 0x40c07e81b11121 0x1a52227c0bf05b2 0xf9a22ec0d90672)) (q (w 0xf9e05f80d902ea 0xb621d5c3ab11ed 0x36417344978926 0x125e24b872a89fb) (w 0x6560258c510329 0x406983e7043d 0xd645448bb4843f 0xd04044813c87cf))))) (q (q (q (q (w 0x10ec215849e8683 0x1426197898c8a0b 0x142e16a842b07b1 0x23da287c1ef1f45) (w 0xd6424080e701c6 0xe7420e821b12ca 0x1dac3a4844307d2 0x8ac06086c703fa)) (q (w 0x1ce401b87271956 0x248c42387f10fde 0x25ec02581b5076a 0x143c06d80090ce6) (w 0x69c23740e3855a 0x1f1a0d3c6e50e9e 0x15e2071c4c101c6 0x25da10dc4730726))) (q (q (w 0x25e44bd80190c2a 0x263430a89868727 0x11be50988f68887 0x1b2287c4470bc5) (w 0x8e468a406d88ee 0x16fc1f784608473 0x7dc0d9822888c3 0x3b607686cf07fe)) (q (w 0x21920fbc35d092d 0x7dc237830b10a6 0x2c343e641f7a012 0x29cc4bd422987a2) (w 0xf4649b8e730ce6 0xbac1af8fb31669 0x26d42c982a911ee 0xc3419188e11156)))) (q (q (q (w 0xa4c282430d85d2 0x125e1b6849e88ef 0x2c282c67112f1 0x2eb408a451d92f6) (w 0x14bc3c984e11e06 0x12bc3eb81670a62 0x45623e82511a62 0x59c16484230235)) (q (w 0x18b2164cd31095e 0x46c0f88e45075a 0xeb40d044238192 0x65c083803d0852) (w 0x285c16484750846 0x26d446c815b138a 0x24bc52384e7150a 0x3d408288a3022a))) (q (q (w 0x25dc28e834505d2 0xc9c4bd80150032 0x41e724882101b2 0x139c21181410965) (w 0x12bc2798096822b 0x114c08a892f08fa 0xdbc46c815b0c5a 0x414451810706da)) (q (w 0x14741a282e901ea 0x25ec00a801912ee 0x208406c832705ce 0x228c00c900d1c92) (w 0xf41d68158812f 0x5040644105832e 0x32659e84df01a2 0x25c068c25312f1))))))) (q (q (q (q (q (q (w 0x41e0f182da812f 0x25e06c8839012d 0x41c174807901a1 0x34610e809701b2) (w 0x13b4187858f12d5 0x131c4978ed90716 0x1c8c7818251049e 0x13cc27d84f50e82)) (q (w 0x1afc1c9875f0ec6 0x219c48d88370306 0x34445182a9012e 0x25dc28e8ba106a6) (w 0xa3208ac9790032 0x296c4ae88d906de 0x25c08a84d90916 0x25dc00080d11146))) (q (q (w 0x14741a989790032 0x10cc2d789ca822b 0xea40dd80b30546 0x1a0c4ae845306da) (w 0x136424584b3037a 0x25e400c88a3050a 0x2ce0e188d90002 0x16bc21b81bb0ae9)) (q (w 0xcec27684dd139a 0x28fc5528243125e 0x13cc3a0873304d6 0x1afc1c9875f0ec2) (w 0xbac46c81c30166 0x454410835f0f22 0x219c06c83531742 0x34445182a9012e)))) (q (q (q (w 0x644bb80010a3a 0x25e129897b12f2 0x25e4187862d14fd 0x90c0b740b39f4e) (w 0x264c401874304d6 0x70c4bd812b1742 0x1e6c0678f8305ce 0xdb45b880ef0166)) (q (w 0xed400a817d077a 0x25dc158809706a2 0x25e4187851d0032 0x264c4bd40b39f4e) (w 0x2cc3af89d9019f 0x25dc04b851d002a 0x3e9c4bc830f0032 0x6406789768167))) (q (q (w 0x25c28e8fa712f2 0x344245894881a3 0x5d41e0875f13b2 0x25c1a880b310ce) (w 0x644bb82b10002 0x3e9c4bc830f0a3a 0x200c4d783ae8167 0x25dc158897b1326)) (q (w 0x25c19380150032 0x34628e8fa712f2 0x2d6430c85e1093d 0x264c26c86830b02) (w 0x27643ae89bb12f6 0xf043b187230ebe 0x5d400c89770562 0x219c05988d906a2))))) (q (q (q (q (w 0x25c28e897901a2 0x122a059cfa70002 0x33e00c8977019e 0x276406780b312b9) (w 0x219c0ba83c10ebe 0x404b835101a2 0x25e400c89770562 0x2dea04bc51d1f4e)) (q (w 0x3c94083879b01b6 0x24ba059c097120e 0x2e844bb8e63157e 0xcbc43389830032) (w 0xc84059834306ca 0x2c4bd8097120e 0x18841ee86868167 0x13743cb858f0c9e))) (q (q (w 0x1ffc3918251125e 0x25c48383211326 0x2cc45182ad1742 0x25ec00c89770016) (w 0x2cc1b284fc8167 0x260c04b89070642 0x25e04b89070642 0x127a058c39f0161)) (q (w 0x30424a40b388b6 0x1ce43728cab195a 0x25e04b8504819f 0x25ea068c433041d) (w 0x17742524097812e 0x41e35a895881df 0x4561b383630881 0x1a2a0a0c491045d)))) (q (q (q (w 0x25a0acc6b50656 0xc9c00a41a18cea 0x6ee30d885e802b 0x24320dec129009d) (w 0x544c641e38106 0x25c2cd8988845f 0x19cc0d0822e84a7 0x2a945fc422f812e)) (q (w 0x154c3df87391812 0xc3c25988e107c2 0x94c4c485f501b2 0x122c26c89490d06) (w 0x263443782850032 0x8bc0f182a90342 0x19cc04b845d039a 0x19cc4544253812e))) (q (q (w 0x25c1298efa84d7 0xa361318f4884a7 0x1bca151c48b1de1 0xb2602584cb18a2) (w 0x1d8a16dc00b1319 0x11402580410c06 0xaa40e681930782 0x1d820c9c5f50b36)) (q (w 0x2bdc1db89ef1d3e 0x34d2187c2a9039a 0x2094424432b8996 0x2594073832b126e) (w 0xc3c1b6849f0c32 0x5d415481cd11c2 0x68443782db06a2 0x51c129822f012e)))))) (q (q (q (q (q (w 0x6844c680191312 0x122c0c98ef0861f 0xb6c1a8830f0327 0x6844378175012e) (w 0xc3e1298147045e 0xd440c982af1319 0x5d404b830f05b6 0x51c11781a110de)) (q (w 0x51e04b867304a6 0x64e1ae87190449 0x51c13581470159 0x12441d84147812e) (w 0x8be1af88f6844b 0x1082129c95b028d 0x1d9a135c33901b2 0x1cac1ff80bf10c2))) (q (q (w 0x79e26580e703ce 0xc3e24580791291 0x25c129821d1e36 0xd7c27e4147828e) (w 0xd7c73982ea84a7 0x9ac19c86648657 0x25c339814684d7 0x2c0a2886c828f)) (q (w 0xd1676786d88673 0x3c6c1aec48f12a5 0x4c20a3c147012e 0x258c07381650996) (w 0xd8e1b989348263 0x4f21b3c3590675 0x128c19e838b8922 0x51a19ec48f06b2)))) (q (q (q (w 0x127a0a3c0970ce6 0x1164111439388e6 0xeb602d80b08753 0x914101811d0e59) (w 0x5e208ec335066e 0x6446e42038412 0x20c534420991be 0x130c73f86c88107)) (q (w 0x644b04245881a 0xef626f84228763 0x24da146c0d30519 0x26d43c38a470806) (w 0x644c4882108de 0x1e5a201c8e1131a 0x1d8449b8733154a 0x100c1af83af039e))) (q (q (w 0x1f3c0e682a911c2 0x263400c8989064e 0x65c0c7862c839f 0x3d2406483bd03e2) (w 0x13cc12240c981a6 0x154c226804f002e 0x7c03180a704e2 0x1e4c3a187b90f66)) (q (w 0x1f8c3ec87e10236 0x16dc66981050fae 0x208409480c9126e 0x734154892306be) (w 0xc9c3e7834309c2 0x26242fa8a410b02 0x3d240ad898d0032 0x34c04b8147039e))))) (q (q (q (q (w 0x10f40458298802f 0x46c0a181ad027a 0x7c4229801f0966 0x5c095859d0c5a) (w 0x73c0ad8f4912ca 0x26343e784e1064e 0x34c0a380970672 0x19cc0d0886f0106)) (q (w 0x24200bcefd012e 0x2acc30c81250a4a 0x1f6c4eb83eb06da 0xaa43df87bb135e) (w 0x1ec439183f2803f 0x104788827908ea 0x131c0738b1b007e 0x13cc47485d512ca))) (q (q (w 0x24dc26e83e10966 0x26242cd85f51e16 0x1612027c1cd0032 0x26bc5d38343003e) (w 0x238402785530f7e 0x17d415480d90306 0x640e689890b36 0x1134377806e803f)) (q (w 0x1d043dc82710aa6 0x2cc43af80450082 0x7c3c8834303f2 0x26242cd85f51e16) (w 0xaa406c81830032 0x7cc794401f839a 0x275c113833106da 0x16144d7873905ce)))) (q (q (q (w 0x19e455087f10686 0x7c4c6859f09a6 0x36422e82a9039a 0x51c0c180f5012e) (w 0x7e0d08017121e 0x23840878f452015 0x2c1d14041921e 0x3d52027c1a1008b)) (q (w 0x644c6859f09a6 0x7c027813f1312 0x68448788471246 0x42400b8147012e) (w 0x7e05688a8802f 0x18e27f83550d1d 0x1be00b80d90729 0x29e00b821d14be))) (q (q (w 0xd7c4108675022d 0x87403c84271f2a 0x12dc25c407981b2 0x1d74525879306da) (w 0xbdc6f284c701ce 0x26342a5886d06a6 0x5c10e80a700f2 0xac404b81470c86)) (q (w 0x1ba03cc1e3009e 0x87403c8059064a 0x2d478d406f802e 0x5c04b806f00f3) (w 0x29e195846e80df 0x1be04b867300dd 0x5c04b8d8d1e35 0x24dc3708cd2815b))))))))) (q (q (q (q (q (q (q (q (w 0x19d4158835110de 0x2b403c8f1d0da2 0x13c0a38017012e 0x25c3f98fa700de) (w 0x142c204803c802f 0xea4189839f0322 0xd9421f404f8856 0x7c41a801680df)) (q (w 0x2b604b867300f3 0x2d600b83dd02d5 0x87405a86731e35 0x2592056c097015a) (w 0x145c34340b59176 0xa4a064c3210d0a 0xd941ea83db033a 0x20841cc8156820b))) (q (q (w 0x25c00c8f1a821f 0xa4c0c683d6822f 0xc7408282cf011a 0xf744ef410586ca) (w 0x41600f8365020a 0x14cc30d8c0d10c5 0x1b4462864d04fe 0x217439187b308fa)) (q (w 0x356c26087ff1002 0x21bc343899309fe 0x17d4436885b1026 0x1b3c0aa406d8b06) (w 0x22ec33d899d0086 0x267c3cc86ff0e02 0x39c1ff80bd0392 0x211c49b896508fa)))) (q (q (q (w 0x46e6ad86750b06 0x496491864b1225 0xc74470839f0451 0x49408d86750253) (w 0x3c6c3438d5b0982 0x1b41a183591042 0x4fe082801f063a 0x46c094864b119d)) (q (w 0x1a1c6ad84c1024a 0x414036834b1e36 0x4fc058801f063a 0x3c6a036c01f021e) (w 0x71c036810f87ba 0x19d4064898c80db 0x2b408b806d043a 0x43c04b8147002e))) (q (q (w 0x1b67d38017012e 0x51a034c069026d 0x2b600b806d03d2 0x21b2064c105002d) (w 0x47417c41058476 0x92c30c82a4822f 0x45c1b683810936 0x258c07389970a2a)) (q (w 0x363c1ac850d1042 0x4144ef87c10a76 0x20044dd87510f66 0x13fc4c981770fee) (w 0x1644c6886d06ae 0x7c48e89211086 0x71c0648079021e 0x5c0a38097015a))))) (q (q (q (q (w 0x298459e407980da 0x1e2056c05b076a 0x262203cc0970ce6 0x4164c680c98032) (w 0x43e04b86730342 0x1a1208bc509002d 0x263208dc3210b5e 0x2f544c6411d87ba)) (q (w 0x49600b836501b2 0x474036811b1319 0x15cc24f411b802e 0x2f74470839f0a02) (w 0x1e8c025817712ca 0x24dc43783210d0a 0x474092811b131a 0x1b400b8147022e))) (q (q (w 0xab404b859b039a 0x25c33a8079021e 0x27844b240179f4e 0x6942ef826080db) (w 0xa4c0fa80a90156 0xc5c38383db0732 0x1e680482c7063a 0x112054c31701a9)) (q (w 0x10fa00bc1a1002e 0x2c4ef4045862e 0xc740844117862e 0x46e1f284688213) (w 0x23da092c01912c5 0xd6402d81298142 0xd641f382e6826f 0xc2461e413f863a)))) (q (q (q (w 0x55e1b289de828f 0x259443780bb11c1 0xcbc00f8e25027e 0x40f18f1d09ba) (w 0x56400f40bb802e 0x5c00081e30176 0x87409d40bb9e3a 0x78c197840b0176)) (q (w 0x19d478e80170002 0x18642be40bb812e 0x144c7108a3103e6 0x4fc43789651042) (w 0x11f4197840500a6 0x4ee00081e3126e 0x5c05d8053021d 0x4fc10688e0827f))) (q (q (w 0xcbc49b85990276 0x2ec04b810f0bea 0x5c00081e30642 0xc844c1801f1e3a) (w 0x5c00081e31e3a 0x24da09dc0970cea 0x8fc04b40bb8176 0xcbc05d886f021e)) (q (w 0x4ec78e800103c6 0x1ad44a940bb802e 0x40f18f1d0176 0x25c33981a1002e) (w 0x26ec1c282be802f 0x20d405640bb91ee 0x43e1858274815b 0x78a09dc0bb11c1)))))) (q (q (q (q (q (w 0x318423440018002 0x3a6074892c827f 0xb6a0acc2b9116d 0x25c33a8fa7002e) (w 0x25e35a88f8802f 0x1c4c19b812d0201 0x2d343a3874d0ea6 0x12c26580e70e0a)) (q (w 0x56e4b1812d870a 0x258a063c0b9018d 0x154400b416b813a 0xb540e98404831b) (w 0x10ec215847708f6 0x6462098016831f 0x8f20cbc3990679 0xc7431782e90406))) (q (q (w 0x22a42d88aeb03ca 0x67600b80f50ce2 0x63e00b810d031d 0xd940d0c39d002d) (w 0x9cc00b41a581b2 0x3f9c00b41ad8d2a 0xd3c2448e588393 0x29f4410847d07f2)) (q (w 0x3b4436f8605130e 0x73600b80f51182 0x8520e7c16b11bd 0x4343248377035e) (w 0x25e4c38097002e 0x276438981310cad 0x3022098c7310e6e 0x25c15681311af2)))) (q (q (q (w 0x237c10e8ed10d2a 0x5c1f689350096 0x5e40ee84b4812f 0x159c4c34131802e) (w 0x6be00b817903ba 0x564327861d1789 0x25d44ec87230a9a 0x1c2c38687110f26)) (q (w 0x12c26580e702ca 0x258c15685f906ae 0x25c05f8131035e 0x8c0e783ed126a) (w 0x5c46f81a51086 0x4c62fc8e62812f 0x20841f6815b1269 0x237c04b834306b2))) (q (q (w 0x73204bc017034a 0x18bc49a8127017e 0x5c27f8177196e 0x17e473185e682b7) (w 0x56e00b815b06ae 0x97a0b2c4b50d29 0x6be1e481c108b6 0x34740ee81f309ee)) (q (w 0x7240e6c0bf02f2 0x12c4b184cb035a 0xdd41f68197126a 0x63c4c388df02b6) (w 0x33c0aa415b802e 0x8ec1fe896308d6 0x61c5838a1d1956 0x18bc2d589bb0e72))))) (q (q (q (q (w 0x24d43fb88030906 0x13fc7318993095e 0x210c011821d02ee 0xab42fc834311be) (w 0x26c0d340cf802e 0x124425c803d0f3a 0x128c05980090a1a 0x208417483c3000a)) (q (w 0x12c247837506b2 0x5c1f689350996 0x157c2b981c08013 0x127c05982c304be) (w 0xba400483c30726 0x5c2478359062e 0x5c4b188df1eea 0x12c4b184cb039a))) (q (q (w 0x33c1ba83ed126a 0x56c18b83591042 0x69404b818f130e 0x5c0ce867111be) (w 0x10ec23983868013 0x29142af847b07ea 0x25e00b85b103ca 0x26e00b810d05a5)) (q (w 0x5c65b85b10c65 0xfb42028096819f 0x12d42124097802e 0x55600b8cb7019e) (w 0x56e00b80d920dd 0x1d8404d8463130d 0x2fc07c870f080a 0x24d4025817505d2)))) (q (q (q (w 0x25c454815b07da 0x26e00b8001121a 0x26c0e18ef31635 0xfb41ba89350096) (w 0x8c154815b02ea 0x55404b88a90662 0x19c4000890d11be 0x2600b80f50012)) (q (w 0x5c65b831702c9 0x3b440bd82ea8137 0x55600b836501b2 0x2fdc30c89ad0455) (w 0xab449b83b30096 0x59625582e882b7 0x16c40f2831d0abe 0x4b447b417b802e))) (q (q (w 0x2594175834306b2 0x5c0868ebc825b 0x22ac09688e0830f 0x5c1f6893702f6) (w 0x72c035801a825b 0x10743bf8777006e 0xf84258815d08ea 0x1aec426855f04f6)) (q (w 0x5c05f804b021a 0x72c01b87f08037 0x6c4c484350cf2 0x554470812d017e) (w 0x24dc18d88ab0692 0x5c0bd814d07da 0x56a00dc0171cfa 0x1ce4393872307da))))))) (q (q (q (q (q (q (w 0x19e43f887ef0fda 0xde00b85a509a6 0x19405984910195 0x12cc22a80e3041e) (w 0xb0c59585030ac2 0xf0c1e783931932 0x22ac17582e9079a 0x24dc24780f502f6)) (q (w 0x343a035c01707da 0x12941b689650a1a 0x13dc239839303e6 0x34740f981ae8167) (w 0x1f34059896501ce 0x262403580bf01b6 0x12c18d848f031e 0x5ec45583ed126e))) (q (q (w 0x39f400b88e1032e 0x6c0c78989006e 0x26c0aa817b1156 0x33c212401b802e) (w 0x26bc37282a7089e 0xc6c49b86790fe2 0x26243178175036a 0x3d436f8cb708ba)) (q (w 0x5c487898d11c2 0x9243ea8286806f 0x1a646618205010a 0x1d4c405851b02fe) (w 0x1d1c50781e10eba 0x259415f88f70276 0x3643d2834306be 0x243c1bd884701ea)))) (q (q (q (w 0x1462035c8e10c86 0xdec035817506a2 0x1f9a035c8e1121e 0x26240da86790e2e) (w 0x794317831b00d6 0x5c470890f06f6 0x26bc7cc825280d7 0x19e43f387f10176)) (q (w 0x22ac1f683490636 0x3d41bd806b0662 0xdc487898d11c2 0x10ec19f406b802e) (w 0x3542042c017021a 0x24dc207873501b2 0x26240da83ed0636 0xcc445582a9010a))) (q (q (w 0x243c01b806b012e 0x3d4004898d0036 0x19c419c4009802e 0xde37180168037) (w 0x2035c00903be 0x2ce035809b8ce2 0x5c086848d193d 0x127404484ac8177)) (q (w 0x840b1854f0a92 0x6a010c4db050a 0xfb400b401b8012 0x33e02d81a08197) (w 0x2084071c35f0341 0x13d44d7874304da 0x12bc3f184ff09f6 0x11ea07ac47d04a2))))) (q (q (q (q (w 0x4b6239821b0aaa 0x256c0b182c3080a 0x53600b84db0196 0xf24248828f02dd) (w 0x193c1b686190122 0x1ffc4d7872319e2 0x5c2fc82a91006 0xee409682c282bb)) (q (w 0x256c202815d065a 0x5c0a685f90196 0x312c1c8875e825b 0x4ac1b78ed11c1a) (w 0x136c0a6812d1042 0x261c00985f901ea 0x237c49a88a90046 0x32c3388843121a))) (q (q (w 0x256c059801b010a 0x2403581df01a6 0x17ec06a4013802e 0x5c405181850a22) (w 0x28ac391834302fa 0x26dc54086250c3a 0x133c22587e70fda 0xadc2d488471602)) (q (w 0x1ae13789b68037 0x24dc34a80a38686 0xd4403540b386f6 0xdec00d80210166) (w 0x32c49b80d3098a 0x2624437895b1156 0x26da00dc98d121e 0x34c65b849718fa)))) (q (q (q (w 0x38c47b4021802e 0x26bc0108f55105a 0x133c22587f10c32 0x16a4069854b1602) (w 0x243c4c482b7131a 0x1a5423780a28043 0x256c45580d30c0a 0x2ec4c480cb126e)) (q (w 0x86c161406b802e 0xee2051c0170ac2 0x11ec04885550a7a 0x17943278619093e) (w 0x1fb41b687230146 0x13242468679136e 0x24dc2d48965080a 0x2ec4c482b70196))) (q (q (w 0x1ac1a8895b1156 0x6c0108017029a 0x24dc01b890f0176 0x21bc4ad80cb1156) (w 0x2400988e1131a 0x4e7f080168013 0x97a00dc05b191e 0x170c00b40218ba6)) (q (w 0x28e2e3801680d7 0x5a059c3ef002d 0x170400b40d58b8a 0x5362b18016825b) (w 0x5a0aec561002d 0x155c00b416387f2 0x5c61fa801682df 0x5a0bdc36b002d)))))) (q (q (q (q (q (w 0x6341f4417f8c12 0x63e2df8016830b 0x5a0cbc1dd002d 0x155400b419d83de) (w 0x6b62af8016834f 0x5a0d7c68d002d 0x367c00b41c99b6a 0x73e6f68016839b)) (q (w 0x5a0e9c617002d 0x2cac00b41dd9c0e 0x786242801683bf 0x5a0f1ceab002d) (w 0xb0c00b41e59be2 0x7be511801683d3 0x5a0f8c73f002d 0x3dac00b41f59f6a))) (q (q (w 0x80e516801683f3 0x5a102cc4b002d 0x17c00b420d8862 0x83e6cc801680bf) (w 0x5a0d1c1a3002d 0x123400b42158fbe 0xe601c80168437 0x5a03bc077002d)) (q (w 0x190400b42298b5a 0x43608680168477 0x5a11ecac3002d 0x6a400b423f896a) (w 0x20604080168353 0x5a122c457002d 0x2b7400b424b8f1a 0x986150801684a7)))) (q (q (q (w 0x5a136c543002d 0x82c00b426f94e6 0x9c67df80168417 0x157207fc0ff002d) (w 0x46400b4273831a 0x9d645e80168233 0x5a13cc73d002d 0x1ff400b427f8e92)) (q (w 0x6360c681d0850f 0x5a0e8c489002d 0x76c00b428f885e 0xa66283801683b7) (w 0x5a0f6c1ed002d 0x107c00b41eb83d6 0x17602e80168543 0x5a141c283002d))) (q (q (w 0x397400b4007800e 0x9e0138016854b 0x5a153ced1002d 0x1d400b426584ca) (w 0xae645f801680eb 0x5a15fcd57002d 0x8c00b42c38792 0x27e04f80168047)) (q (w 0x5a163ca3b002d 0x121c00b42218442 0xb4e1c18016859f 0x210200bc461002d) (w 0x25ac0bc82d59eee 0x1216dc3090ce2 0xc4e42082f7832e 0x2416d80d30496))))) (q (q (q (q (w 0x4660f1811885b7 0x2fc18188071081 0x1ce4080871501ba 0x5dc3e387f10dca) (w 0x78e02585a90612 0xc0e0b1819d0359 0x18f40e081870041 0xc3e681970422)) (q (w 0x644437831b03c6 0xe49b810d0612 0x2104010c1970f99 0xc0c00180d3030f) (w 0x6c18a810d0232 0x11943e340038102 0x61a086c31b0096 0x43443780d30496))) (q (q (w 0x6d415680cb126e 0xc240c880031312 0xb6c4c680810036 0x36407140038012) (w 0x78434d84408037 0x92c17b8f488103 0x5720c3c0d30233 0x7860f4844102f6)) (q (w 0x19c05580890379 0x242044c1630056 0x84c17d803d0922 0x1cc13f84730af2) (w 0x8cc174808903be 0x36414280cb080a 0x6c002821b02c6 0x9741a08066807b)))) (q (q (q (w 0x57c22f83a50056 0xe2c07b40678882 0x58c03384731c62 0x4ac1d380ff000a) (w 0x214065823305d6 0xa6407f4067807a 0x11b2044c08500e7 0x3d401e806702ea)) (q (w 0x58415b804b0112 0x21b40118987126a 0x19c4421890d00b2 0x32c17682d90466) (w 0x97a033c09b010a 0xd7c161845b08e6 0xb0a044c0d9054e 0x1d8c391864f0c32))) (q (q (w 0xadc2fc808908c6 0x1644368023130e 0x7040408671121a 0xbb403381970422) (w 0x19e0c3809b010a 0x1b941a1821f05d5 0x1f1c0ba87f11ae2 0x2634437845d0636)) (q (w 0x98c4558937121e 0x8ba040c2630f16 0x3644d782eb190a 0x1f1c20781c30fe2) (w 0x24dc0da831b0e6a 0x847a44091856e 0x91c010c0d30496 0xa1c45580810122)))))))) (q (q (q (q (q (q (w 0x263405d89890196 0x2240e04081921e 0x8ac0ad81f3007a 0x1fb439c87270e46) (w 0x103c0e187f10fde 0xc6c39a804b0f8e 0x263449b81b510de 0x1cc4c488ab056e)) (q (w 0x20404280cb050e 0xc0338021121e 0xb2c16740038012 0x1dc79383dd000e) (w 0x832003c2290642 0x6fc1c340098542 0x6401c823b02e2 0x19dc00080970012))) (q (q (w 0x8a452080070016 0x1e114830305ee 0x8a4003826d1855 0x2172001c003000f) (w 0x8c2004c31b1182 0x19c44914021825a 0x1102001c0031242 0x1c001403982f6)) (q (w 0xb4c01c81ec8007 0x1df400988f4800f 0x1f3201cc05b03ba 0x7ea01ec2e3033a) (w 0x9344c3405b817e 0x77412a803c80cf 0x3ddc647403d863e 0x3db4137407386ca)))) (q (q (q (w 0x1e003800480ef 0x20600181fd15bd 0x8f2042ce350005 0x22626b828501b2) (w 0x1204bc07f0005 0x8340fc827900ae 0x1a1202bca1709ba 0x138c34140ab87ba)) (q (w 0x27fc19440bb8d6a 0xcec1fb849e8197 0x10ac15f83590732 0x29f207ac017031e) (w 0x195a07bc7190926 0x3d44c380f715be 0x7f427f83590732 0x191446840f58006))) (q (q (w 0x22bc4cb84490bae 0x1ecc34789a31d9a 0x1d344ec87010e26 0xd3c17a87470e96) (w 0x13fc20580f51042 0x7f426381770046 0xc490809d01ce 0x372c3c98c94813b)) (q (w 0x13fc1e585130f56 0xf6207ac4c702ee 0x22c04982890356 0x63c21582bf042e) (w 0x145452a408b8006 0x1c8c3d989971b1e 0x17e415687ff1002 0xbfc04589871326))))) (q (q (q (q (w 0x248442180f5073e 0xc2426381770046 0x22a404e88df0236 0x19c44b1800310da) (w 0x1f9a04ec20f034a 0x7f42c98679077e 0x22ac4b288e10006 0x63c13681f481eb)) (q (w 0x14e423a84151312 0x19e43f387ef0f66 0x164c0bb88470a26 0x266444d40f78006) (w 0x1ecc2ed8227132e 0x1fbc51380c10e72 0xab433c8b030fe2 0x3741b3898911ee))) (q (q (w 0xc040f989470116 0x64407b839f05fe 0x22ac2c980f50612 0x25944ca8177041e) (w 0x211c4c6892310de 0xc0d28a17013a 0x2ae4106408b806e 0xcbc0458003142e)) (q (w 0x9c40b6408b8116 0x1c40268ea8813b 0xc131828f08d2 0x195c1568d0880e3) (w 0x33610780cc81eb 0x237c2b68309187d 0x1f5c436807f1386 0x193c338803507be)))) (q (q (q (w 0x7441568621080e 0x2cc0cf805d013a 0x135c107805f0b02 0xc04580cd142e) (w 0x1c42fc80f4813b 0x13cc281816d0c42 0x9c405981a5013a 0x135c107805f0b02)) (q (w 0xc0668a170116 0x127c1d0821880e3 0x177c2ee81c10446 0x24542a7409d8006) (w 0x57404e82d70852 0x8f40cf821b01b6 0x123c10784d70166 0x17741e1849e813b))) (q (q (w 0x68410d815d05d2 0x3aa4066c4a90166 0x123c04e85030ce2 0xc0458a1700e2) (w 0x3d614b842c80e3 0x4ba038c03700e1 0x179432787db144e 0x36c3e6819702ba)) (q (w 0xb1409f8283055a 0x262445586210b16 0x26340598271041e 0x3de001807110de) (w 0x27428180cd1931 0x3dc2478071142e 0x1c601b80030116 0x22c038806b0175)))))) (q (q (q (q (q (w 0x22e3c988ee80e3 0x53204ec47f103d 0x32c205dc36903d2 0x9ec06840cd82e6) (w 0xa4c24c82b90cda 0x3642068c2d1091e 0xa07bc7ff0e46 0x14c082408b8116)) (q (w 0x300c6c440ff8006 0xc02484810872 0x22cc5448ce48093 0x46e1b28071063a) (w 0x24d41c7807f0015 0x226441489130ce2 0x46e00180710236 0x774171819d0ef5))) (q (q (w 0x46c42e831f0582 0xe3a08dc07106ca 0x19c408b412f8ce2 0x20244ec8993027f) (w 0x226413288e7010a 0x1c4097811b00e2 0x4be038812e8237 0x1fe03f800b1269)) (q (w 0x244c42e812f018a 0x1c4467811b1052 0xb9208dc0370006 0x75a009c3650026) (w 0x19c413281e503e6 0x71c338801f0412 0x17e407b411f823e 0x13fc08f813f0cae)))) (q (q (q (w 0xc08d81090026 0x34ec4b140f7815a 0x34ec1908962823f 0xc1a097c00303fa) (w 0x34ec09783b103ba 0xb40fe867106e2 0xd9408d80f7076a 0x25c431402d8006)) (q (w 0xd1480b88c9006a 0x9443eb86711386 0xb43108e890152 0xc08d80f70b2a) (w 0x23c46fe86fc805b 0x13fc0bb8c81013a 0xd600186270c52 0xce415d816b0411))) (q (q (w 0xb407b800b0ce2 0xa401a89a2812f 0x270c51587130f66 0x13fc2ca872f0e6e) (w 0x1a3a014c00309a2 0x1bcc14e82670102 0xdc40fe80290d86 0xd5c33882bb0412)) (q (w 0x13fc07b811b012e 0x2082014c003005a 0x5dc66a812700b6 0x2c338833911be) (w 0xb427f80f70236 0x12ba01ac0030052 0x11f401a805b86ae 0x165401684ff0052))))) (q (w 0xa6001811b01ee 0x37ec725402d80de 0x20844b180030a26 0x82419786710442) (w 0x93408d80290ce2 0xb427f804506ae 0x46c07b85950052 0x298006))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12885942392),(1,102),(2,1327236),(3,1327148),(4,9150485864056416378969),(5,2039852),(7,10920940892388331929605),(9,106115220439068),(10,16711360608),(11,16174882860),(12,2040049),(13,1531932),(15,11275272232),(16,15637749872),(17,136347495768105),(18,11437445232199628939305),(19,12349243432),(20,869294792164483169),(23,136897586765883),(24,212945636025510547506212257796),(25,196819561537543),(27,1581209),(28,101166345297960),(29,16107118704),(30,106115489800316),(32,6490846497155943704778395124858909),(36,34155401422923549573955601),(38,544996034964021289),(39,1085473625350545534),(40,58337459959424590292328581),(41,7379269654813801767009),(43,136902687785063),(44,136347495350312),(45,309519165813086324479756673053),(46,13490217004),(47,8560262138234951499928),(48,900803498022609028),(49,14020088505352818532381),(50,900812294652502148),(51,337599987361042840733392411745464791441449),(52,703177749821759101036231082001),(53,16712016073),(54,129661869410118403986219033),(55,12953264156),(56,1646785),(57,1116998822741868572),(58,132506923114660),(59,136352932110456),(60,1153027618821357612),(61,918813498283499549),(62,918811848412078109),(63,2230247404067079753990341311117703733238243334),(65,1572928),(66,1720444884227678263),(67,84628054391811776824156179),(68,13489668124),(69,1860056471602651209),(70,106114751733918),(71,9150666052577034305639),(72,4056796394981477600441111803142169),(74,314470925933212748697324224541),(76,1085473625686335584),(77,12885942397),(79,1116986177217396856),(80,544992183720534057),(81,15638012073),(82,129660873150806793201623057),(83,55012360458563460211925020),(85,1121523863517593726),(86,12953264168),(88,1153027620096893054),(89,1646789),(90,812126146641045589243583471624),(91,72844274606351017906864224),(93,1085496168627339384),(94,26599578080275078760833043),(98,4686017992406457573417),(99,19948530528351828991590404),(100,16711123056),(101,46527685886543914835913028382597783574),(102,84628054328759732505051153),(103,11275501608),(104,596757223754394433893696520288),(106,16712016041),(107,7379517376985180373095),(108,1220636),(111,1396146123604959251),(113,12550570012),(116,1764733060227308270370662765346820),(117,1396163717603188767),(118,19938269866721508950288218648167124859998042929956529859772420),(119,1153051812507140222),(120,10604445847),(121,314470926117855854011760582704),(122,1076488965010219111),(127,900789752784945249),(130,8322482288),(131,136902151053408),(132,12953526312),(133,109961968525449),(134,4056937537977611932580232231723033),(135,102816619503660),(136,68177841823769),(138,16175177772),(139,106110925504552),(140,12282175636),(142,1157531215563030648),(143,74957828498595596609044505),(144,92367030714408),(145,12138421519646854815766),(146,16174219350),(148,6862747308301113286697),(149,864795044786577437),(150,16175145129),(152,309519165554746328059786534937),(153,100616656683160),(154,1071986469458173996),(155,58337644422338635130265655),(157,15237848374480540262524),(158,10604470301),(160,9445602261083358216288),(161,121509725872157),(162,10268639276),(163,106115154362520),(164,99136086636484344456749124),(165,12986944727638819987479),(166,129757942939812),(167,7379517368187208130601),(168,10330573032681254363144),(169,277327586008279246283613536262),(170,12953026588),(171,1116998818513354780),(172,111225344855152481691574289),(174,15839297700),(176,1116961435118215229),(177,1613957),(178,13221953700),(180,102263104725047),(183,15637979301),(188,136350314700920),(191,16175177933),(192,584378729834503880285938024551),(194,178125984538628),(196,34155991790787105546231855),(197,812120101642940573180854738952),(198,19948899503771746941583364),(199,16175145161),(200,12953518124),(201,12752216108),(202,402940849268354560117635997261734816776217),(204,1080969466973888553),(205,427415756497255400471982284776375700291590),(206,1351813),(207,120960776216738),(208,1540244),(209,129208186863660),(210,1581084),(211,15906709701),(212,2039961),(214,15570862244),(215,140754200232105),(217,13208337187766832242723),(219,99139185734528023141212233),(220,8120901657),(221,18777597042970793768115354129167073284),(227,16107044904),(228,136903694680233),(230,140754199961769),(231,12953395261),(233,17181909161),(234,8560118013149794607267),(236,1116993872926277676),(237,15570591788),(239,13758660749),(240,15704817708),(241,3914958176132735949052166900260889),(242,132504104542374),(243,463040655018673202732686639129),(244,1917125),(245,13490135084),(247,15839502500),(248,16175169737),(251,7010523924520738742316),(253,12550570028),(257,120960775823493),(258,9150575971236087799928),(260,100063612108854),(261,16175161513),(263,1646761),(266,1085468677078589576),(268,819750800968704103),(269,165),(271,10330847787445714952233),(272,1116998823010574456),(274,552179293008115110560371032160),(280,16107511920),(281,12282306708),(282,9445813958307618996327),(284,299612924825183629035866103813),(286,120960776216724),(287,11007074348),(288,2854823457162870435656277834316665657589006432),(290,127558181560484),(291,105563317854232),(294,2535581006340987691637493727600681),(295,37782141889192402234900505),(296,111225787599524400567001129),(297,132506923630788),(300,584378729834503880285938278503),(301,1085498366979194976),(304,16174620716),(305,1351724),(306,12953542825),(309,864784047388590108),(310,1900761),(312,1974473),(313,477431043625361412),(314,16711753876),(315,140750441898167),(320,136902151200932),(321,12953510036),(322,14831845404),(325,106115691372688),(326,12282175532),(327,15772188716),(328,37783101291024319775170601),(329,106115691053182),(334,6003848280394318659732448968122391),(337,1157494381520748640),(338,127557912952996),(341,6715173355711907029033),(343,140754199961696),(345,111225344855152481691607057),(349,8053981251),(350,11806208965891655467037),(351,15570903203),(355,15839035541),(356,402940849268354554677432915511604737736729),(357,1384613),(358,15705284704),(362,1116998822742098040),(364,1327253),(366,16711745608),(375,37783101264007119117721625),(376,12953354393),(377,1396176911742722095),(382,633883637795502617564223422616),(385,1900677),(386,6789226070776595603479),(390,27252277488727866893559513469757653037),(391,1121479878555467816),(392,8855337975371818467431),(393,106115154215044),(394,12953509916),(396,4706014259680241662268149599502485),(397,109959283679257),(406,14020520860263633387585),(407,16711688345),(409,2292179711394543252270929460699161),(412,8053424152),(418,869294791694139420),(422,1080973868778971177),(429,1873554626503557158),(430,136902150701152),(431,12685107228),(432,3247018808627530489881),(433,74960780054225076477042713),(434,12953559068),(436,16175177848),(440,83570937692184),(441,74957828498595596609069081),(442,1116958681976741911),(452,11843372707403534802973),(454,2292187139034779041122569016295430),(455,109959216758856),(458,12349415572),(459,732891939128613180793608806417),(461,106115154387097),(463,106115691372670),(464,106115691307134),(467,105015911309438),(469,8321974316),(470,9445602261083962196008),(471,11806353092075317469213),(473,911184319374480227582974754861),(485,106390158035981836828803097),(488,92917055037512),(489,1612345848116043814),(494,141303955857534),(497,102815344263196),(504,990910678767517844),(509,13208377722364784074822),(512,179226167279687),(515,38387564223371075929030704),(520,96720264184121595426742297),(523,65289410742128094764662880),(533,141303418986622),(545,614090799462380971536492634137),(547,132507192090750),(551,5679443621753236315451568800661529),(552,10201538584),(558,360476),(561,96718677764131256136867865),(563,783718705347731559),(565,163424709612943488351884935172),(567,837769594571071551),(568,13208377720163478659113),(581,141303955308640),(583,141300197212256),(584,122606217838688),(589,1153052361390276734),(591,140753461821566),(592,1080956273908129837),(593,140752388079742),(594,140753462083710),(599,309519165813086324480763338793),(619,14564270176),(620,16711884896),(621,14563876960),(626,1157561459783229537),(628,74961518284327128849875041),(632,4605275404586956897818093586539737896068857881),(640,106115624263846),(641,14832738400),(647,1085497268340342910),(656,13208413748961638686758),(674,1783450743219552262),(678,14020088508100255383581),(706,102258943959085),(761,11806488226453558517792),(778,37783101264017565820493849),(783,153826074712310752356334116195437035700228),(794,900812292571865191),(811,14020088508101261893661),(812,1765436344710070278),(815,1080994218402095149),(816,124828380101279584583606342),(820,14020088508101597700156),(821,633885753526385422555801624713),(842,12617678892),(844,11585127268431583174698),(861,141303418986592),(863,96718677692073662367473689),(865,89464311009554755215458329),(869,14499438098204019703812),(873,262472306053458114634186244126),(875,403600492662010000414735384580),(877,1841997538375368710),(882,3547417),(883,99139296414992465398530115),(885,11806488200064876650521),(889,89464311009550906924777497),(896,3481959),(900,3252503),(903,3449113),(906,84628386370159656615223316),(910,3416349),(913,3481969),(915,3514697),(916,3514711),(917,102815679807532),(921,3449129),(924,3547433),(935,3547447),(938,3547451),(950,3252549),(956,3449161),(969,3383639),(985,3514721),(995,1693419985244069913),(998,10872717436),(1013,109961364316249),(1020,37782916796574630708518941),(1031,109959485268057),(1040,1523770),(1043,38388006967746290587639849),(1054,14610114065644726198278),(1056,106115154346132),(1058,163421989087109479419942584324),(1071,262470491963644302907209203716),(1072,15237406969484752117785),(1076,3300651863962746514136990435403236947538280452),(1097,7379517376978602893321),(1101,2150158270166174178968100162125830),(1113,106115489931412),(1117,812122821726034709945124069384),(1121,57430765657768960929833112),(1123,33249297426088779860983830),(1124,108203546837467420802080809),(1140,128657692524572),(1144,106390084249003342296588320),(1171,11806208965891655442457),(1189,299615645461932303884944121881),(1192,89464975272481545563455496),(1194,12618117938603402911817),(1197,1384601),(1209,136902151168096),(1218,4464575984432985718806),(1225,14020088508101597437981),(1227,106389051204313617468227613),(1229,106114550341728),(1239,3547457),(1240,11806208975237772714009),(1241,255037713387343281610289389593),(1242,3800322045599231090729),(1245,3383607),(1247,16711491732),(1249,3383655),(1255,72844901930778955745706080),(1260,3416445),(1274,136352864641096),(1280,10330901836139807842326),(1284,131957435752551),(1285,1080995318114664551),(1291,1630311),(1292,96718234826097956214775833),(1294,89464680084042320296747013),(1301,3383679),(1319,111225787599528249327460393),(1322,500914421643819640010762882085025894088710),(1325,140754200232119),(1326,4685968426419526008880),(1327,101715094208552),(1347,102258675392541),(1360,36573843362462369485029408),(1362,89464680079549716725309476),(1406,1693419987324706841),(1407,15237474524030059487254),(1412,89464347790447414392070149),(1432,257511175429753319072771342344),(1442,299615645498825792032363225113),(1443,299615645498785259636723654688),(1457,299612924825291730821159657504),(1463,217897094172621145327458762760),(1472,1337626270846468134),(1487,111225344855152483302449200),(1491,96718234970215894344900633),(1497,170434436194342),(1507,13208440776058034790470),(1545,2292179711696442697310855957446664),(1551,38387564200831634429665328),(1575,1153058409375342775),(1577,45943867127314020116799512),(1578,1720444884228038750),(1579,1116958685198360647),(1587,14093884491596093202491),(1594,11806208974139200626713),(1600,1261056276323049479),(1602,11806488200064876781609),(1606,84628054292737532555853841),(1617,10920940892388331905032),(1621,89464347821974261319671843),(1631,11806208974137992618001),(1653,3247018808627060588566),(1672,1058448727910678691),(1674,84628054184646193965113349),(1675,2941239),(1681,1153058408301600951),(1691,299612925157369155694736310301),(1693,3800421132487614578713),(1694,1860043827621445670),(1695,31133086873886977576738838),(1720,36574175403855696256901152),(1725,11806479192865823391789),(1732,812122821726039217393512292360),(1739,12617996333166656479257),(1769,188569935462422),(1792,3800421132487614603289),(1806,84628386370172851560062996),(1816,1067482317055287450),(1819,1157562000948772928),(1823,15237474527328661594185),(1841,309519165960682791220285775897),(1844,684600475647549464),(1847,684603773108674584),(1858,1878069771338743868),(1888,16644489270),(1913,1116958684258836505),(1919,1117002666804453401),(1941,1116985073611890761),(1950,1396146123604926483),(1956,100616321048724),(1962,299612925157436709688140177437),(1979,16644350072),(1987,100615582810233),(1991,12885893184),(1993,11806208974138261184544),(2009,8120967257),(2013,136351791128696),(2019,12282175609),(2048,101713147510824),(2053,103912170799148),(2059,1612349146718330947)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2472781 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x19c40ab8107003d 0x3d4001402d8052 0x90400e8026806b 0x7941688215006a) (w 0xb2c18e802100ea 0x71c35d8671003e 0x66a022c02900e2 0x45c2fc82490566)) (q (w 0x276439186990a9a 0x2044404880d0eaa 0x24841a780850b1a 0x208449a88df1086) (w 0x19c400f8265020e 0xb40148071008a 0xc42016c0ad0006 0x258c00180710032))) (q (q (w 0xe3c10483711c02 0xc01680710ce2 0x19c47bb82f1008b 0x1160148045002a) (w 0x244c414807f10b9 0x21b203fc00300e2 0x208439c82810de6 0x209c32783850fc6)) (q (w 0x163c31085f9055a 0x206001807f03fa 0x204005811f0671 0x114338807f03fa) (w 0x39ba040c003005a 0x270c39c88c90d86 0xab432787d70fc6 0x2040e182630bf2)))) (q (q (q (w 0x1142c7862100fe 0x1fe0018671005a 0x17e415680f311a9 0x1fc46f88cf0016) (w 0x1142c780710ce2 0x209a03fc003005a 0x76411088df02d2 0x1fc00a831f0ce2)) (q (w 0xc014802d008a 0x7cc69d89648053 0x24dc455886f03ca 0xc016c071038e) (w 0x1fe0388936808b 0x21bc040ce0112c9 0xc014807f008a 0x4da022c02911c2))) (q (q (w 0xf40828003043a 0xa44708045015a 0x1f9c5158084807b 0x21bc1328afd11ee) (w 0xc062858b1156 0x226413288e6808b 0x28ac042804500e2 0x21bc18d86790fce)) (q (w 0x162c0148071018a 0xa44708003007a 0x21603880fe808b 0x263204bc029008a) (w 0xa400f8097020e 0x1c406b4045808a 0xa4022821d0006 0xa415580ad008b))))) (q (q (q (q (w 0xf6001803d0c42 0x1c44c680ff0029 0x560148045007a 0xc74038866b1165) (w 0xa41e380d08053 0x10ac168831d042a 0xf6408582e88053 0x8416882150052)) (q (w 0x10ac03882cb063a 0xc338802c8053 0x19c4036807e805b 0x242c586790fde) (w 0xc01680710cee 0x1fa016c67110de 0xb443780030102 0xa4455402d8ce2))) (q (q (w 0x1b94500403d838e 0x2343ce823707b2 0x126c2868491097a 0x11618e82cb091e) (w 0xdb40228619118d 0x39c69d81f306c2 0xc2c5896507fe 0x21bc03887eb1156)) (q (w 0x19c4016807f007a 0x19c40a7402d802a 0x23840018071005a 0x45a016c0370ce2) (w 0x261c49a8e630bf2 0x1c41ee842b10da 0x994410834f002a 0x2ea01ec02d003e)))) (q (q (q (w 0x841658075005a 0x21b449a8131038e 0xd3c01e81d300f2 0x42413288210026) (w 0xb400a8071003e 0xb403883628027 0x3804092403d8006 0xdc4038838f0026)) (q (w 0x1c41888003005a 0xb7449a40458006 0xce2036c02d00e2 0x4c016800b007a) (w 0x163c036847d00b6 0x4c0d284ff008a 0x74c4c640138006 0xf60168015023a))) (q (q (w 0x4c01e80d70005 0xdcc090401380e2 0x5400986430052 0x1c4016893510da) (w 0x36c04f40298006 0xf644cd8297072a 0x127c2488a09011a 0x54247802d0946)) (q (w 0x57201ec003063a 0x542528a0b02ca 0x14404f40458006 0xbe419a81f30486) (w 0x12f43ce874f0eaa 0x5424780450a1a 0x994410831d0596 0x1c4016893507fe)))))) (q (q (q (q (q (w 0xdb414983a10006 0x132c00a8013007a 0x258c0738071126a 0xa40e7802d10da) (w 0xa41b9801e8053 0xb4038886d126a 0x54009835d0006 0x2384177835c8027)) (q (w 0x82446788550016 0x1c400988df068a 0x3eea009c02d002a 0xcbc009802d063e) (w 0x79445540138026 0x1f9c29087c703e6 0x25543cc87930e02 0x1fc43789650a26))) (q (q (w 0x5633884e50006 0x7433680af00c1 0x4b410a8233006a 0xb2c03a81e505a2) (w 0x76009830900e2 0x21bc00e81e31155 0x19c40aa801300fe 0xc03880528053)) (q (w 0x5433880291312 0x1f2004c0710012 0x22c3d5401583be 0x13fc4b180298796) (w 0x21b40bb8071126a 0x2634009800900e6 0x1c416e80098012 0x4c40148e36805b)))) (q (q (q (w 0x6441ab83b502ee 0x69427f80130612 0xd46298370806b 0xc0048677005a) (w 0xd603882dc805b 0xdc44b081770051 0xd400c831509fe 0x93400486770026)) (q (w 0xbc18a84ff006a 0x9dc00f85811042 0x64401681cd189e 0x4c00486770612) (w 0x2433b80848053 0x3d22004c0370052 0x2fc14140299eee 0x258c57f870b01f6))) (q (q (w 0x24d426881770096 0x19c4039805910da 0xc0406e82ed00e2 0x4c0048309073e) (w 0xab4086402d8006 0x4c184819100e2 0x2592017c0030b16 0x7cc0388937130a)) (q (w 0xe7c18080dd0a02 0xc00480130612 0xb6016898d005a 0x17bc1394035806a) (w 0x23c44cb868f0186 0x1eac3fb80fb0316 0x258457f870b0eea 0x64443581770096))))) (q (q (q (q (w 0x641cf830101ba 0xeb418480ab0b02 0xd0c69184c1039a 0xf74058836509fe) (w 0xd40098009005a 0x13fc01a824d0006 0xc2405585810322 0xd941a181cd075a)) (q (w 0x2401683dd0162 0x48c45d40358026 0x21bc23e804b12ca 0x130401a898900fe) (w 0xf740e68d23075a 0xc0406e802d0032 0x4c0048309073e 0x1c44fa402d8006))) (q (q (w 0xd43388066806b 0x1c41cd8039069a 0xd5c27f8009009e 0xc240c8802d00de) (w 0xb419780030026 0x7cc4c2811c8073 0xc2418080dd0a02 0xe7c01c896500fe)) (q (w 0xf600180130012 0x119c50581b702b9 0xf424f82971312 0x25942618aff0eea) (w 0xe6c027803900fe 0x140418080dd005a 0x4c1848009073e 0x315c20340098006)))) (q (q (q (w 0xd34016c2ad0bf2 0x1aec3388059130e 0xc240c882ed00e2 0xc01a80090026) (w 0xf141e380b68073 0x2400980990516 0x1642ca8d3c807b 0xc1ff801305da)) (q (w 0x13e1418012808b 0x1464e788c307b1 0x5fc32e807d007a 0xb840bc815d035a) (w 0x1dd40c583e1009e 0x16541848191008a 0x2404c886d0096 0x874038806512c6))) (q (q (w 0xc00982ed00b2 0x4c18482fc808b 0xc2400a8190809f 0xc2433040158026) (w 0xb5400940538026 0xf432e804e80b7 0xb840ae8015035a 0x1dd40c583e100b6)) (q (w 0x19402281f300a6 0x12c2ca821d00e2 0x264176805910da 0x258c1ff80090026) (w 0x36c42040458006 0x4c022804f833a 0xd433881a50072 0x64401689868073))))))) (q (q (q (q (q (q (w 0xbb402c85950612 0xe2016c0030026 0x19c4436802d1de6 0x240098973006a) (w 0xd61898012805b 0xc04247814101e1 0x240098309073e 0xb601b802d0073)) (q (w 0x1aec009830900a1 0x51c00940458012 0x7cc5c086f280a3 0xf4022829b00a2) (w 0xd417087cd002a 0x2642c8831500ca 0x21bc0098973131a 0x744b283ff1156))) (q (q (w 0xb400489370d76 0x4a00ac00300e2 0xbc49b401d809e 0x12ea017c071005a) (w 0x1d543948335060a 0xffc5e387cb0f92 0x81c0e0824312ca 0x99447b8a870f9a)) (q (w 0x262401788ab0596 0x24dc18d801d002a 0x1c44b98315131a 0x21bc00983090322) (w 0xe4001802d0012 0x4e04d8009806e 0x68200ac009121e 0x364550801d8686)))) (q (q (q (w 0x22ac2c98f550552 0x4123818309a6 0x3d52016c0090006 0xc6416c402f8b26) (w 0x3641f140358466 0x4ec1bd89b1006f 0xe6004824711c2 0x98401c830b0069)) (q (w 0x19e43f387f1135e 0x8400989370b22 0x9c418d86430596 0x2400a8001048e) (w 0x1bac80540358006 0x24123845d0d2a 0x70c49380368073 0x321415488f7045a))) (q (q (w 0x22ac025821f0072 0x1b9439c8013126e 0x18d433c87f1135e 0x9c418d8015006a) (w 0x2400182470002 0x19c460f88f6806b 0x36401b82eb0686 0x8c416580150562)) (q (w 0xc22e80350002 0xec00040398012 0xf600480350077 0xb445580890121) (w 0xe400a803d0026 0x24123800108ba 0xc6c2278936805b 0x1cac47082d900ba))))) (q (q (q (q (w 0x319c2f988f7021e 0x1fc451589af0dca 0x2449180010fce 0x83c18d40398006) (w 0x162c00980390cf2 0x5d400080350462 0xc0168247002a 0x2401d40398012)) (q (w 0xadc04a83aa8077 0xe401d80131156 0xd4123801502ea 0x4e0048003005a) (w 0x6642c981b91541 0xe60048003038e 0x1b6c27584ef00d1 0x11242f587730da6))) (q (q (w 0x3154329864f0802 0x1c8c80b80330ad6 0xdfc4e18a2b0e3a 0x1d743af876306fa) (w 0xf0426a84cd14ba 0x162c1588b47168a 0x5d41a880390c42 0xd40168013002a)) (q (w 0x240018001048e 0x5600480828027 0x782016c44704b5 0xce13180b3051e) (w 0xd605980a30299 0xfc201cc1e909d1 0x94c15f88e904da 0xee06c80b3031e)))) (q (q (q (w 0x3e4c4558233014d 0x65201ec0150776 0xb2c19888ab074e 0x161417582e70386) (w 0x1b9439c803d0686 0x164457e87f1135e 0x2400a86770026 0x745a3403d8006)) (q (w 0x24dc01d89890b16 0x134c0c18671007a 0xc22e80d9002a 0x116136805e8077) (w 0x22aa01dc03b08a1 0x13e00a8d7107a2 0x262402783470755 0x134c0be840b002e))) (q (q (w 0x5e01d80150ce2 0x3042a2870901d9 0x8e417681510202 0x1040258e1d197e) (w 0x248c42384d31156 0x1b943f389c30ce2 0xeec69b827d0e72 0x2bf43f889af02fa)) (q (w 0x2400180150b22 0x5f41dd836d03ee 0x164457e87f1135e 0xec3388017126e) (w 0x1a5200bc003002a 0x98c00b8343047e 0xbe0178002802f 0x50a020c94b0005)))))) (q (q (q (q (q (w 0xe61658039048a 0x113c470900103a9 0xa7c372803905b2 0x2bf469b87f10536) (w 0x19dc49189370b22 0x84107835102fa 0x71c33888ab0416 0x134c00b802f0082)) (q (w 0x114400180150076 0x23842378360802f 0x106c2228184805f 0x1c9c3b68b090316) (w 0x1fc43f7883d0e72 0x211c01e8afd1366 0x5415483ff0b22 0xb2201cc0030096))) (q (q (w 0x1b9439c83b706da 0x22aa01dc003135e 0xffc01782330072 0x19c449b88f712ca) (w 0x22400d87eb0b0a 0x5400b80d908ba 0x79c01740398006 0xe40ba813311c2)) (q (w 0xffc3f58263002a 0xcc338893712ca 0xe9c0c9402f8006 0x54c20d403d8026) (w 0x26bc3938c750316 0x26cc3f887ef056a 0xffc2c88afd1542 0xd1c0018d710096)))) (q (q (q (w 0x22ac06b803d11ee 0x24dc4238965005e 0x5d401987eb0ce2 0xc00a80170072) (w 0x11c0068844802f 0x21c08080fd01d6 0x8043ce86e50e9e 0x39c69d84bb03fe)) (q (w 0xffc423892311c2 0x83c099893712ca 0xe433881750596 0x2d8a006c003002a) (w 0x5d400688ab0b26 0x5401c801706a2 0x19c408880030ce2 0x79c410400d88a2))) (q (q (w 0x83c49a8963049e 0x9ac0ba8059131a 0xce4005821d002a 0x4d200bc009001a) (w 0x45400381e1088e 0x632003c01304c6 0x270c38781b31a2a 0xadc3ae87611662)) (q (w 0x2f400389871432 0x380446f803d1042 0x12c4b183ff0996 0x5d40118033126a) (w 0x58400b845d003e 0xce44218921131a 0xc00680150016 0x285c03b8044800f))))) (q (q (q (q (w 0x2e001800d031e 0xb2c105812d0175 0x31c70e4017801a 0x2dbc38781c50396) (w 0x1afc02587611662 0x5c00f8f2b0552 0x60c003800b126a 0x26340b089211086)) (q (w 0x2e0018015001a 0x365a00bc00d00ed 0x1c8c5278a550a5a 0x1d743b184f50f26) (w 0x7c01186bf0c2a 0x24844218963002e 0x2c4c385f90562 0x3400a898d000e))) (q (q (w 0x17e419940178006 0x26344c3893502c2 0x1c006800b002e 0x32a005c003002a) (w 0x1fe440184750dca 0x17944c680e700c6 0x874165803500b2 0x258c059800b0306)) (q (w 0xc0068015031e 0xc0c78a17008a 0x27644c9898c802f 0x5c4c38ba70ebe) (w 0x1c0058351001a 0x82c05d4017802a 0xbbc22180218042 0x2c003801509fe)))) (q (q (q (w 0x341658017126a 0xc2017c00d131a 0xa740a588690172 0x1ccc3d980a50e2a) (w 0x1d940e281cb0e1e 0x1afc5b78b310ec2 0xaa41a8818309fe 0xc0258015000e)) (q (w 0x7c795898d0063 0x2c00b8935005e 0x2e001800d1242 0x38745b78ca3018d) (w 0x3415d838f0096 0x60c3878c8106a6 0x1afc3b087331612 0x24aa00bc007002a))) (q (q (w 0x13d4296838d1b2e 0x18541288a4f0766 0x1c8c64080170dce 0x1d8c3c9870f0ef2) (w 0x60c35f875d0ec2 0x7c1a680070942 0x9d40068015137e 0xc005801901b2)) (q (w 0x1d843bc80b4802f 0x11f402581830782 0x24dc00e802f8006 0x7c2508017020a) (w 0x3406c8275137e 0x2c00c8015000e 0x72406a82a4802f 0x2a00ec2cb064a)))))))) (q (q (q (q (q (q (q (w 0xe3a019c00300ae 0xaec019834d0062 0x6400384ff0c2a 0x2c00e801f002e) (w 0xc60018015001a 0x9d403582bf05b1 0x32401789368067 0x1c250801706a2)) (q (w 0x3400e801f0032 0x2c0198031002a 0x131c00689628017 0xcc49540178016) (w 0x2c26884c7002e 0xfec00882728017 0x218c1ff8d890292 0x1de4334868f09ea))) (q (q (w 0x1f643ed89c313b2 0xd4c2fc8b9f0fae 0x11f400a80070562 0x21b4019885d0b1a) (w 0xc006800b06e2 0xcc42e886f1cd2 0x2e006800b10da 0x186c0cf84f90dad)) (q (w 0xcb42a6868f1a2a 0x1c3c39180870c9e 0x1d8c4b1802313b2 0x12842fc875f0ec2) (w 0x261c0ba8411003e 0x9c404484d7041e 0x5400383530016 0xc00689211086)))) (q (q (q (w 0x7c16580208023 0x38fa00bc00d130e 0x106401687750a1a 0x3ddc0ae83e103d2) (w 0xffc005800d06d2 0x8c4c380030026 0x24d44b180170096 0x35ea00bc00d0022)) (q (w 0x1c00a88610eba 0x1c3c04386ca8043 0x11c02187610cb2 0xd7c0ba8b6f0782) (w 0x841bc836f1042 0x34ec0c482eb03fe 0x7c02c82cb06ea 0xffc490884306a6))) (q (q (w 0x5400382b112c6 0x4449a80170b1a 0x3a12010c003001a 0x1dd43bb847909e2) (w 0xf8420c802d9826 0xd4c142826d0966 0x5415883ff1242 0x12c2c680070bf2)) (q (w 0x5c321821d011e 0x24d400589630042 0xc009800d0022 0x11c40ac8844805f) (w 0x39407081c50396 0x2dbc59887cb0fc6 0x237c01781750076 0xd4c010804b1c02))))) (q (q (q (q (w 0x258c1ff89211086 0x1c2fc80150562 0x4449a80170b1a 0x187a010c003001a) (w 0x193c27c80e50086 0x3f404380cd0206 0x1c3c391854d0cae 0x1d7c3b0876313b2)) (q (w 0x3640d881750782 0x163401080bf02f2 0x258c00b82b10bf2 0x210c4908011126a) (w 0x1c00a8353001a 0xb40c540118006 0x233c44988d5119a 0x12cc41083e10522))) (q (q (w 0x741a982850036 0x1364187834d0552 0xabc18885f9002a 0x6400580130916) (w 0xc00380110066 0x7a40c0812a802f 0x6840b181a702de 0x1d7c4ec832d0966)) (q (w 0x74187801708c6 0x17e400a84d90d06 0x4c24582af0622 0x4401980190016) (w 0x5e0048003000e 0x224c311891308d5 0x40c646864f0096 0x1c3c3918d1501fa)))) (q (q (q (w 0x5d423187610ec6 0x2fc16c80d90362 0xd3418885f9002e 0xcc00e82af0552) (w 0x4400c848b061e 0x2c00380150026 0x27641ad40118006 0x163c2fc84b3065a)) (q (w 0x217443183ff03fa 0x122c15788550066 0x541b8830f000e 0x34436800b09b2) (w 0x7a200bc0030026 0x5c0b181a70302 0x136434181d30436 0xabc42a89b51042))) (q (q (w 0x122c00a830f000e 0x4c005800d10da 0x2e0400140178006 0x3c0748cea8037) (w 0x5c16c81b10036 0x624431804907fe 0xabc42e885503fa 0xc3c01982b10b1e)) (q (w 0x204c43683710916 0x34009801110b6 0x1c00a83530016 0x13cc1c440118006) (w 0x83c11e89870822 0x132c49a82710112 0x1304003800d12c6 0x7600580150022)))))) (q (q (q (q (q (w 0x8646784cb11a9 0x193c27c88290375 0x2c243798cab005b 0x37c1e9854d0cae) (w 0x270c4ec87330e46 0x1d7c3b087631376 0x208407184110eba 0x17e401089b503fa)) (q (w 0x6bc154834d0622 0x122c187803314b6 0x2c009801d0032 0x44260800706a6) (w 0x3bfa00ec003002a 0xbe006898704e2 0x217c01f80e101f1 0x193c23a861b0852))) (q (q (w 0x160450b8a1d149e 0x83c15f801f12c6 0x6c405f84c10166 0x34490884305b2) (w 0x1c8c3b087330e1e 0x13e42fc854d0ec6 0xf043af89d90cae 0x541a982b102ea)) (q (w 0x364008802f000e 0x3477f8003003a 0x1bcc016401f8022 0xf4c2a68657143a) (w 0x2764399872301be 0x1d843b189bb1386 0x118c0fe875d0ebe 0xd3418880210bf2)))) (q (q (q (w 0xc3c0198a5b0552 0x6c400f80190916 0x4c00e82d901b2 0x1c00a83530016) (w 0x7600180110982 0x12fc28680ef0469 0xe5c16380e91ba6 0x218c1ff801b001e)) (q (w 0xb7c0d881fd0312 0xb641a6885d10aa 0xcc52d86870562 0x5c00c848b061e) (w 0x216c409886d06e2 0xd4c00884c1003a 0x1c00680150026 0x2632003c0030016))) (q (q (w 0x53a006c007001a 0xc3c26c803314b6 0x4c003800d0916 0x9a003c0030016) (w 0xe52005c0070646 0x1c06988a914be 0x20847bb8036801b 0x514486800d136a)) (q (w 0x4600480070006 0x265a009c029000d 0x3cf44b1889b0986 0x9a40f88139126a) (w 0x261c2f285ef0c02 0x1ecc4c98063044e 0x26ec38e89d90e66 0x1d743af87610eca))))) (q (q (q (q (w 0x441d784ff02fa 0xaa400988df03fa 0x24840b0800d0046 0x19c448681451086) (w 0x24003800301a6 0x5e0d48006802b 0x6600384df0479 0xc3200dc00b1155)) (q (w 0x34c0d083430436 0x5c00a890f08ba 0x26340048003000e 0x238200ec017002a) (w 0x34c14681fb0252 0xc00b8015131a 0x3ecc7aa401f800e 0x744878593003e))) (q (q (w 0xc00b8015131a 0x5c00a801b0012 0x1200ac00701a6 0x64101808f03b6) (w 0xc00a84db002e 0x2c067401b800e 0x2382005c00701a6 0x345c290401d8232)) (q (w 0x3b0441081fd004a 0x34c00b828d03f6 0x3a200fc0070006 0xbcc1cb8cab001e) (w 0x14843e5874f0e72 0x164c02681fd1a7e 0x3e00182a90992 0x7c0078f8711c1)))) (q (q (q (w 0x2624138893712ca 0x19c448788471246 0x24003800b01a6 0x7e4ad8006801f) (w 0xb32010c0091f1d 0x98c00d808f0346 0x34c00a801703d6 0x1c00f800f0c86)) (q (w 0x2ecc089401b8006 0xfc01b82bd02ce 0x2a944a888f70386 0x5426d81fd0142) (w 0x2c15b801b01a6 0x26ec0108671001e 0x1fc439c89af0fce 0x34c00e8003000e))) (q (q (w 0x1a00ec0070ce2 0x105c03d40219f8e 0x6c26d80550056 0x5400c85030166) (w 0xc00380d3142e 0x24c09e8e308037 0x966888219052a 0x574166801b000a)) (q (w 0x5406980b30032 0x2844108037003e 0x2c00b80211d82 0x203a005c0070006) (w 0x742c586790ce2 0x2a007c003001e 0x12ca005c00f0436 0x5426d81e90cbe))))))) (q (q (q (w 0x95c112400f800e 0x143c12c849f094a 0x57410281e9088e 0x4c26d8f7703de) (w 0xda400082a3003e 0x34c0058017130e 0x1c0018009002a 0x11d402a84288003)) (q (w 0x129c18184af011e 0x136c102800509e6 0x51400f8161002a 0x4321800d0046) (w 0x5c005890d131a 0x240018007142e 0x57412c81e8800b 0x3400082911042))) (q (q (w 0x4c46f898d121a 0x5c7bb80d3003e 0x1c00180050016 0x9400740158012) (w 0x5147bb8005002a 0xa4441080110c86 0x2634486800d0002 0x34c00f801311be)) (w 0x1c001800b002e 0x12 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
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
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h28 h58 h64 h73 h90 h105 h107 h109 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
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
  have good : Claims4 f s2472781 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3878,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z935,Z1787,Z2773⟩,⟨⟨(R u7 Z315 7),(R Z3972 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1141 7),Z2030,Z3098⟩,⟨⟨(R Z571 u28 28),Z4069,(R Z571 u28 28),(R Z571 u28 28)⟩,(R (R Z1390 u89 89) u123 123),Z2349,Z3410⟩,⟨⟨Z776,Z4159,Z776,Z776⟩,Z1564,Z2647,Z3661⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3908,(R u65 Z65 65),(R u65 Z65 65)⟩,Z977,Z1856,Z2811⟩,⟨⟨(R u7 Z341 7),Z3992,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1186,(R u106 (R u105 Z2144 105) 106),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z609,Z4097,Z609,Z609⟩,(R u90 Z1433 90),Z2408,Z3458⟩,⟨Z801,Z1588,Z2663,Z3735⟩⟩,⟨⟨⟨Z155,Z3932,Z155,Z155⟩,Z1022,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z2858⟩,⟨⟨Z441,Z4013,Z441,Z441⟩,Z1212,Z2223,(R Z3312 u126 126)⟩,⟨⟨Z694,Z4119,Z694,Z694⟩,(R (R Z1499 u89 89) u125 125),Z2475,Z3528⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z1632 u28 28) u64 64),Z2686,Z3784⟩⟩,⟨⟨⟨Z189,Z3950,Z189,Z189⟩,(R Z1075 u69 69),Z1957,Z2900⟩,⟨⟨Z497,(R Z4048 u126 126),Z497,Z497⟩,(R u90 Z1331 90),(R u106 Z2265 106),Z3335⟩,⟨⟨(R u71 Z745 71),(R Z4143 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1534,(R (R Z2592 u113 113) u122 122),Z3616⟩,⟨Z903,Z1712,(R u101 Z2742 101),Z3831⟩⟩⟩,⟨⟨⟨⟨Z35,Z3882,Z35,Z35⟩,Z947,(R (R Z1817 u97 97) u107 107),Z2791⟩,⟨⟨(R u71 Z320 71),Z3976,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1161 71),Z2035,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z579,Z4074,Z579,Z579⟩,(R u90 Z1421 90),(R u106 Z2373 106),Z3425⟩,⟨⟨Z782,(R Z4163 u126 126),Z782,Z782⟩,Z1569,Z2651,Z3670⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3915,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z994 u28 28),Z1866,Z2824⟩,⟨⟨(R u71 Z362 71),Z3996,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1193,(R u106 (R u105 Z2150 105) 106),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z4104,(R (R (R Z651 u69 69) u73 73) u109 109),(R (R (R Z651 u69 69) u73 73) u109 109)⟩,Z1437,Z2435,Z3479⟩,⟨Z805,Z1594,Z2667,Z3757⟩⟩,⟨⟨⟨Z160,(R Z3936 u126 126),Z160,Z160⟩,Z1032,(R u37 Z1908 37),Z2871⟩,⟨⟨Z477,Z4034,Z477,Z477⟩,Z1220,Z2231,Z3318⟩,⟨⟨(R u7 Z707 7),Z4123,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1504,Z2484,Z3575⟩,⟨Z871,Z1636,Z2690,Z3791⟩⟩,⟨⟨⟨Z261,Z3955,Z261,Z261⟩,Z1095,(R u37 (R u7 Z1973 7) 37),Z2908⟩,⟨⟨Z509,Z4055,Z509,Z509⟩,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R Z2274 u107 107),Z3359⟩,⟨⟨Z759,Z4147,Z759,Z759⟩,(R u90 Z1543 90),Z2604,Z3620⟩,⟨(R u90 Z907 90),(R Z1737 u42 42),Z2755,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3886,(R u1 Z39 1),(R u1 Z39 1)⟩,Z958,Z1831,(R Z2801 u126 126)⟩,⟨⟨(R u71 Z328 71),Z3980,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1169 71),Z2053,Z3211⟩,⟨⟨Z593,Z4078,Z593,Z593⟩,Z1425,Z2385,Z3436⟩,⟨⟨Z790,(R Z4167 u126 126),Z790,Z790⟩,Z1578,Z2655,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3924 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z998,Z1870,Z2834⟩,⟨⟨(R u71 Z368 71),Z4001,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1197,(R u106 Z2158 106),Z3298⟩,⟨⟨Z665,Z4109,Z665,Z665⟩,Z1445,Z2448,Z3509⟩,⟨Z811,Z1600,Z2677,Z3761⟩⟩,⟨⟨⟨Z179,Z3940,Z179,Z179⟩,Z1054,(R u101 Z1932 101),(R Z2883 u64 64)⟩,⟨⟨(R u106 Z481 106),Z4039,(R u106 Z481 106),(R u106 Z481 106)⟩,Z1226,Z2241,Z3323⟩,⟨⟨(R u7 Z722 7),Z4127,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1514,Z2541,Z3589⟩,⟨(R Z889 u26 26),Z1648,Z2696,Z3820⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3959,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1102,(R u101 (R u71 Z1999 71) 101),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R (R Z541 u73 73) u107 107),Z4060,(R (R Z541 u73 73) u107 107),(R (R Z541 u73 73) u107 107)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z2299 u41 41) u61 61),Z3380⟩,⟨⟨Z768,(R Z4151 u126 126),Z768,Z768⟩,Z1555,(R Z2619 u59 59),Z3645⟩,⟨Z913,(R u106 Z1753 106),Z2764,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3900,(R u1 Z43 1),(R u1 Z43 1)⟩,Z968,Z1842,Z2806⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3987,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1175 71),Z2057,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z597,Z4089,Z597,Z597⟩,Z1429,Z2394,Z3445⟩,⟨Z796,Z1583,Z2659,Z3721⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3928,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1018,(R u37 (R Z1888 u5 5) 37),Z2843⟩,⟨⟨(R u1 Z389 1),(R Z4009 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1201,(R (R Z2193 u41 41) u59 59),Z3308⟩,⟨⟨Z678,Z4113,Z678,Z678⟩,(R (R Z1472 u25 25) u61 61),(R Z2460 u64 64),Z3515⟩,⟨(R (R Z833 u25 25) u49 49),(R (R Z1628 u28 28) u64 64),Z2682,Z3776⟩⟩,⟨⟨⟨Z184,Z3945,Z184,Z184⟩,Z1067,(R u101 Z1937 101),Z2887⟩,⟨⟨(R u106 (R u90 Z485 90) 106),Z4044,(R u106 (R u90 Z485 90) 106),(R u106 (R u90 Z485 90) 106)⟩,Z1231,(R u106 Z2261 106),Z3328⟩,⟨⟨(R u71 Z736 71),Z4131,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u90 Z1527 90),(R (R Z2588 u113 113) u122 122),Z3612⟩,⟨(R u90 Z895 90),Z1657,(R u37 Z2716 37),Z3827⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3964,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1128,Z2023,(R (R (R Z3077 u28 28) u59 59) u64 64)⟩,⟨⟨(R Z567 u28 28),Z4064,(R Z567 u28 28),(R Z567 u28 28)⟩,(R (R Z1367 u25 25) u59 59),Z2339,Z3386⟩,⟨⟨Z772,Z4155,Z772,Z772⟩,Z1559,(R Z2643 u113 113),Z3654⟩,⟨Z922,(R u106 Z1758 106),Z2768,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R u65 Z19 65),(R u65 Z19 65)⟩,Z940,Z1788,Z2780⟩,⟨⟨(R u7 Z316 7),Z3973,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1145 7),Z2031,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z572 u28 28),(R Z4071 u107 107),(R Z572 u28 28),(R Z572 u28 28)⟩,(R (R Z1391 u89 89) u123 123),(R u106 Z2366 106),Z3412⟩,⟨⟨Z777,(R Z4160 u126 126),Z777,Z777⟩,Z1565,Z2648,Z3663⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3909,(R u65 Z67 65),(R u65 Z67 65)⟩,Z980,Z1860,Z2813⟩,⟨⟨(R u7 Z343 7),Z3993,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1187,(R u106 (R u105 Z2145 105) 106),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R Z621 u5 5),(R Z4099 u126 126),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u90 Z1434 90),Z2418,Z3463⟩,⟨Z802,Z1589,Z2664,Z3752⟩⟩,⟨⟨⟨Z156,Z3933,Z156,Z156⟩,Z1023,Z1905,Z2859⟩,⟨⟨Z451,Z4014,Z451,Z451⟩,Z1213,Z2228,(R Z3314 u126 126)⟩,⟨⟨Z700,Z4120,Z700,Z700⟩,Z1500,Z2481,Z3534⟩,⟨Z864,Z1633,Z2687,Z3786⟩⟩,⟨⟨⟨Z190,(R Z3952 u107 107),Z190,Z190⟩,Z1076,Z1958,Z2903⟩,⟨⟨Z499,Z4049,Z499,Z499⟩,(R u90 (R Z1335 u89 89) 90),Z2266,Z3337⟩,⟨⟨(R u71 Z746 71),(R Z4144 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u90 Z1537 90),(R Z2593 u122 122),Z3617⟩,⟨(R u90 Z904 90),Z1724,(R (R Z2748 u113 113) u125 125),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3883,(R u1 Z36 1),(R u1 Z36 1)⟩,Z948,Z1818,Z2792⟩,⟨⟨(R u71 Z321 71),Z3977,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1163 71),Z2048,(R Z3103 u123 123)⟩,⟨⟨Z583,Z4075,Z583,Z583⟩,(R u90 Z1422 90),(R (R Z2379 u109 109) u126 126),Z3432⟩,⟨⟨Z785,Z4164,Z785,Z785⟩,Z1571,Z2652,Z3675⟩⟩,⟨⟨⟨Z87,Z3916,Z87,Z87⟩,(R Z995 u28 28),Z1867,Z2829⟩,⟨⟨(R u71 Z365 71),(R Z3997 u126 126),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1194,(R u106 (R u105 Z2152 105) 106),Z3295⟩,⟨⟨Z652,(R Z4106 u107 107),Z652,Z652⟩,Z1438,Z2436,Z3488⟩,⟨Z806,Z1595,Z2674,Z3758⟩⟩,⟨⟨⟨Z161,Z3937,Z161,Z161⟩,(R Z1046 u5 5),(R u37 Z1909 37),Z2872⟩,⟨⟨(R u90 Z478 90),Z4035,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1222,Z2232,Z3319⟩,⟨⟨(R u7 Z710 7),Z4124,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1508,Z2485,Z3577⟩,⟨Z876,Z1637,Z2691,Z3792⟩⟩,⟨⟨⟨Z264,Z3956,Z264,Z264⟩,Z1098,(R u37 (R u7 Z1974 7) 37),Z2909⟩,⟨⟨Z512,(R Z4057 u107 107),Z512,Z512⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),(R u37 Z2278 37),Z3372⟩,⟨⟨Z762,Z4148,Z762,Z762⟩,(R Z1550 u126 126),(R (R Z2615 u49 49) u59 59),Z3632⟩,⟨(R u90 Z908 90),(R u106 Z1749 106),Z2757,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3895,(R u1 Z40 1),(R u1 Z40 1)⟩,Z961,Z1836,(R Z2803 u126 126)⟩,⟨⟨(R u71 Z330 71),Z3982,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1171 71),Z2054,Z3231⟩,⟨⟨Z594,Z4079,Z594,Z594⟩,Z1426,Z2388,Z3437⟩,⟨Z791,Z1580,Z2656,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3925,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z999,(R u37 Z1873 37),Z2837⟩,⟨⟨(R u71 Z369 71),Z4002,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1198,(R (R u106 Z2169 106) u122 122),Z3299⟩,⟨⟨Z670,Z4110,Z670,Z670⟩,Z1447,(R Z2456 u64 64),Z3510⟩,⟨(R u1 Z814 1),Z1603,Z2678,Z3762⟩⟩,⟨⟨⟨Z181,Z3941,Z181,Z181⟩,Z1056,(R u101 Z1933 101),(R Z2884 u64 64)⟩,⟨⟨(R u106 (R u90 Z482 90) 106),Z4040,(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,Z1227,Z2242,Z3324⟩,⟨⟨(R u7 Z723 7),(R Z4128 u126 126),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1515,(R Z2564 u49 49),Z3591⟩,⟨Z891,Z1653,Z2698,Z3823⟩⟩,⟨⟨⟨Z284,Z3960,Z284,Z284⟩,Z1103,(R u101 (R u71 Z2000 71) 101),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R (R Z545 u73 73) u107 107),Z4061,(R (R Z545 u73 73) u107 107),(R (R Z545 u73 73) u107 107)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2329,Z3382⟩,⟨⟨Z769,Z4152,Z769,Z769⟩,Z1556,Z2627,Z3651⟩,⟨Z917,Z1754,Z2765,Z3866⟩⟩⟩,⟨⟨⟨⟨Z61,Z3902,Z61,Z61⟩,Z969,Z1843,Z2807⟩,⟨⟨Z334,Z3988,Z334,Z334⟩,Z1182,Z2059,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z598,Z4091,Z598,Z598⟩,Z1430,Z2401,Z3449⟩,⟨Z797,Z1584,Z2660,Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3929,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1019,(R u101 Z1889 101),Z2850⟩,⟨⟨(R u1 Z392 1),Z4010,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1202,(R (R Z2194 u41 41) u59 59),Z3309⟩,⟨⟨Z686,(R Z4116 u107 107),Z686,Z686⟩,(R (R Z1495 u89 89) u125 125),(R Z2461 u64 64),Z3517⟩,⟨(R u65 Z840 65),(R (R Z1629 u28 28) u64 64),Z2683,Z3778⟩⟩,⟨⟨⟨Z185,Z3946,Z185,Z185⟩,(R Z1070 u69 69),(R u101 Z1938 101),Z2892⟩,⟨⟨(R u106 (R u90 Z486 90) 106),Z4045,(R u106 (R u90 Z486 90) 106),(R u106 (R u90 Z486 90) 106)⟩,(R u90 Z1325 90),(R u106 Z2262 106),Z3330⟩,⟨⟨(R u71 Z739 71),(R Z4140 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1529,(R (R Z2589 u113 113) u122 122),Z3613⟩,⟨Z897,Z1658,(R (R Z2722 u49 49) u61 61),Z3828⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3965,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u7 Z1135 7),Z2025,Z3095⟩,⟨⟨Z568,Z4065,Z568,Z568⟩,Z1372,Z2343,Z3388⟩,⟨⟨Z773,(R Z4156 u126 126),Z773,Z773⟩,Z1560,(R (R Z2644 u113 113) u123 123),Z3656⟩,⟨Z924,(R Z1761 u97 97),Z2769,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3880,(R u65 Z26 65),(R u65 Z26 65)⟩,Z943,(R (R Z1813 u97 97) u107 107),Z2783⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3974,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1148 7),Z2033,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z576,Z4072,Z576,Z576⟩,(R Z1392 u123 123),(R u106 Z2368 106),Z3417⟩,⟨⟨Z778,Z4161,Z778,Z778⟩,Z1566,Z2649,Z3665⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3910,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z991 u28 28),Z1864,Z2815⟩,⟨⟨Z360,Z3994,Z360,Z360⟩,Z1189,(R u106 (R u105 Z2147 105) 106),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z628,Z4101,Z628,Z628⟩,(R u90 Z1435 90),(R (R Z2430 u107 107) u109 109),Z3469⟩,⟨Z803,Z1590,Z2665,Z3754⟩⟩,⟨⟨⟨Z158,Z3934,Z158,Z158⟩,Z1025,(R u37 Z1906 37),Z2862⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R Z4015 u126 126),(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,Z1217,Z2229,(R Z3316 u126 126)⟩,⟨⟨Z701,Z4121,Z701,Z701⟩,Z1502,Z2482,Z3572⟩,⟨Z865,Z1634,Z2688,Z3787⟩⟩,⟨⟨⟨Z191,Z3953,Z191,Z191⟩,Z1080,(R u37 (R u7 Z1962 7) 37),Z2906⟩,⟨⟨Z500,Z4050,Z500,Z500⟩,(R (R u90 (R Z1336 u89 89) 90) u122 122),Z2268,Z3339⟩,⟨⟨(R u71 Z748 71),(R (R Z4145 u107 107) u126 126),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u90 Z1538 90),Z2594,Z3618⟩,⟨(R u90 Z905 90),Z1728,Z2753,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3884,(R u1 Z37 1),(R u1 Z37 1)⟩,Z952,Z1819,Z2795⟩,⟨⟨(R u71 Z322 71),(R Z3978 u126 126),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1165 71),Z2049,(R Z3104 u122 122)⟩,⟨⟨Z584,Z4076,Z584,Z584⟩,(R u90 Z1423 90),Z2382,Z3433⟩,⟨⟨Z787,(R Z4165 u126 126),Z787,Z787⟩,Z1572,Z2653,Z3689⟩⟩,⟨⟨⟨Z88,Z3920,Z88,Z88⟩,(R Z996 u28 28),Z1868,Z2830⟩,⟨⟨(R u71 Z366 71),Z3998,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1195,(R u106 Z2154 106),Z3296⟩,⟨⟨Z653,Z4107,Z653,Z653⟩,Z1439,Z2437,Z3501⟩,⟨Z808,Z1597,Z2675,Z3759⟩⟩,⟨⟨⟨Z163,Z3938,Z163,Z163⟩,(R Z1049 u5 5),(R u37 Z1912 37),(R Z2880 u64 64)⟩,⟨⟨(R u106 Z479 106),Z4036,(R u106 Z479 106),(R u106 Z479 106)⟩,Z1224,Z2233,Z3321⟩,⟨⟨(R u7 Z713 7),Z4125,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1509,Z2486,Z3578⟩,⟨Z877,Z1643,Z2693,Z3801⟩⟩,⟨⟨⟨Z267,Z3957,Z267,Z267⟩,Z1100,(R u101 (R u71 Z1988 71) 101),Z2910⟩,⟨⟨Z519,Z4058,Z519,Z519⟩,Z1341,(R u37 Z2285 37),Z3373⟩,⟨⟨Z764,Z4149,Z764,Z764⟩,Z1553,(R (R Z2616 u49 49) u59 59),Z3635⟩,⟨Z909,Z1750,Z2760,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3896,(R u1 Z41 1),(R u1 Z41 1)⟩,Z964,Z1839,(R Z2804 u126 126)⟩,⟨⟨(R u71 Z331 71),Z3983,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1172 71),Z2055,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z595,Z4082,Z595,Z595⟩,Z1427,Z2389,Z3439⟩,⟨Z794,Z1581,Z2657,Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3926,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1000,(R u37 Z1879 37),Z2839⟩,⟨⟨(R u71 Z370 71),Z4005,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1199,Z2188,Z3300⟩,⟨⟨Z675,Z4111,Z675,Z675⟩,(R (R Z1469 u25 25) u61 61),Z2457,Z3512⟩,⟨(R u1 Z817 1),Z1606,Z2679,Z3763⟩⟩,⟨⟨⟨Z182,Z3943,Z182,Z182⟩,Z1058,(R u101 Z1934 101),(R Z2885 u64 64)⟩,⟨⟨(R u90 Z483 90),(R Z4042 u107 107),(R u90 Z483 90),(R u90 Z483 90)⟩,Z1228,Z2243,Z3325⟩,⟨⟨Z728,(R Z4129 u126 126),Z728,Z728⟩,Z1516,Z2579,Z3596⟩,⟨(R u90 Z892 90),Z1654,Z2700,Z3824⟩⟩,⟨⟨⟨Z290,Z3961,Z290,Z290⟩,Z1123,Z2011,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z546,Z4062,Z546,Z546⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2332,Z3384⟩,⟨⟨Z770,Z4153,Z770,Z770⟩,Z1557,(R (R Z2641 u113 113) u123 123),Z3652⟩,⟨Z919,(R u106 Z1755 106),Z2766,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3905,(R u65 Z63 65),(R u65 Z63 65)⟩,Z970,Z1844,Z2808⟩,⟨⟨(R u7 Z335 7),Z3989,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1183,Z2060,Z3246⟩,⟨⟨Z602,Z4093,Z602,Z602⟩,(R u90 Z1431 90),Z2404,Z3452⟩,⟨Z798,Z1585,Z2661,Z3724⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3930,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1020,(R u101 Z1892 101),Z2855⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z4011,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,Z1209,(R Z2195 u59 59),Z3310⟩,⟨⟨Z690,(R Z4117 u107 107),Z690,Z690⟩,(R (R Z1496 u89 89) u125 125),Z2464,Z3524⟩,⟨(R u65 Z843 65),(R Z1630 u64 64),Z2684,Z3780⟩⟩,⟨⟨⟨Z187,Z3948,Z187,Z187⟩,(R Z1072 u69 69),(R u101 Z1939 101),Z2898⟩,⟨⟨Z493,Z4046,Z493,Z493⟩,(R u90 Z1326 90),(R u106 Z2263 106),Z3331⟩,⟨⟨(R u71 Z740 71),(R Z4141 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u90 Z1531 90),(R Z2590 u113 113),Z3614⟩,⟨(R u90 Z899 90),(R u37 (R u1 Z1666 1) 37),(R u101 Z2729 101),Z3829⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3968,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u7 Z1137 7),Z2028,Z3096⟩,⟨⟨(R Z569 u28 28),Z4067,(R Z569 u28 28),(R Z569 u28 28)⟩,(R Z1388 u89 89),Z2344,Z3390⟩,⟨⟨Z774,Z4157,Z774,Z774⟩,Z1562,(R Z2645 u123 123),Z3658⟩,⟨Z926,Z1765,Z2771,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3881,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z945,(R Z1814 u97 97),Z2786⟩,⟨⟨(R u71 Z319 71),Z3975,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1149 7),Z2034,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z577,Z4073,Z577,Z577⟩,(R (R Z1393 u89 89) u123 123),Z2370,Z3424⟩,⟨⟨Z780,Z4162,Z780,Z780⟩,Z1568,Z2650,Z3666⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3913,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z992 u28 28),Z1865,Z2817⟩,⟨⟨(R u71 Z361 71),Z3995,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1191,(R u106 (R u105 Z2148 105) 106),(R Z3262 u123 123)⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z4103,(R (R (R Z647 u69 69) u73 73) u109 109),(R (R (R Z647 u69 69) u73 73) u109 109)⟩,(R u90 Z1436 90),(R (R Z2434 u107 107) u109 109),Z3477⟩,⟨Z804,Z1592,Z2666,Z3756⟩⟩,⟨⟨⟨Z159,(R Z3935 u126 126),Z159,Z159⟩,Z1028,(R u37 Z1907 37),Z2863⟩,⟨⟨(R (R Z465 u26 26) u42 42),Z4016,(R (R Z465 u26 26) u42 42),(R (R Z465 u26 26) u42 42)⟩,Z1219,Z2230,Z3317⟩,⟨⟨Z704,Z4122,Z704,Z704⟩,Z1503,Z2483,Z3574⟩,⟨Z868,Z1635,Z2689,Z3789⟩⟩,⟨⟨⟨Z192,Z3954,Z192,Z192⟩,Z1089,(R u37 (R u7 Z1971 7) 37),Z2907⟩,⟨⟨Z503,Z4053,Z503,Z503⟩,(R (R u90 (R Z1337 u89 89) 90) u122 122),Z2269,Z3341⟩,⟨⟨Z758,(R Z4146 u107 107),Z758,Z758⟩,Z1540,Z2601,Z3619⟩,⟨Z906,(R Z1734 u42 42),Z2754,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3885,(R u1 Z38 1),(R u1 Z38 1)⟩,Z954,Z1825,Z2798⟩,⟨⟨(R u71 Z327 71),Z3979,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1167 71),Z2051,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z591,(R Z4077 u126 126),Z591,Z591⟩,(R u90 Z1424 90),Z2383,Z3434⟩,⟨⟨Z788,Z4166,Z788,Z788⟩,Z1574,Z2654,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3923 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z997,Z1869,Z2833⟩,⟨⟨(R u71 Z367 71),Z4000,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1196,(R u106 Z2156 106),Z3297⟩,⟨⟨Z661,Z4108,Z661,Z661⟩,Z1440,Z2439,Z3508⟩,⟨Z809,Z1598,Z2676,Z3760⟩⟩,⟨⟨⟨Z178,Z3939,Z178,Z178⟩,Z1051,Z1931,(R Z2881 u64 64)⟩,⟨⟨(R u90 Z480 90),Z4038,(R u90 Z480 90),(R u90 Z480 90)⟩,Z1225,Z2240,Z3322⟩,⟨⟨(R u7 Z714 7),Z4126,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1510,Z2487,Z3579⟩,⟨Z880,Z1644,Z2695,Z3805⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z3958 u126 126),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1101,(R u101 (R u71 Z1997 71) 101),Z2911⟩,⟨⟨Z525,Z4059,Z525,Z525⟩,Z1358,(R u37 Z2291 37),Z3375⟩,⟨⟨Z765,Z4150,Z765,Z765⟩,Z1554,(R (R Z2618 u49 49) u59 59),Z3641⟩,⟨(R u90 Z910 90),(R u106 Z1752 106),Z2762,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3898,(R u1 Z42 1),(R u1 Z42 1)⟩,Z966,Z1840,(R Z2805 u126 126)⟩,⟨⟨(R u71 Z332 71),Z3984,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1174 71),Z2056,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z596,(R Z4087 u107 107),Z596,Z596⟩,Z1428,Z2392,Z3443⟩,⟨Z795,Z1582,Z2658,Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3927,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1017,(R u37 Z1880 37),Z2841⟩,⟨⟨Z386,Z4007,Z386,Z386⟩,Z1200,(R (R Z2191 u41 41) u59 59),Z3307⟩,⟨⟨Z676,(R Z4112 u126 126),Z676,Z676⟩,(R (R Z1470 u25 25) u61 61),(R Z2458 u64 64),Z3514⟩,⟨(R u1 Z823 1),(R Z1627 u28 28),Z2681,Z3764⟩⟩,⟨⟨⟨Z183,Z3944,Z183,Z183⟩,Z1062,(R u101 Z1936 101),Z2886⟩,⟨⟨(R u106 Z484 106),Z4043,(R u106 Z484 106),(R u106 Z484 106)⟩,Z1229,(R u106 Z2260 106),Z3327⟩,⟨⟨(R u71 Z733 71),Z4130,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1520,Z2583,Z3610⟩,⟨Z894,Z1655,(R u37 Z2703 37),Z3826⟩⟩,⟨⟨⟨Z293,Z3963,Z293,Z293⟩,Z1124,Z2022,Z3052⟩,⟨⟨Z551,(R Z4063 u126 126),Z551,Z551⟩,(R (R Z1366 u28 28) u59 59),Z2333,Z3385⟩,⟨⟨Z771,Z4154,Z771,Z771⟩,Z1558,(R (R Z2642 u113 113) u123 123),Z3653⟩,⟨Z921,(R u106 Z1756 106),Z2767,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3906,(R u65 Z64 65),(R u65 Z64 65)⟩,Z976,Z1845,Z2810⟩,⟨⟨(R u7 Z339 7),(R Z3991 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1184,Z2061,Z3257⟩,⟨⟨Z605,Z4095,Z605,Z605⟩,(R u90 Z1432 90),Z2406,Z3456⟩,⟨Z799,Z1586,Z2662,Z3733⟩⟩,⟨⟨⟨Z141,Z3931,Z141,Z141⟩,Z1021,(R u101 Z1896 101),Z2856⟩,⟨⟨Z440,Z4012,Z440,Z440⟩,Z1210,(R (R Z2196 u41 41) u59 59),(R Z3311 u126 126)⟩,⟨⟨Z692,Z4118,Z692,Z692⟩,(R (R Z1498 u89 89) u125 125),Z2467,Z3525⟩,⟨(R u65 Z849 65),(R (R Z1631 u28 28) u64 64),Z2685,Z3783⟩⟩,⟨⟨⟨Z188,Z3949,Z188,Z188⟩,(R Z1073 u69 69),(R u101 Z1941 101),Z2899⟩,⟨⟨Z496,Z4047,Z496,Z496⟩,(R u90 Z1328 90),(R u106 Z2264 106),Z3333⟩,⟨⟨(R u71 Z742 71),(R Z4142 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u90 Z1532 90),(R (R Z2591 u113 113) u122 122),Z3615⟩,⟨(R u90 Z901 90),(R u37 (R u1 Z1672 1) 37),(R u101 Z2736 101),Z3830⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3970,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1139 7),Z2029,Z3097⟩,⟨⟨(R Z570 u28 28),Z4068,(R Z570 u28 28),(R Z570 u28 28)⟩,(R (R Z1389 u89 89) u123 123),Z2345,Z3397⟩,⟨⟨Z775,Z4158,Z775,Z775⟩,Z1563,(R (R Z2646 u113 113) u123 123),Z3660⟩,⟨Z932,Z1773,Z2772,Z3877⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
