import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s1453084 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3490145) (lf 286739) (lf 286739)) (lf 24741897609229) (lf 12544200349672429617172) (lf 69826438291503)) (node (node (lf 7674638256168252833928) (lf 138550008840236) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1564839) (lf 51133398294557) (lf 14020102025498287898684)) (node (lf 10604478619) (lf 96718788228421268288241696) (lf 123710025212065) (lf 3449251)) (node (lf 106113677893785) (lf 745549) (lf 132506789388489) (lf 3359035))) (node (node (node (lf 145140366835721) (lf 3441003) (lf 145140366835721) (lf 145140366835721)) (lf 3288719403) (lf 122610110881991) (lf 62129856946225)) (node (lf 117108525703317) (lf 499741) (lf 139103322218715) (lf 115457138711704186634747998)) (node (lf 8117288054694580748428) (lf 46734412161093) (lf 6913024035) (lf 3293455)) (node (lf 2885984291) (lf 6241755149) (lf 1941613) (lf 3260743))) (node (node (node (lf 10537279629) (lf 3506547) (lf 10537279629) (lf 10537279629)) (lf 8781505959783715651750) (lf 48933972287513) (lf 9445818464107210014928)) (node (lf 31337759301653) (lf 139101174472861) (lf 9298167940976811344028) (lf 70927023841377)) (node (lf 10805829787) (lf 1630279) (lf 1062977070777794724) (lf 3326235)) (node (lf 161631296610338) (lf 62128917192781) (lf 68726792233005) (lf 3178833))) (node (node (node (lf 1187857) (lf 3359103) (lf 1187857) (lf 1187857)) (lf 12953460909) (lf 1794139) (lf 8523849851)) (node (lf 119307817394327) (lf 17114341567) (lf 140202833862815) (lf 141304224686273)) (node (lf 53328528777241) (lf 99135754527527676485861384) (lf 130857454854342) (lf 3195179)) (node (lf 127554490237064) (lf 132506252353681) (lf 139104127590573) (lf 3473751)))) (node (node (node (node (lf 1351817) (lf 3391845) (lf 1351817) (lf 1351817)) (lf 90671650296583557193433100) (lf 120960776315028) (lf 140203907735727)) (node (node (lf 5570224147) (lf 117661166649416) (lf 5570224147) (lf 5570224147)) (lf 12752044182) (lf 53332555767837) (lf 139104127525053)) (node (lf 18143888236557) (lf 106115691421857) (lf 141302345441489) (lf 3383707)) (node (lf 123708011454621) (lf 1794253) (lf 1080992019110461640) (lf 3522875))) (node (node (node (lf 1253513) (lf 3342703) (lf 1253513) (lf 1253513)) (lf 7449468971) (lf 122060287959190) (lf 111225898279995991999184976)) (node (lf 1237015) (lf 8389107741) (lf 139103053766813) (lf 115457138711701987074490430)) (node (lf 8117414157133615890572) (lf 1459212463857270853) (lf 55531981545509) (lf 3211543)) (node (lf 10699552938607316860963) (lf 14832771277) (lf 68726792478821) (lf 3424585))) (node (node (node (lf 112710479126669) (lf 3277175) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446959) (lf 119311441764505) (lf 9445818463007429755056)) (node (lf 48930482233365) (lf 138551351550108) (lf 69825498701915) (lf 70927023611969)) (node (lf 10671579287) (lf 179227241136199) (lf 1892455) (lf 3473693)) (node (lf 15503581351) (lf 62128917192721) (lf 139104396091627) (lf 3227987))) (node (node (node (lf 3288604689) (lf 3473791) (lf 3288604689) (lf 3288604689)) (lf 132503030833297) (lf 6241869851) (lf 8523833451)) (node (lf 972865490711134356) (lf 17114325151) (lf 1008928926708973726) (lf 1157564758318907584)) (node (lf 35736342700049) (lf 119311039013063) (lf 130857387475110) (lf 3457325)) (node (lf 25841543503907) (lf 5839167571) (lf 9298240007368016167084) (lf 3178845)))) (node (node (node (node (lf 1613965) (lf 3539301) (lf 1613965) (lf 1613965)) (lf 130304812916909) (lf 48934106587207) (lf 140203773452463)) (node (node (lf 46730922074131) (lf 1753174) (lf 46730922074131) (lf 46730922074131)) (lf 1414197357364871194) (lf 68725718556749) (lf 1153060608667254972)) (node (lf 85837127663781805736280084) (lf 141300197728433) (lf 9445746397716005191840) (lf 3326217)) (node (lf 123708011454609) (lf 1679437) (lf 7315742763) (lf 3440961))) (node (node (node (lf 110511187435657) (lf 3457393) (lf 110511187435657) (lf 110511187435657)) (lf 12819243183) (lf 53332287348821) (lf 111225898279995991730552880)) (node (lf 1252047977422446610) (lf 35738221912093) (lf 139103322218701) (lf 140203773386943)) (node (lf 6375612447) (lf 125908377215173) (lf 107598382910851810972958756) (lf 3408153)) (node (lf 6778298403) (lf 13758931085) (lf 62129722662989) (lf 3162443))) (node (node (node (lf 112711552966797) (lf 3219847) (lf 112711552966797) (lf 112711552966797)) (lf 62126769446929) (lf 123709622493385) (lf 1007715)) (node (lf 84628054144109948558278664) (lf 4362592287) (lf 69825364451415) (lf 70926084087873)) (node (lf 14966841503) (lf 15436792007) (lf 65428391780423) (lf 3178785)) (node (lf 15637815463) (lf 132505178579145) (lf 139104127639725) (lf 3391829))) (node (node (node (lf 11879456909) (lf 94568469331996) (lf 11879456909) (lf 11879456909)) (lf 132504104607889) (lf 14967087323) (lf 1007707)) (node (lf 1269787) (lf 70922862583869) (lf 53332690051105) (lf 3195139)) (node (lf 87046200935750735069642768) (lf 128107668906181) (lf 62129454243913) (lf 3309873)) (node (lf 7181033515) (lf 5839151123) (lf 9298240007367613317292) (lf 3342685)))) (node (node (node (node (lf 882795696851353736) (lf 3457383) (lf 882795696851353736) (lf 882795696851353736)) (lf 8707655931444491223180) (lf 103366625961301253300994070) (lf 1144046262788341934)) (node (node (lf 46731190542357) (lf 1966192) (lf 46731190542357) (lf 46731190542357)) (lf 4362575917) (lf 105181121531399715726983196) (lf 70927023824991)) (node (lf 103914654638229) (lf 1153027620231151776) (lf 6913040483) (lf 3162383)) (node (lf 8265006124671624773776) (lf 6241755205) (lf 16040960235) (lf 3547567))) (node (node (node (lf 42334217805837) (lf 3359091) (lf 42334217805837) (lf 42334217805837)) (lf 16040452267) (lf 53332287348761) (lf 132507192107217)) (node (lf 14429708439) (lf 8389107757) (lf 121510330736797) (lf 1153061708313116862)) (node (lf 4228112407) (lf 14295867589) (lf 130307766132933) (lf 3522841)) (node (lf 15369347237) (lf 8707854109071898083468) (lf 62129722466349) (lf 3293515))) (node (node (node (lf 1302673) (lf 3441021) (lf 1302673) (lf 1302673)) (lf 106114751783085) (lf 1008925627905638600) (lf 8523800679)) (node (lf 84628054252200188107194376) (lf 8523341871) (lf 123710025195735) (lf 141304358904033)) (node (lf 35736342749213) (lf 99135754527527676485877828) (lf 108203214755541699262988326) (lf 3178789)) (node (lf 15637717129) (lf 132505178579089) (lf 139104396091597) (lf 3539285))) (node (node (node (lf 14026940553) (lf 116559775957036) (lf 14026940553) (lf 14026940553)) (lf 169328817668116) (lf 53332555817045) (lf 14020102025499227553852)) (node (lf 6107160603) (lf 70922862583841) (lf 106390194929471084095537184) (lf 3285391)) (node (lf 106113677910169) (lf 8560226109437932765320) (lf 15638257893) (lf 3424565)) (node (lf 15704883371) (lf 12544200349672429731908) (lf 69826572574823) (lf 3342687))))) (node (node (node (node (node (lf 17314365458) (lf 3514795) (lf 17314365458) (lf 17314365458)) (lf 59926403964965) (lf 121510599237781) (lf 13503584176538450182190)) (node (node (lf 1543675923) (lf 131954281152576) (lf 1543675923) (lf 1543675923)) (lf 1564823) (lf 68725718605853) (lf 141304224653533)) (node (lf 14631026843) (lf 96718788228421268288176160) (lf 123710025179297) (lf 3482023)) (node (lf 123705863938201) (lf 876621) (lf 16175145189) (lf 3391803))) (node (node (node (lf 10268844169) (lf 3457387) (lf 10268844169) (lf 10268844169)) (lf 3288719399) (lf 122610110881943) (lf 62129856913457)) (node (lf 14295441557) (lf 1024061) (lf 123709890977949) (lf 115457138711704186634747966)) (node (lf 8117414157133615939732) (lf 55530505183301) (lf 7181459491) (lf 3326223)) (node (lf 6644080675) (lf 7315496973) (lf 62129722712165) (lf 3342663))) (node (node (node (lf 11611021453) (lf 3539315) (lf 11611021453) (lf 11611021453)) (lf 1450033) (lf 53332287234073) (lf 9445818464107210014896)) (node (lf 48929945346069) (lf 139100905906333) (lf 9298167940976408625308) (lf 70927023841345)) (node (lf 10805829783) (lf 56630687899719) (lf 127558718357668) (lf 3375389)) (node (lf 1433767) (lf 62128917192777) (lf 110016382146554406048989228) (lf 3211601))) (node (node (node (lf 1140957193) (lf 3383707) (lf 1140957193) (lf 1140957193)) (lf 11879686289) (lf 6376104027) (lf 8389615723)) (node (lf 119307280507017) (lf 140200686117039) (lf 140202699612375) (lf 141304224555201)) (node (lf 35736342732817) (lf 114912455614661) (lf 130857454854310) (lf 3309867)) (node (lf 127555161342088) (lf 1080987069898653896) (lf 130307497500845) (lf 3490135)))) (node (node (node (node (lf 1613961) (lf 3424613) (lf 1613961) (lf 1613961)) (lf 90673421238059478307651620) (lf 118761551593620) (lf 140203773485287)) (node (node (lf 10109185061857406386195) (lf 1638472) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 4362543129) (lf 68725987057741) (lf 140754468831452)) (node (lf 51129505521691) (lf 141300197744829) (lf 141302345441441) (lf 3178761)) (node (lf 106113677861009) (lf 1925325) (lf 1925227) (lf 3350935))) (node (node (node (lf 13490135177) (lf 3375473) (lf 13490135177) (lf 13490135177)) (lf 7449600047) (lf 118761685827734) (lf 111225898279995991999184944)) (node (lf 47830433718291) (lf 4362575917) (lf 123709890928845) (lf 115457101795695841518534718)) (node (lf 1302559) (lf 1459221259950293061) (lf 59930162274341) (lf 3227927)) (node (lf 1351717) (lf 15906513101) (lf 59930565189677) (lf 3457353))) (node (node (node (lf 112711552868493) (lf 3342711) (lf 112711552868493) (lf 112711552868493)) (lf 35737416605713) (lf 123709622509769) (lf 1007735)) (node (lf 48932092846101) (lf 138551150084252) (lf 69825498701911) (lf 70926889525345)) (node (lf 12819095707) (lf 127008023060679) (lf 61029942616163) (lf 3490077)) (node (lf 11879637157) (lf 12396716465226405969936) (lf 132507057873069) (lf 3277139))) (node (node (node (lf 5436088337) (lf 3506559) (lf 5436088337) (lf 5436088337)) (lf 12953460881) (lf 6376087579) (lf 8523833435)) (node (lf 972861642219094152) (lf 1144019871287591070) (lf 1144037465621479582) (lf 1157563658807279808)) (node (lf 53328528744465) (lf 128107132035271) (lf 1908841) (lf 3522861)) (node (lf 3154485291) (lf 6107603027) (lf 8855504637150434525356) (lf 3195229)))) (node (node (node (node (lf 1351829) (lf 3359079) (lf 1351829) (lf 1351829)) (lf 130304812884133) (lf 52232641470487) (lf 1144046262788374758)) (node (node (lf 1946329107) (lf 1835104) (lf 1946329107) (lf 1946329107)) (lf 1414197357230506010) (lf 68725718556701) (lf 139104060407996)) (node (lf 85837127663781805736230924) (lf 141300197728417) (lf 9445746397716005126304) (lf 3178765)) (node (lf 7084274890716363292816) (lf 5436448837) (lf 7449960547) (lf 3473729))) (node (node (node (lf 13490069641) (lf 3482023) (lf 13490069641) (lf 13490069641)) (lf 16040468655) (lf 48934106603593) (lf 111225898279994892218925104)) (node (lf 10671562903) (lf 68723839311917) (lf 123709890863261) (lf 140754603065566)) (node (lf 2080595991) (lf 14295834821) (lf 13134550210374361710628) (lf 3424537)) (node (lf 6778363941) (lf 15906611405) (lf 62129722662957) (lf 3195211))) (node (node (node (lf 918828892453732493) (lf 3375485) (lf 918828892453732493) (lf 918828892453732493)) (lf 11215908654132681342992) (lf 123709622493337) (lf 1007699)) (node (lf 84628054252200188107210772) (lf 8523358271) (lf 69825364418591) (lf 141304359002353)) (node (lf 8191210140627843104918) (lf 1646665) (lf 108203214782563847118798918) (lf 3211553)) (node (lf 15637733513) (lf 114912724066449) (lf 139104396091621) (lf 3424597))) (node (node (node (lf 14026940557) (lf 1277980) (lf 14026940557) (lf 14026940557)) (lf 8855301943827497320592) (lf 14967070875) (lf 2072701)) (node (lf 2080612379) (lf 35738356228145) (lf 53332690018385) (lf 3227907)) (node (lf 88521357631641) (lf 128107668971721) (lf 62129454227529) (lf 3326257)) (node (lf 7181000739) (lf 12470404365078758055954) (lf 1957999) (lf 3244383)))) (node (node (node (node (lf 1122313) (lf 3506535) (lf 1122313) (lf 1122313)) (lf 8707709976289488486540) (lf 103367511432038939215151126) (lf 1144045712696983726)) (node (node (lf 5704458261) (lf 2064508) (lf 5704458261) (lf 5704458261)) (lf 4362575901) (lf 105181121531399715726917660) (lf 70927023726687)) (node (lf 121508719763613) (lf 1153027620231053472) (lf 7181475939) (lf 3211535)) (node (lf 8265006124671624741008) (lf 7315497029) (lf 15906726059) (lf 3178821))) (node (node (node (lf 1206988891270283277) (lf 3391859) (lf 1206988891270283277) (lf 1206988891270283277)) (lf 12819226791) (lf 48934106505241) (lf 141303419363561)) (node (lf 117658348617879) (lf 8389107741) (lf 139103053717661) (lf 140203706269886)) (node (lf 6375596055) (lf 15369609413) (lf 130307766132901) (lf 3195163)) (node (lf 1876133) (lf 1712209) (lf 68726792429645) (lf 3342667))) (node (node (node (lf 1433745) (lf 3473789) (lf 1433745) (lf 1433745)) (lf 132503030849709) (lf 977398781112287384) (lf 8523800663)) (node (lf 88520954929301) (lf 8523341855) (lf 140202833862875) (lf 141304358904001)) (node (lf 35736342749209) (lf 99135164195684672269221896) (lf 108203214782563847118569510) (lf 3227941)) (node (lf 96768164659336) (lf 132506252353737) (lf 139104396091565) (lf 3359063))) (node (node (node (lf 11879587985) (lf 117659287601196) (lf 11879587985) (lf 11879587985)) (lf 169328549068820) (lf 68725987057755) (lf 14020102025499227422780)) (node (lf 6107127827) (lf 35738222010417) (lf 106390194929471084095471648) (lf 3293443)) (node (lf 123705863954585) (lf 8560262138234951729288) (lf 132506789404873) (lf 3473717)) (node (lf 15704899755) (lf 12544200349672429731860) (lf 62129856897071) (lf 3375457))))) (node (node (node (node (node (lf 1155209) (lf 3539297) (lf 1155209) (lf 1155209)) (lf 59926403964941) (lf 120960776315076) (lf 140203907735787)) (node (node (lf 1812111379) (lf 1572928) (lf 1812111379) (lf 1812111379)) (lf 1368215) (lf 53332555767885) (lf 141304224653501)) (node (lf 1286173) (lf 96718788228421268019740704) (lf 141302345474265) (lf 3514795)) (node (lf 106113677893777) (lf 876635) (lf 15638241481) (lf 3440955))) (node (node (node (lf 1187977) (lf 3309933) (lf 1187977) (lf 1187977)) (lf 4228259887) (lf 119311441649815) (lf 62129856716849)) (node (lf 14295474325) (lf 4094009373) (lf 139103053766869) (lf 115457138711704186634616894)) (node (lf 8117414157133615939724) (lf 55531042054213) (lf 1876069) (lf 3358995)) (node (lf 2886000675) (lf 100344827939109294114897932) (lf 68727060930667) (lf 3375433))) (node (node (node (lf 13758505101) (lf 3228023) (lf 13758505101) (lf 13758505101)) (lf 35737416622125) (lf 123709622509781) (lf 9445818464107209818288)) (node (lf 18143619751945) (lf 105565801250972) (lf 1826911) (lf 70927023743073)) (node (lf 12819112095) (lf 179226167279687) (lf 129757741613220) (lf 3391773)) (node (lf 15503581351) (lf 53331750363153) (lf 110016824881924623630434348) (lf 3244369))) (node (node (node (lf 3288473609) (lf 3408255) (lf 3288473609) (lf 3288473609)) (lf 16174686381) (lf 6241869907) (lf 8389615707)) (node (lf 119307817394325) (lf 140200686117023) (lf 140202699612319) (lf 141303419248833)) (node (lf 53328528777233) (lf 119310502125765) (lf 127558852591782) (lf 3326251)) (node (lf 127555161325704) (lf 1080978823225868432) (lf 139104127393965) (lf 3539287)))) (node (node (node (node (lf 1220749) (lf 3457381) (lf 1220749) (lf 1220749)) (lf 90673421238059478307602444) (lf 120960574849172) (lf 131407411994799)) (node (node (lf 1220629) (lf 117661971955796) (lf 1220629) (lf 1220629)) (lf 8254906411) (lf 53332555702301) (lf 140754468831420)) (node (lf 51129237069845) (lf 141300197744817) (lf 9445746397716005191888) (lf 3211529)) (node (lf 123705863905425) (lf 1925339) (lf 7449976939) (lf 3375425))) (node (node (node (lf 1646729) (lf 3408241) (lf 1646729) (lf 1646729)) (lf 11879702699) (lf 122060220711062) (lf 111225344864161882050265136)) (node (lf 47830836387863) (lf 4362575901) (lf 139103322218709) (lf 141304358887615)) (node (lf 2214846491) (lf 117111747322053) (lf 13134568226422340206660) (lf 3277079)) (node (lf 3020202019) (lf 14832738501) (lf 68726792478765) (lf 3490121))) (node (node (node (lf 11611119757) (lf 3449251) (lf 11611119757) (lf 11611119757)) (lf 62126769446957) (lf 123709622509721) (lf 974947)) (node (lf 31338296188937) (lf 1564735) (lf 53332690001951) (lf 70926889525313)) (node (lf 14966579355) (lf 14362935495) (lf 61029942616135) (lf 3522845)) (node (lf 11208532105) (lf 12396716473473078755344) (lf 139104127639781) (lf 3342675))) (node (node (node (lf 5436219409) (lf 3539327) (lf 5436219409) (lf 5436219409)) (lf 16174817457) (lf 6107586587) (lf 1040507)) (node (lf 972865490711134344) (lf 1581121) (lf 1144036915530088606) (lf 3162371)) (node (lf 53330676293657) (lf 128107668906183) (lf 62129454243941) (lf 3178801)) (node (lf 3020251171) (lf 5704933395) (lf 9298240007368015970476) (lf 3244381)))) (node (node (node (node (lf 1613973) (lf 3408231) (lf 1613973) (lf 1613973)) (lf 6936768500368374268044) (lf 65427317907479) (lf 1080995317913796782)) (node (node (lf 5704425491) (lf 1867876) (lf 5704425491) (lf 5704425491)) (lf 1548349) (lf 68725718491165) (lf 2089087)) (node (lf 103914654638235) (lf 869299194305052832) (lf 9445746397715736690848) (lf 3195149)) (node (lf 8264866511433774596240) (lf 6241787981) (lf 7449960491) (lf 3506497))) (node (node (node (lf 13490135177) (lf 3506545) (lf 13490135177) (lf 13490135177)) (lf 11745452199) (lf 48934106603545) (lf 132507192107241)) (node (lf 118208171548823) (lf 68723839311901) (lf 139103322218653) (lf 140754603065534)) (node (lf 4228112411) (lf 15369576645) (lf 13134568224772871192612) (lf 3473689)) (node (lf 1315106069726666786) (lf 14832738445) (lf 68727060930637) (lf 3244363))) (node (node (node (lf 253969) (lf 3391869) (lf 253969) (lf 253969)) (lf 11216124826914795126800) (lf 119311307448473) (lf 811091)) (node (lf 84628054252196339615170568) (lf 69823350956079) (lf 12913153249393756520478) (lf 141304359002337)) (node (lf 1318945) (lf 44535120453701) (lf 108203214782563847118798886) (lf 3359011)) (node (lf 11879620745) (lf 132506252353741) (lf 132507057823949) (lf 3473749))) (node (node (node (lf 10805715081) (lf 105564659515436) (lf 10805715081) (lf 10805715081)) (lf 3825508373) (lf 122060556427418) (lf 70926889607261)) (node (lf 1946378259) (lf 35738356162593) (lf 106390194929471084095537232) (lf 3252619)) (node (lf 106113677910173) (lf 8560262142083443769540) (lf 132506789404901) (lf 3375413)) (node (lf 10994736874783114616866) (lf 1744981) (lf 62129856929895) (lf 3277151)))) (node (node (node (node (lf 40133852274697) (lf 3539303) (lf 40133852274697) (lf 40133852274697)) (lf 8707709976289488437388) (lf 103367511405016791359471638) (lf 1974385)) (node (node (lf 5704491029) (lf 2080894) (lf 5704491029) (lf 5704491029)) (lf 8389140541) (lf 105181121517887267174711324) (lf 70927023595583)) (node (lf 121508719730829) (lf 1153027620096835744) (lf 6778806307) (lf 3244303)) (node (lf 8265006124671490523280) (lf 5167947789) (lf 16040943787) (lf 3227973))) (node (node (node (lf 1207006483456327693) (lf 3424627) (lf 1207006483456327693) (lf 1207006483456327693)) (lf 16040452263) (lf 53332287332425) (lf 132507192074417)) (node (lf 1253401) (lf 106115557073053) (lf 139103053652125) (lf 2105473)) (node (lf 6375858207) (lf 15369674949) (lf 129757943210180) (lf 3244315)) (node (lf 15369347237) (lf 53331750395977) (lf 68726792429613) (lf 3440973))) (node (node (node (lf 1433759) (lf 3506557) (lf 1433759) (lf 1433759)) (lf 12953460911) (lf 1008925627905540248) (lf 7986798679)) (node (lf 119307280507029) (lf 12953575599) (lf 140202833862871) (lf 141304358772929)) (node (lf 53330676293663) (lf 99135754527523827993837576) (lf 108203214782563297027211302) (lf 3211559)) (node (lf 127555161342116) (lf 123709085524113) (lf 132507057627309) (lf 3408215))) (node (node (node (lf 14027071633) (lf 131952938975276) (lf 14027071633) (lf 14027071633)) (lf 169328817504276) (lf 53332555816989) (lf 114852675792889672121417788)) (node (lf 10404368998033204142098) (lf 96716463925156082222497824) (lf 106390194929471083827036192) (lf 3326211)) (node (lf 123708011454623) (lf 8560262142083443769480) (lf 16175145191) (lf 3506485)) (node (lf 1417261) (lf 12544182333624451366932) (lf 69826572574767) (lf 3408225))))) (node (node (node (node (node (lf 1220745) (lf 3375461) (lf 1220745) (lf 1220745)) (lf 59926672416805) (lf 990910679573102740) (lf 140203907735783)) (node (node (lf 1812127763) (lf 116561655005256) (lf 1812127763) (lf 1812127763)) (lf 12819161239) (lf 68725987057749) (lf 141304224522429)) (node (lf 18143888236565) (lf 96718788228420168508112928) (lf 123709890961569) (lf 3547567)) (node (lf 123705863938193) (lf 181426532859980) (lf 16175145161) (lf 3473723))) (node (node (node (lf 13490069641) (lf 3285391) (lf 13490069641) (lf 13490069641)) (lf 7449485359) (lf 122060287959238) (lf 62129722499121)) (node (lf 116558702772373) (lf 8389107757) (lf 121510733455517) (lf 115457138711704186097745982)) (node (lf 8117414155484147122316) (lf 55531042086981) (lf 59930162520101) (lf 3522835)) (node (lf 6644129827) (lf 14027432133) (lf 62129722712109) (lf 3408201))) (node (node (node (lf 95118293082253) (lf 3252619) (lf 95118293082253) (lf 95118293082253)) (lf 62125695688749) (lf 119311441764553) (lf 9445818464106941382832)) (node (lf 31338296188949) (lf 138551351550124) (lf 53332690034775) (lf 70927023743041)) (node (lf 14966595743) (lf 179227241021511) (lf 1062977070777794724) (lf 3440925)) (node (lf 1892519) (lf 62127843385361) (lf 132507057873125) (lf 3342673))) (node (node (node (lf 5435957257) (lf 3441023) (lf 5435957257) (lf 5435957257)) (lf 106114751766673) (lf 8255152219) (lf 1024123)) (node (lf 720660063086346376) (lf 17114325167) (lf 140202699579551) (lf 1157564759124345056)) (node (lf 53330676293661) (lf 110514274869385) (lf 1071984270166769830) (lf 3440941)) (node (lf 1400875) (lf 1080987069898653840) (lf 9298240007368016167116) (lf 3539291)))) (node (node (node (node (lf 1351821) (lf 3506533) (lf 1351821) (lf 1351821)) (lf 130304812884139) (lf 1761367) (lf 140203773485231)) (node (node (lf 1677893651) (lf 1736788) (lf 1677893651) (lf 1677893651)) (lf 1414197357364871210) (lf 68725987057693) (lf 140754468700348)) (node (lf 85835946946058649289785356) (lf 141300197744801) (lf 8302034753247350751392) (lf 3227913)) (node (lf 123708011454617) (lf 15705260236) (lf 7315742819) (lf 3408193))) (node (node (node (lf 10268844169) (lf 3441009) (lf 10268844169) (lf 10268844169)) (lf 11879702695) (lf 1777753) (lf 111225898279995991998988336)) (node (lf 1252017190694215698) (lf 8389140541) (lf 123709890928797) (lf 141304358756543)) (node (lf 4228128799) (lf 13758963909) (lf 13134568226422340206628) (lf 3375385)) (node (lf 55528357404707) (lf 15906480325) (lf 68727060930661) (lf 3539273))) (node (node (node (lf 13758603405) (lf 3187075) (lf 13758603405) (lf 13758603405)) (lf 62125695672337) (lf 119311441666201) (lf 974931)) (node (lf 84626873552489231146975240) (lf 4362592303) (lf 69825498701855) (lf 70926889394241)) (node (lf 14966579351) (lf 15436677319) (lf 57731273252903) (lf 3522847)) (node (lf 15637733541) (lf 123709085556937) (lf 130307900350637) (lf 3375445))) (node (node (node (lf 10805715085) (lf 1245208) (lf 10805715085) (lf 10805715085)) (lf 16174686353) (lf 104576584825608357357961242) (lf 1007723)) (node (lf 972865490711117960) (lf 35738356260897) (lf 1843297) (lf 3187075)) (node (lf 53330676293649) (lf 128107132035269) (lf 57731273498697) (lf 3244337)) (node (lf 7181017131) (lf 6107619411) (lf 9298226494919463764140) (lf 3277149)))) (node (node (node (node (lf 1613989) (lf 3424615) (lf 1613989) (lf 1613989)) (lf 8707709976289488486564) (lf 103367511432038939215151174) (lf 1144046262788374702)) (node (node (lf 1946361877) (lf 1884262) (lf 1946361877) (lf 1946361877)) (lf 532541) (lf 105180088500219139439820828) (lf 70927023825007)) (node (lf 103914386186381) (lf 1153027620231151792) (lf 9445746396616225063072) (lf 3244301)) (node (lf 8265006124671624773784) (lf 5436448781) (lf 109412288176133265261609002) (lf 3522881))) (node (node (node (lf 1155085) (lf 3539313) (lf 1155085) (lf 1155085)) (lf 12819226795) (lf 53332287348809) (lf 141303419363565)) (node (lf 14429659287) (lf 4094009373) (lf 139103053717709) (lf 140754602934462)) (node (lf 6375596059) (lf 125908377247941) (lf 13134568226422339960868) (lf 3490073)) (node (lf 1417381) (lf 15906480269) (lf 68727060930605) (lf 3260747))) (node (node (node (lf 148437157003280) (lf 3416479) (lf 148437157003280) (lf 148437157003280)) (lf 11879702701) (lf 123709622395033) (lf 1666398940256026706)) (node (lf 84628054252200188107210760) (lf 69823350956063) (lf 12913288357382577635358) (lf 141304359002305)) (node (lf 18144022470681) (lf 44535120453641) (lf 108202919607636519910162470) (lf 3522851)) (node (lf 15637815461) (lf 123709085556881) (lf 132507057823917) (lf 3490133))) (node (node (node (lf 11879456905) (lf 109962706092076) (lf 11879456905) (lf 11879456905)) (lf 169328817668132) (lf 1810525) (lf 14020102025499227553884)) (node (lf 6107144219) (lf 70922862583857) (lf 106389051217826615441096736) (lf 3260675)) (node (lf 123705863954589) (lf 7969930299079227113608) (lf 128108608659657) (lf 3391797)) (node (lf 11678351531) (lf 46734814781461) (lf 69826572574827) (lf 3318163)))) (node (node (node (node (lf 145137145610249) (lf 3359083) (lf 145137145610249) (lf 145137145610249)) (lf 1433647) (lf 103367511432038939215052822) (lf 62129856946257)) (node (lf 10537345173) (lf 499757) (lf 123709890978005) (lf 69827243663455)) (node (lf 6936696433977169445004) (lf 1613893) (lf 7181492323) (lf 3260687)) (node (lf 2617548835) (lf 7315628109) (lf 130857723322538) (lf 3227975))) (node (node (node (lf 1207006484530069517) (lf 3473779) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 16040583343) (lf 53332287332377) (lf 141303419314353)) (node (lf 18143619768341) (lf 139101174472877) (lf 8265136760400524181660) (lf 70927023841393)) (node (lf 86441664369572614550798358) (lf 1026937276964864197) (lf 129757943210148) (lf 3277083)) (node (lf 1368103) (lf 62127843418185) (lf 59930162339885) (lf 3490125))) (node (node (node (lf 11678236816) (lf 3539325) (lf 11678236816) (lf 11678236816)) (lf 16174686383) (lf 1008925627771322520) (lf 1684415537855905878)) (node (lf 88520954929289) (lf 12953575583) (lf 123710025162911) (lf 141304224686305)) (node (lf 35736342732825) (lf 99135754527527676485877768) (lf 128108608413863) (lf 3227943)) (node (lf 1044931881714614408) (lf 132505178546321) (lf 139104127590605) (lf 3424599))) (node (node (node (lf 14027202705) (lf 1409068) (lf 14027202705) (lf 14027202705)) (lf 1387141674337337364) (lf 68725718605909) (lf 14020088513050138345532)) (node (lf 120407194837147) (lf 96718788228421268288241712) (lf 106390194929469984315408416) (lf 3350935)) (node (lf 88521223381137) (lf 8560262142083443753096) (lf 15638257865) (lf 3522869)) (node (lf 59926672416811) (lf 12544200348022960848916) (lf 69826438324327) (lf 3440993))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x101244fc24d05fd 0x131c27c48a18662 0x123427f48a388fa 0x12f41c748a58782) (w 0x71c0f148a78952 0x5dc02f48a98afa 0x213c3b64177830e 0x215c3bb476d8e32)) (q (w 0xf8413786469157 0x22be3338678915b 0x1a2a458c7010ef1 0x211c3da48b3895a) (w 0x22d600183870de6 0x22de25084b1071d 0xb1245cc8570fa1 0x12dc1c748bb85c2))) (q (q (w 0x1e5a45fc4a5117b 0x20cc40647978e0e 0x1bca461c77b1183 0x1bd600186f38dea) (w 0x44401f80f50e2e 0x214438d48c58226 0x231e00180570de2 0x9bc0f280790c91)) (q (w 0x218c40948c98b06 0x144a466c8071197 0x215c42a48cf87c2 0x19ec469c78f11a3) (w 0x86a46ac16d0602 0x1c143eb421b83f6 0x235e45888588faf 0x2366137802f03c5)))) (q (q (q (w 0x9da46dc31f07f9 0x13e246ec2b90366 0x1bfc39148df891e 0x1c8e3d186ff80ae) (w 0x1c2a470c0470439 0x15c0108719109e 0x239600d80d691c7 0x17a473c8390cad)) (q (w 0x124c33d48e9831a 0x23b63eb877c91d7 0x19ec41c886310a5 0x215c39848ef8cae) (w 0x1dfa3bbc77711e3 0x218c3c6477f8e0e 0x1f7e42687de91e7 0x15e42b148f590ce))) (q (q (w 0x23e6409855491ef 0x23ee40b884d10cd 0xa4247ec86310c1 0x59c27c48ff81e2) (w 0x213440b49018912 0x23ce4798860902f 0x20b2481c8fd1055 0x1e3c183490591a2)) (q (w 0x242642b87fc920f 0x242e27c885590aa 0x1e54400c8031001 0x243e4698306921b) (w 0x1a3a488c4ad0811 0x12bc20449138976 0x245e3cb8306922b 0xe1c38d88510f65))))) (q (q (q (q (w 0x17ec2fa891980ae 0x2476431882a9237 0x1a8448fc8fd0ff5 0x248e22788909243) (w 0x1d9c405c84d1015 0x145a3b3c20d0a6a 0xcc429e492587b6 0x24a622a888e924f)) (q (w 0xdf2495c4571125 0xfa432b492d87b6 0x24c64288760925f 0x1a32499c8ab0f1d) (w 0x9b443e49358bc2 0x994441487590ea 0x1f4243ac87504c2 0x1cea43ec4ff1212))) (q (q (w 0x2426394888390a2 0xff249bc34b0ac9 0x123c089493987d2 0x215c404493b8576) (w 0x17a49ec82d1013 0x20cc3b4493f84ba 0x1d324a0c85b0ed3 0x70c0f1474d8e0e)) (q (w 0x51402f494384ba 0x200c42e49458462 0x70c16e8288928f 0x203441987d49293) (w 0x253646185329297 0x150a4a7c2e10d69 0x20cc42d49518662 0x8344a0867892a7)))) (q (q (q (w 0x1f4c42687469283 0x255e329867a92ab 0x15624acc6670cf5 0x16f433c495b919a) (w 0x1f5c1fe495d8cc2 0x25861a5842a92bf 0x1ad23d0c8270f41 0x71c0f049638c0e)) (q (w 0xebc1d6868a92cb 0x9942ed864892cf 0x25ae499827e92d3 0x215c3a2496d860e) (w 0x25be2f0853e8e8b 0x17a4b8c933060d 0x23b413e4237846e 0x9940dc81e492e7))) (q (q (w 0x25de47683fc92eb 0x204a4bcc1c300bd 0x121c27f4813923a 0xb9402f491d8d96) (w 0x23f442942e585c6 0x13ea4bec6a512f7 0x1a3a4bfc46b08d2 0x145a4c0c4bb0582)) (q (w 0x95c02f43cf879e 0x8de0a282369307 0x10224c2c4cb0d49 0x1e0414849878976) (w 0x137435b47098e12 0x1d2a4c5c6d51313 0x1ecc1c347058e0a 0x1ece49e86328e97)))))) (q (q (q (q (q (w 0x18a24c6c6d70d19 0x21343e9498f8bf2 0x78a4c8c8590fa7 0x191a4c9c23d0466) (w 0x9da4cac60904be 0x19b414749979186 0x1aa432586a69333 0x146432c85548d4f)) (q (w 0x1aa60df81c7112e 0xd624cdc09b04f1 0x106a033c35d00ce 0x11cc275499d87d2) (w 0x164c2964473829a 0x1640ce45938b1a 0x52c0804197832e 0x67642688588297))) (q (q (w 0xa8c13e88d70cf1 0x26863308678933f 0x268e1a8857f0699 0x269612883c90c65) (w 0x25824d3c29704ed 0x1ec41c349a9816e 0x8cc02f46ef8dde 0xf7c02f49ab80f6)) (q (w 0xac199837a935b 0x26c6051840a935f 0x1dd212fc25f00bd 0x17a430c86110c6) (w 0x136421349b38166 0x6ec19e8542936b 0xcc42bb8542936f 0x51c03d805e9373)))) (q (q (q (w 0x62c135831a9377 0x26fe15c8276937b 0x9fa3edc8630fb5 0x129420649c18136) (w 0x1ec442787129387 0xf041e48387007a 0x5b448786788f63 0x194433c49c58d9e)) (q (w 0x234c17f49c78a5e 0x25f64be86789393 0x150a474c17b11d1 0x272e0dd81e10016) (w 0xd642f983410ad1 0x194429749cd8c62 0x216440689cf8cfe 0x1de43bd87010e06))) (q (q (w 0x1c0e19a85428e03 0x40a4e8c8030e6d 0x8d40fd49d38292 0xe1c37c87b6846b) (w 0x19223dbc7ef0df3 0x37c0ed49d58b0e 0x6cc4cb852c81bf 0x275e04d83fc932f)) (q (w 0x24e24ecc3250801 0x10f44ec49db864a 0x2744eec48913b3 0x10fc0b680d293bf) (w 0xc942b9853693c3 0x279605b842a93c7 0x24bc3e788631071 0x14641f4865d07fa))))) (q (q (q (q (w 0x24be28c852c9073 0xc023e8c8f10fa1 0x1ed41c348f182be 0x23c614d88f08f6b) (w 0x14fa4f3c3c309fd 0xec42a249e98aea 0x27ae461827c8763 0xd0c4f6c5190aa5)) (q (w 0x27c63bb80d893df 0x1ce238dc71b00ad 0x213439947078e0e 0x1ce62d786788e67) (w 0x279a39bc9470e6d 0x254c40649478886 0x254e0b084fe901b 0x94c3b6c76d00ad))) (q (q (w 0x99c12c805e93e7 0x99e1a1855884b3 0x19e44fac9050c65 0x27e64c883fa93ef) (w 0x131421649fb8cfe 0xc9449749fd8152 0x27fe145827e925f 0xfea500c2a304f1)) (q (w 0x121c1fd4a038ca6 0x147c29088b4940b 0x28262fa88b4940f 0xc941fe894b0a59) (w 0x14ba505c3e90866 0xa8c4ac4a0d901a 0x28144c8867a941f 0x12bc22884069423)))) (q (q (q (w 0x285625284749427 0x9e250bc29704f1 0x286e06c8a198eee 0x33a50ec43f0136) (w 0xe1a3bbc2790eee 0x25c50d47bb8f76 0x2886247867a943f 0x12ec2064a238cce)) (q (w 0x289e47683fa944b 0x98418b4a2984f2 0x28b604b87769457 0xd6420b87db0f49) (w 0x28c63038560945f 0x1e72387c8470e1d 0x1bb4001479d908e 0x1b043524a33909e))) (q (q (w 0x131c20b4a358cc2 0xa8c13e4a3787de 0x9bc01981e29473 0x28f60dd853e9477) (w 0x2a451fc4c50851 0x290e18f837e9483 0x6763bc819d0cf5 0x9e23bcc6070d65)) (q (w 0x193c514419d833a 0x130c1c484c0948b 0x130e1e186328983 0x1072523c00901cd) (w 0x19342974a4987d2 0x290e52185349497 0x9e2526c02f0101 0x2dc0764a4f811a))))))) (q (q (q (q (q (q (w 0xb9c174805e94a3 0x24fe135893e94a7 0x295616f82dd00bd 0x295e1d683a906e9) (w 0xe3a52cc471084d 0x19241d98a5b8b32 0xfa41fd4a5d8c8e 0x15060dc854094bf)) (q (w 0x298630285cb0c89 0x191a47cc86311f1 0x1a92531c57b0c0e 0x17743224a658cc2) (w 0x1c7e413871e94cf 0x18c2534c6610cf5 0x2740ce4a6b8be6 0x182c35a4a6d8576))) (q (q (w 0x1c64427875094df 0x13d41aa84168ea3 0x1d463a8805686ab 0x29c626984d11231) (w 0x3ba539c5d70a8d 0x27e433d4a75806a 0x29de0db81da93f3 0x1ada53cc4dd0d75)) (q (w 0x138435b4a7b88e2 0x3f400081f494fb 0x1cee428873b0ec2 0x3f400186f30e79) (w 0x9a412d805e8de7 0x1d8643188e684b7 0x13741ed844b0a19 0x1bb4427875891cf)))) (q (q (q (w 0x2512376c003036a 0x218c3c0494580f6 0x29fe14887750f03 0xa443c4c7990f11) (w 0x1aea541c85f1503 0x4ec5324a85898a 0x1e0c42b8864950f 0x2a2601281da8f07)) (q (w 0x902378c6f10005 0x124c5364a8b838a 0x1c7e38f805694db 0x1442546c34b0ac1) (w 0x280c33d4a8f89ba 0x17e428c85549523 0xb8436d831a9527 0x2a5e1ee805e952b))) (q (q (w 0x26ba4bac58312e9 0x161c51d49af88aa 0x269636889a49477 0xd5253ec2e914f9) (w 0x18dc30b4355886e 0xa31bc6ad0b32 0x1bdc00146fd8dfa 0xe37d80028def)) (q (w 0x15a37dc71d00ad 0x1c8402b47198e32 0x1c76392808a80af 0x4fa045c7270115) (w 0x1d540d4413f8e9e 0x6a63ab81a88e43 0xe921c3c7b9070d 0x1ef41d247258f7e))))) (q (q (q (q (w 0x1c9e3e583f2874b 0xfca3a7c7cd07e5 0x1f9c23743f38f92 0x1d56411859688df) (w 0x165a3abc81f0b2d 0x20ec32b45979042 0x1ef641e86568f73 0x195a3dfc8430cad)) (q (w 0x20fc32b47c99082 0x1f2e424865e8caf 0x197a3e6c84b0cbd 0x218c38e465f908a) (w 0x1c8643187208e3b 0x1eaa3abc8630ead 0x20cc40c47ab9066 0x206641988308fcf))) (q (q (w 0x1eb23aac8330ea9 0x200c3f147ad9006 0x1c9640187248fc7 0x1ea23dcc8570f71) (w 0x21343de47a9909a 0x1dae3cc876a8f7b 0x4fa045c7990115 0x1e640d4413f8f32)) (q (w 0x1c6642787188353 0x1faa38ac8510e29 0x2144378479990a2 0x1d2e428874a8de3) (w 0x1caa3cfc8470f3d 0x211c3ad472b908e 0x1d7e423875e8eb7 0x197a1f9c84707e5)))) (q (q (q (w 0x209c37b465f908e 0xe3fb80028def 0xe1a02bc7f700ad 0x1e2c38843878fee) (w 0x1d063c587408e23 0x1dca3b2c78b0ec9 0x1e2c37e47738f16 0x18de11f86368dfb)) (q (w 0x6d23c5c667133d 0x1bd43ac87b50b76 0x198c3da47599466 0x1a0433c8483092a) (w 0x1fde01280808fd7 0x200e1d983af0819 0x260a40fc02f00bd 0x1bfc3fc482184c6))) (q (q (w 0xf8436c86489047 0x9242d28918904f 0xf8436c85169063 0x158630585609067) (w 0x18ca41dc5990c2d 0x1c8c1a4483d849a 0x21060f588c6907f 0x1ada421c46b0de5)) (q (w 0x211e1668845898a 0x1a8a424c5e5071d 0x1d8c0fa484b91fa 0xf0448c484d8006) (w 0x1cd63d58734909f 0x18ca428c5b313c5 0xfb41fd48579206 0x7b4290872090c7)))))) (q (q (q (q (q (w 0x132426789189307 0x1a462ed8690933f 0x14642ac4a99857e 0x19642fc86a29537) (w 0x261632d8984953b 0x267a54fc34106b1 0x2a721dec3c5077a 0x19b416982ff11e6)) (q (w 0x11e424287ba9543 0x1a8447a84169547 0x2a9e3368a9c954b 0xfea554c66d1309) (w 0x2aae21f80990912 0x109a41ac8011069 0x18aa556c0b909d6 0x1f6c3974aaf927a))) (q (q (w 0x2ac62cc86148e5f 0x2ace33682d31309 0x2ad62ef85cd071d 0x1bea55bc8090f4d) (w 0x1dea55cc2d505ae 0x2ab42154abb8fce 0x2af64998300955b 0xb4c50b829702da)) (q (w 0x285c14b8970957f 0x285c1698abc9583 0x2b0e3ce8716957b 0x962562c1030249) (w 0x2b1e18e831905be 0x7bc564c6ef0e25 0x2b2e106820b007a 0x23c2566c4c50835)))) (q (q (q (w 0x24cc13b4acf85a6 0x2b4e36a889295a3 0x224256ac9030c55 0x12c10d4ad78cb6) (w 0x2b6e01b808095b3 0xfea56ec2db0d49 0x14ba56fc3eb08f2 0x1a82570c5a30a36)) (q (w 0x2b1a571c5f90cb2 0xb4c5534ae5857e 0x2ba62d887b495cf 0x26c55ec2971579) (w 0x2bb63de886695d7 0x100401b831f0031 0xc9c3a54aef8226 0x1a8a578cae10a6e))) (q (q (w 0x2bce33682d90bfa 0x2b7633684cf15b9 0xfea57ac09b142d 0x1a4a57bc3eb08c6) (w 0xb441804af98bc2 0x2bdc26a4afb82b6 0x1be43f7849a95fb 0xfec1cc83fc95ff)) (q (w 0xf0424284f48733 0x2c0e1cc8afe9603 0x144a582c3db0a25 0x174c3454b0787aa) (w 0x2c2e0b683009613 0x1a92546c5771519 0x2441fe4b0d898a 0x14ac3dd86fd07da))))) (q (q (q (q (w 0x1d2a587c5b10b46 0x2bc65708af10b62 0x7d2588c0510771 0xe643dd4b138b2a) (w 0x2c56329866f0ce2 0x13744678a530d71 0x2c660b486fa962f 0x1072470c8e114a9)) (q (w 0x17d42a94b1b8fb6 0x2c7e2bb853e963b 0x2c8624885b50ced 0xc1a3dbc7b7092d) (w 0x4d407e4b2382d2 0x2092592c293051e 0x35a2e1c5c3070e 0x238418a4b278162))) (q (q (w 0x1ed428e86f491c3 0x2cae30286b29653 0x1d82596c6550ab1 0x4b41484b2f8a3e) (w 0x2cc61f687b8825b 0x4b6168812d0601 0x2c5a599c3ed07f9 0x1f4c1fc4b178db2)) (q (w 0x1f4c2004b3590b2 0x121c46a4b3790b2 0x2ce621f8a0491ab 0x18ac1e483c11235) (w 0x58448e491b8c66 0x44248ec4410786 0x297a0abc0f302ae 0x1eac3ea4b3b886a)))) (q (q (q (w 0x121c59b8676967b 0x10d449c4b37887e 0x248649084f49273 0xfac23f8b350cf5) (w 0x3f43a087ba967f 0x1d0614782910b22 0x2d06296865507f1 0x2d0e33c88d704ed)) (q (w 0x2d1633c89050c51 0x2d1e32d84cb0d41 0x2d26460885b0cf1 0x26845a5c9050c55) (w 0x2d3e4818628969b 0x243c3404b518d42 0x9a41ec8a66921f 0x2b405588c684d3))) (q (q (w 0xfbc1f888b494cf 0x127c26d851096a7 0x145c2708a9696ab 0x542044a978a22) (w 0x2842044b57880a 0xdfa5acc453095e 0x1c8c1a24b5b87b6 0x2d76455899a8e47)) (q (w 0x1eac2a9861f06b1 0x24e43e787d51196 0x110432e83431416 0x2c2a30fc3250a32) (w 0x9bc12f4b0b8d92 0x2d7e28284c084bf 0x8ee11d823d0d69 0xc0411ec9331335)))))))) (q (q (q (q (q (q (q (w 0xa2c50e4b618516 0x23b413c4b6382da 0x19f4482862e96cb 0x2416223840a8cfb) (w 0x18ca48bc9170fc9 0x206a41ac4ff106a 0x1cbc0694b678fc6 0x59c41a472f8836)) (q (w 0x12241e1843d0da2 0x2da63b08774906b 0x57c1fd87d101a5 0x2dae45c87dc8fa3) (w 0x2db61f483fb082e 0x2dbe0c2826b0639 0x2d1a4c7c6c5131d 0x1f8c43384170ca6))) (q (q (w 0x2dc62a9881b102e 0x1852409c8130aa5 0x22e41fd4b7385ce 0x13f4486830496eb) (w 0x1acc35a84c5059a 0x204e409863096ef 0x14645bcc8cb0aa5 0xf244274b7b900e)) (q (w 0x2df619989b0909f 0x2dfe40b88670d41 0x3aa5c0c4a50811 0x2e0e051840b0016) (w 0xd7a5c2c6550aa5 0xc8c1ac4b878036 0x20fe265899f107e 0x105a574c5a315d1)))) (q (q (q (w 0x1c4c01e4b8987d2 0x5c29e4b8b8e32 0x243648684fc971b 0x2e3e54e86510aa5) (w 0xc5a5c8c3c309f9 0x14ac33f4b9384b2 0x1f3c429827d07fe 0x2e563df87610efe)) (q (w 0x107a5cbc2b305fd 0x27ba5cccb4711ea 0x2a4a4f7c65b0bf2 0x17e44f64a938ada) (w 0x13d24f6c56d0cb2 0x2e7633b8b9b90aa 0x27da5cfc083015d 0x1ff25d0c5af0ae6))) (q (q (w 0x2cf41b04b7596ea 0x8542cd81fa967b 0x2e8e0db804d043a 0x2e96005801703c1) (w 0x2e9e003801303c1 0x28d25d4c8550cf5 0x242c33d4a3591fa 0x28462438a109217)) (q (w 0x17dc48c4bab87d2 0x198c33c4bad8bfa 0x9244188919175f 0x2ebe2d28bae9763) (w 0x196c2fc83431549 0x9fa5d9c3ef09a2 0x14f40d5831f12ee 0x1afc4d04b1f963e))))) (q (q (q (q (w 0x2ede03e8376976b 0x289a5dcca070ec1 0x26c33d899b0ca6 0x2ef63bf82789777) (w 0x2eee04d8bbb10be 0x2e4a4fac9f50d01 0x2e4e0c2817514aa 0x9e25dfc1470d6d)) (q (w 0x2f0638d86f1011e 0x24625e1c7e70fa9 0x1f725e2c4cd098e 0x6c0774bc791a2) (w 0x11ec3da4bc9811a 0x2f2e33d8679073e 0x19ea5e6c6650cf5 0x2f1e3328a37178e))) (q (q (w 0x14b455bcab706b1 0x2f460508406979f 0x2b5654e85f915a9 0x247e352891f09f1) (w 0x20c25e9c0a51229 0x9da418c2510b6a 0x2f5e3bf8bd58362 0x2f6638d885f0de2)) (q (w 0x2ce25edc8f31615 0x22e424386cf12ae 0x20344d0495791a2 0x2f7e2d789a097bb) (w 0xc1a5f0c1550635 0x19e25f1c16d0d9e 0x2f025f2c6630b5a 0x1dfc5e04be7835a)))) (q (q (q (w 0x2fae0df81e097d3 0x11d25f6c3bb0c8d 0x54435a40ff81fe 0x1aca5f7c6070d66) (w 0x28c25f8c4dd0db2 0x2efc4d54bf38aea 0x2fd61708319062e 0x26b65318bef1359)) (q (w 0x17a5fbc3db0c8d 0x7ea0bac18502ea 0x2fe610e82150b96 0x1bd25fdc5750a79) (w 0x24c13c4bfd8362 0x258a5ffc1b10de2 0x50c12f49638da6 0x71c0f180ef01d6))) (q (q (w 0x3bc0a180ea9803 0x301605980ec9807 0x1ad2603c1bf03bd 0xca2604c61105c6) (w 0x2f32605ca330f36 0x28344ae4bcd8906 0x2dc224842a981b 0x17c0598288981f)) (q (w 0x3046135825d14aa 0x10a2594c51b1651 0xfac1fe4c13816e 0x14b2587c52b161e) (w 0x305e1fe8c158caa 0x306633185a90cf1 0x306e36d82e1062d 0xa42492c4511249)))))) (q (q (q (q (q (w 0xedc1d84c1d854a 0x17642e4838e8763 0x2a863638aa0876f 0x2dc432886551549) (w 0xd0c32d84370996 0x307e145830096e3 0x242a610c6611441 0x1dc0f04c23891e)) (q (w 0xa5c5b04c2583ba 0x1f5c42c8a9096c3 0x212a613c77d1162 0x26845a6885305e6) (w 0x212e33086590bf2 0x30a6074800701d9 0x17e44c784f30d41 0x206442988fd0ada))) (q (q (w 0x136c35b4c2b90b6 0x24462228910985b 0x7c63da81f10df5 0x30be2b1836d0ad1) (w 0x482618c1490175 0xa42027c09f009e 0x1cfc48c80fd0cde 0xcc0f24c338e3e)) (q (w 0x30de01a81e4986b 0x30e628c856d0aa9 0x17e44298c3b9196 0x30fe468895c987b) (w 0x342620c5990c35 0x2efc18d47378e6e 0x30f2172c05f05ca 0x310e33b8c3d8cb2)))) (q (q (q (w 0x2a4a622c39d1231 0x19846214c478cb2 0x189c27a4c438b5e 0x21ac46888010cee) (w 0x18845ce462790ca 0x132c3138b470c4a 0x1922313c6cb0cc2 0x2dd427c4c498b42)) (q (w 0x14642b6852e96eb 0x14d41fb88ee9897 0xfde33b88591016 0x1ad2626c5af1895) (w 0x2aaa627c2e30c12 0x309c13e4c5192e6 0x31560ba831498a7 0x2f762d78bdd1899))) (q (q (w 0x14d262bc2b312b9 0x27e262cc8591016 0x2d3262dc0990926 0x12245ba4c5d8b5e) (w 0xeac1f34b7582ce 0xb40dd81e498bf 0xb5430086a298c3 0x6940e046018cb2)) (q (w 0x26c2438c5298c7 0xeec00d837898cb 0x31a62db89a098cf 0x2206151829f1101) (w 0x492632c43f18c9 0xcd41bc4c6b808e 0x2cb420e4c6d805a 0x31be0db81e4965b))))) (q (q (q (q (w 0x78a638c263004a 0x3132639c1dd0012 0x1a02626c5af1692 0x58424784ff10aa) (w 0x14b4406868090ab 0x102c204831f08ee 0x31de19c801898eb 0x11d263cc27513c5)) (q (w 0x31e460b4c7b8946 0x15cc19287d31016 0xae40d9827c98f3 0x1f4c4058b4098fb) (w 0x21525a0c67f10b2 0x215622183c30d96 0x312a63fc4690521 0x32062d981b313d6))) (q (q (w 0x76a641c7e3101d 0x2cf44ec4c858016 0x165a59ec3250786 0x1f222cbc5f503de) (w 0x1a82643c41d0fc6 0x14ca644c6610d82 0xc8c45a4c8b864a 0x2f2e60c8bca991b)) (q (w 0x99e2b7851904cd 0x2a6a647c3c509f9 0x30fc4324a9b8ade 0x30ce1228c32987f) (w 0x27724bdc97b154d 0x122443e89dd8132 0x1b145b84c9182c2 0x5d25b8c5710bf2)))) (q (q (q (w 0x324e18b831904ba 0x86264ac16b1759 0x940f24c9783f6 0xafc5154c9984d6) (w 0x6cc2d98c4a9457 0x32765d484fe9937 0x16cc64d893d131d 0x32863bf8804993f)) (q (w 0x70c12e800903b9 0xa1421649439286 0x2c3e0d88b0e9947 0x122c23d8bad16a1) (w 0x329636286610b5e 0x1512653c5790ac9 0x2dbc52a4ca9867a 0x161429e4b6f9926))) (q (q (w 0x18aa655c3311927 0x24da656c5b3048e 0x29da49bc1c70afe 0x10a253bc261005a) (w 0x2e46518caf86da 0x79410e804300be 0xb40e18261036e 0x226c43f82bf14ee)) (q (w 0x222c2d085af0b66 0x32c62658891098a 0xa14657ccaf0859 0x6ac121802d03ca) (w 0x20244158c4b0c56 0x15b461c88151196 0x71c44b86590bf2 0x224426286c5037e))))))) (q (q (q (q (q (q (w 0x32b43914cb38996 0xf24465882f13da 0x326c64f88071016 0x1c8e36285f90ada) (w 0x1c8c656c937112d 0x32c46598a7710fe 0x222c26584cf1122 0x17cc3368b988e47)) (q (w 0x2a42b285630682 0x78a5ccc65b0512 0x32c652a803304d6 0x24dc44884391732) (w 0x1a825ccc1c70afe 0x32d647e8cb38cda 0x1aa440b88671965 0x1aa644b865914ee))) (q (q (w 0x21fa659c1430175 0x32d44038c9b0d52 0x225c2fc856d0cb2 0x222c39186c51732) (w 0x2a22354c28b110a 0xa2452a8723836e 0x2dfc61c4b9984c2 0x71c44b86590bf2)) (q (w 0x1b143368b99037e 0x2d3e5a786a696ff 0x200413e80c71721 0x110c436886b0efe) (w 0x103423b84f4996b 0xc94407888f1002 0x1a943268bcf0a5e 0x17cc2b48341196a)))) (q (q (q (w 0x76c0098017169e 0x9ac336829f004a 0x71c14482cd14aa 0x6cc2d98c9f112e) (w 0x22143628b7f10fe 0x15cc1e184430516 0x90c3194b4f8d52 0x1dec1608819062a)) (q (w 0x21cc3c5827d1136 0x22140aa8161018e 0x28944394b7f8516 0x23404b831f1136) (w 0x9f429b895d111e 0x1dfc40488d118f2 0x15cc40287fd0ffe 0x32de14f85b30366))) (q (q (w 0x1dec35288c11495 0x31c5bf827d059a 0x19b414f8cb71722 0x15cc1e184430d8a) (w 0x292e35485b30366 0x2c0456f8c951721 0x223c45c87ff0136 0xd7c20587a70f52)) (q (w 0x15a41a0834d084a 0xd4c3508add0be6 0x2b8c44b83c30886 0xff2580c6c50cda) (w 0x325604d8b7f864a 0x102c3d3888f1172 0x32de1a0842506be 0xafc2d08b451135))))) (q (q (q (q (w 0x8e410a8219052a 0x32dc2b48cb98be6 0x196c44880b900be 0x1c0028b010c9e) (w 0x76c00d80250016 0x15cc1e18443036e 0x2b8c44b81c704c2 0x292c43f86c50cda)) (q (w 0x2d3c354828b110a 0x2c060d9887e9497 0x221414a82bd196a 0x2e440b088730516) (w 0x2d3e221886b1002 0x2dbc37380a51449 0x2214277861d169e 0xc7c0b088730516))) (q (q (w 0x3341b08325111e 0x1eb41e188011722 0x292c221857310d6 0x292e35486c50d2a) (w 0x21fc1308ca318e5 0x225c1a78589193e 0x3425a7c5250c3a 0x1c1c04d8b3d09e2)) (q (w 0xd7c20587af111e 0x32e42b48341084a 0x6c0058007000a 0x6dc39181db00be) (w 0x2a42b983c30886 0x19b40e38b990172 0x15cc2628b4f0d8a 0x132c44883530786)))) (q (q (q (w 0x14dc0478c8c89e3 0x1dfc404827d15c2 0x6cc2b987af0f4e 0x1d5c40347af8b66) (w 0x17dc28d8ae103de 0x323259ec66d0b66 0x14bc29b808f0a3a 0x20b43bf880904fa)) (q (w 0x14742984cb5906e 0x1e9c3d783231012 0x17f4127883f133e 0x2cf465a86290c66) (w 0xf0c22186c5053e 0x6cc26784c90ae6 0x98427845318b66 0x2d3c2a4853110fe))) (q (q (w 0x292c26284cb1122 0x1aa41a983c30ae6 0x151a278c28b110a 0x6ec30b8ba50b32) (w 0x71c2bc89430ac6 0x76c00585448c2f 0x1864309825d0b32 0x1b9c18b46138376)) (q (w 0x166c0fc85e1041e 0x9040ed800b0a8a 0x7e60dd825d05ba 0x7e216ec26b1511) (w 0xa2405c805f0c26 0x1a540dd82dd14aa 0xdb42a141f98c3a 0xa14214834f06ca)))))) (q (q (q (q (q (w 0x185c0fc84c51946 0x132c44886950c3a 0xa2c44284f1112a 0x13c444a81bb09de) (w 0xdb61358c3483f3 0x1512309c5850e05 0x3342d08361063e 0xf0c2b88b91131e)) (q (w 0x6ec309888b0886 0x21a43d688011032 0x185c44b8ae310d6 0x2214362861d0d2a) (w 0x19b427888950516 0x71c65340cd83f2 0x151a278c89703f3 0x161419a8c6d18be))) (q (q (w 0x1c0e340889a8d53 0x10723d3c48f1939 0x1ebe3ed88cb170a 0x1eba41fc2bd11c1) (w 0x22423d7c5710686 0x110c21b886f13ca 0x15bc29748e1885e 0x1ec52e4a4b8a32)) (q (w 0x2a261f085150a1a 0x2eea1d3c3a707c9 0x10fc3678487055e 0x127c255838e967b) (w 0x2e163658680969f 0x35a62fc5d10d19 0x5ac1af87358e6a 0x9d4299416b878a)))) (q (q (q (w 0x32764038532878b 0x2742448a2704f9 0x6c04680ea944f 0x10741ae83fd0152) (w 0x203c3ed87ad0fae 0x15bc1928533100e 0x10cc1a183e90a32 0x15645e183fc996b)) (q (w 0xfa41a18433064a 0x124c3e84bc38a32 0x1eec1a28b1c8fa3 0xfac1f686fd0f46) (w 0x1e8e22b8b5a868b 0x212254cc6e11531 0x174c5fd48498ba2 0x2b9e3638ae6963b))) (q (q (w 0x313a559c6c91565 0x16146304bfb8db6 0x31862c28c6c989f 0x1c8a497c56f125d) (w 0x199459f472384c6 0x2efe1748bbe967f 0x288a4f7c56d13dd 0x1afc5ee42a98552)) (q (w 0x26a622789a89447 0x187a575c28b15d5 0x19ac5d9461f8ae2 0x2eae2188baa9767) (w 0x31725eec4411921 0x6ec3544c5d8d7e 0x2a9632d8aa48d53 0x23525a6c6bf1699))))) (q (q (q (q (w 0xaf45c948d58d9e 0x5ae221816a9727 0x3002636c65d1969 0x1b146154c018afa) (w 0x212e35f884a9857 0x2ec258fc577163d 0xe2c2f84bb184a2 0x17e41e545e98bd2)) (q (w 0xd1c1c987190f82 0x13d403586fb0f3e 0x8ac4ce813909f2 0x21744008355130a) (w 0x105c42c87d307f2 0x1f6c1f4865b0996 0x214c47e8b470862 0x121c36086610cf6))) (q (q (w 0xd1e1458af48457 0x5aa1aac6bf1885 0x1964615416b803a 0x17c604c87d08797) (w 0x2ec23cfc6d91511 0x129434547c18d9a 0x172e2e5838e8fa3 0x27e23a8c75102e1)) (q (w 0x2a2624983e90866 0x1e3257ac2af04ed 0x2c251acb0b146a 0x1a325d8c71f0e5a) (w 0x235c33f4c2b8b92 0x14fa621c6671472 0x6cc6214c918b8e 0x1c2265ac2b90b7a)))) (q (q (q (w 0xdac213470981e2 0x32de026821c86d7 0x191265cc4871969 0x190a65dc5c70c0a) (w 0x1ec265ec6470756 0x12d43474cbf8ce2 0x330e3d886329983 0xfea048c09110c5)) (q (w 0x2c3c13d48638136 0x22ac13c4b0f8136 0x224c36c8898998b 0x192c33c4cc7913a) (w 0x1a341d9868e9993 0x25c0af896c9997 0xcb425c840492db 0x333e2d78536999b))) (q (q (w 0xf8a668c5e3071d 0x17441c74cd38756 0x33462e78cd099ab 0x23f44c2c6611309) (w 0x143e257850e99af 0x225444c85af1135 0x336e04d886e99b3 0x1a8a66eca330e15)) (q (w 0xabc1154cdf90ca 0x230442c89c699c3 0x305a4e3c77b1162 0x268260bc8b91012) (w 0x4e40694ce38d86 0x339e1e1862899cb 0x278c2b9880b105e 0x33ae35e862a99d3))))))))) (q (q (q (q (q (q (q (q (w 0x16cc64d856d155d 0x15cc1e187b2955f 0x21de49788768f67 0x338a676c24b1231) (w 0x256c4974ce3855e 0x269a4adc5190686 0x6dc65b4cef8efe 0x33c6054841e996f)) (q (w 0x19da390c51d0e41 0xc942d783f91322 0x33ce0c083148cef 0xa4a67ac5b70cf1) (w 0x16d43404cf783ea 0x33ee5ae886499f3 0x105a67ec4691061 0x121c5dd4cff8686))) (q (q (w 0x340e04786fc9a03 0x5be0b78251060d 0x227a3aac5f70ea9 0x10bc1fc489f8556) (w 0x341e04e8a169a0b 0x18a255cc75f1571 0xa5c1804d09927a 0x1cac0584d0b85a6)) (q (w 0x13e41ca84fc9a1b 0x21cc25d889a9a1f 0x2b441834d11911e 0x133c39f80fc95a3) (w 0xa4427c846b0dee 0x1e343ca87811002 0xb4c14b8d0b011e 0x5b4364864b157a)))) (q (q (q (w 0x2ab42388b569a27 0x223c445834b084e 0x2442556c8971122 0x57c50f4d15802a) (w 0x3f448480b0943f 0x2a344454d17810e 0x128462f838e951b 0x286a68cc68f0962)) (q (w 0x228268dc2bb02c2 0x34542024d1d888e 0x222c2238aad095a 0x2ab644d83f51122) (w 0x345603c807f03c5 0x347e327844110c5 0x9344b8c9711335 0x261c4394d218556))) (q (q (w 0x2afa691c08d012e 0x2e41444abf8516 0x2e42692c93f061a 0xc72520c0d31482) (w 0x9b46394d278582 0x2264695c57d1a53 0x3f42678d0e9a5b 0x11a43f4873f093a)) (q (w 0x6846898a330dee 0x20041478291134e 0x1e3c3ca87811156 0x342c04b808f0f1a) (w 0x5b41698297157e 0x110c325828b0d92 0x196432d888f155a 0x2c51244cf8d2a))))) (q (q (q (q (w 0x9840db80a503b6 0xa7c150887f10e6 0x2e6443f47e9838e 0x34c5c880a90a62) (w 0x1b142218897038e 0xc7c5124531819a 0x1a4c2d080a50a5a 0x5844398d110582)) (q (w 0x274440088c10a62 0x1fa413c877d0ef6 0x33430b88950ae6 0x223c556864d0c3a) (w 0x221432c88970d2a 0x19cc449865b099e 0x28ce0e38d2a8fd3 0x5c0058d2503b5))) (q (q (w 0x21cc1608a251226 0x22643f4808d012e 0x224c26788851466 0x223c44b81c71122) (w 0x133e32c865b0ce6 0x11143f4c4ad16ad 0x224444784cf155b 0x26c55f44cf8cb6)) (q (w 0x343e44986c5099e 0x1684121883f10fd 0x273414f81ab02aa 0x266c13d85310a5a) (w 0x1eac46088190ffe 0x1f4c439877f0e0e 0x15cc5ee87d90faa 0x222c1e18325192a)))) (q (q (q (w 0x221430b8895126e 0x187436280cd1a1e 0x26c34a864f0c9a 0x71c2678893087e) (w 0x196c4488659112e 0x185e3648abe8a63 0x15f430b8d291109 0x71c44985311132)) (q (w 0x133c04d8659112e 0x272e2bc89ca8a63 0x32543ec877f068d 0x11040e389cb112a) (w 0x196c44889371116 0x193c2678659112e 0xa7c68c887e939b 0xafc68c4abf852a))) (q (q (w 0x2afc13e81b310fe 0x1dfc4e688850dc6 0x272c44a8c950fb2 0x14c449b888b0882) (w 0x224432784cf0136 0x196444b81c70cb6 0x14c62be8cd8899f 0x80c4e6c4690eb1)) (q (w 0x29a467181a10b22 0x2344147829104ee 0x1e343c787811156 0x185c1698d0b011e) (w 0x1b04325828b02da 0x34ac66c42038546 0x71c44d89a11396 0x77230bc659112e)))))) (q (q (q (q (q (w 0x6ac44c857d04da 0x2afe5008a39019a 0x31cc5b7857d0dcd 0x2f760e382bd04c2) (w 0x343e46e89cb1129 0x343c0668a331131 0x25c4398bdd10fe 0x185c42f877f157e)) (q (w 0x225c0e386c10d2a 0x80c44282a30cb2 0x80e267889b1126 0x23404b891510e5) (w 0xe7c63f87b6922b 0x29a46718c1905a6 0x1e043c88859159e 0x1b0c13c87751162))) (q (q (w 0x2254277864b0516 0x133c44d82a31396 0x245432c8897038e 0x223c32d8891088a) (w 0x1afc6964a338406 0x33640038c74957f 0x31cc0ed856b0afa 0x31f40d5887f04c2)) (q (w 0x185c42f877f04fa 0x24545198885157e 0x2254326888f088a 0x196c44882031396) (w 0x71c267889b0546 0x14b2101c659112e 0x31cc2b5857d19b2 0xa2c43f888504c2)))) (q (q (q (w 0x1dfc460899b18fa 0x325419287d90faa 0xa8c101809b0882 0x24dc44589cb112a) (w 0x193c32684cf1136 0x225c0e3865b1122 0xa2c4f042038cb2 0xc7c20344cf8136)) (q (w 0x6f419d85468c2f 0xcbc1e9837e9467 0x178c5194027804e 0xf4e2b98ce6865f) (w 0x193c32584870ced 0x28ce2578d1c8cef 0x288632586cf1441 0x170a55fc2c31225))) (q (q (w 0x110464a4acf8b22 0x4e411288e297bb 0x2784180816f060e 0x26c0b686d116c6) (w 0x22c43c8877d13a2 0x1b4418349e19336 0x32561268c7f82da 0x92409c865f0df5)) (q (w 0x1b4463f816f0602 0x16845a24c7f82da 0x6fc166828899cf 0x344e0dc85429a1f) (w 0x2ebc24582491789 0x13fc5c88be302de 0x22c4400879110b2 0x34661e1816d0efa))))) (q (q (q (q (w 0x200406984151721 0x105613c877d13a2 0x1e445c88847183d 0x5b43be88b11002) (w 0x1b444f348478da2 0x23b64768bdc93cf 0x2a5a692c7d717b9 0x2fd44a74d2982ee)) (q (w 0x192c366873897eb 0x34b6304805e9a57 0x294c35b86b509ce 0x2ad400985449a5f) (w 0xcc468e840b094a 0x1b4c5844d31888e 0x6ac2d08b429a67 0x192c2bb89b9124e))) (q (q (w 0x11dc046819c8aef 0x22442238d1d0816 0xcc42bb88970cba 0xcf4206419d8c96) (w 0x2d0e19984068aef 0x2f2a518c57b1461 0x111448a4d3597fa 0x109a69bc88f1122)) (q (w 0x224469cc4dd088a 0x225c1a7865d1a77 0x271c13b4d3d911e 0x2fc63038bf09a7f) (w 0x1a3c66584a5071d 0x350e151819c9a83 0x12946a2c605071d 0xf7c52e4d47896e)))) (q (q (q (w 0xb8453d8d2f04e2 0x9c636d85811a3a 0xcde19b85e30a8d 0x21fc25482b710e5) (w 0x1a3c4c68935156a 0x21ca52ec6d7052a 0x12243478a7b8582 0x1b5c52e8a4508ee)) (q (w 0x260636b898094bb 0x1a2a6a4c60b129d 0x181c4a74d4b8bbe 0xaec5144d4d8db6) (w 0x12c46a54d4f8926 0x354622585149a97 0xf3a6a7c64f1a9d 0x33321e7c4ab08a2))) (q (q (w 0x80c44e4ccd888e 0x35562bf89b69aa7 0x90c43f81b703bd 0x6c3c88307192a) (w 0x5b413c8a1b1162 0x9345684d578da2 0xccc4e14ad18366 0x1a4c2f285d1071e)) (q (w 0x25c4398d110586 0x10e41fa8d57011a 0x226c44882971126 0x2254568887f110a) (w 0x1b440b6857f1aaa 0x22140e382971126 0x25c68884089aaf 0x222c22e8415011a))))))) (q (q (q (q (q (q (w 0x224421c82971aae 0x1b440b683f5017a 0x2d5a6abc893110a 0x15842718d59917a) (w 0x111c1a5857f084e 0x35762bc89b69ab7 0x1a4c18f85a1179d 0x21cc68882c3144a)) (q (w 0xfd4326808d012e 0x224c44584431136 0x1e4463f80d29abf 0x9e43be88b113a2) (w 0x80c568887f1abe 0xf0c22186d102da 0xa5c44585731126 0xd246ad8d5d112a))) (q (q (w 0x354c10187cb0f42 0x355c20785491136 0x26b41a64c7f910a 0x138c0e382e70ace) (w 0x1acc12f8643076e 0x1b4c303896317de 0x226c63f88990afa 0x213c27d4c7f9aa6)) (q (w 0x3dc3fc884f89ae 0xe3c09a858b0dfe 0x344425b84a50222 0x2d5c44d83f508ee) (w 0xc1c0b783010492 0x22c438288010f22 0x111c69182790efa 0x224444d816d0406)))) (q (q (q (w 0x2e4209ac6d10cba 0x200406984b793fa 0x110c13c877d13a2 0x1684684852c93fb) (w 0x357c16185510d26 0xcf444a8ad110fe 0x21cc6888a25063e 0x15c44fe808d012e)) (q (w 0x4d4445834f0786 0x224c0b6864d0da2 0x225c32e8891052e 0x14d209ac3f51136) (w 0x21fc3bd81b31182 0x25a413c85a1063e 0x2254691864906fe 0x111c2c3803307be))) (q (q (w 0x2b46137864d1a62 0x174c19e85830a79 0x65c1dd8ada9a13 0x344425d84f70226) (w 0x138c1db868b08ee 0x34c054842d098a 0x6c4e887051002 0x2f413c8a1b0efa)) (q (w 0x110c1a7826f02da 0x1b4c6978ad11116 0x221414b81351132 0x225c32e889107ea) (w 0x224c44d8d5318fe 0x21fc2d0899695b7 0x289455f868b063e 0x23404b88731a22))))) (q (q (q (q (w 0x342444a856f15b6 0x1b4c6978ad11116 0x224414b81351132 0x226c63f88970cba) (w 0x22141fa8d530c9a 0x77c53388e4826b 0x1c1c13b81ab0362 0x90c12482510efe)) (q (w 0x336469589c510be 0x192c6a1857f112a 0x1b3c157867302da 0x197444b81c70872) (w 0x13345c848e59132 0x94442e86fb1002 0x2e8469586f50492 0x23c13b88950362))) (q (q (w 0xf0c20a8d19194e 0x2264472888b069a 0x1b3c157816d0c96 0x197444b81c70872) (w 0x181c2b144159122 0x225c0e384150afa 0x101a20ac8910cba 0xcb452b877f149e)) (q (w 0x138c695838f10be 0x15fc21388950ac2 0xabc223819d0696 0x110c42382788ac3) (w 0x15cc0d88d3e908f 0x1bf46ae889519b2 0x80c3e68847011e 0x152420782af0ce6)))) (q (q (q (w 0x105444c85611116 0x4d433986eb0d9e 0x15866a988851126 0x158a3e6cbd710bd) (w 0x15842be8607038e 0xd3c4fe45619aa6 0x19e466c819d1116 0x192c13c88b110b2)) (q (w 0x31d2423c8990ce6 0x67444a8cd90ada 0xabc339864d088e 0x239644c84150d9e) (w 0x1b3c3258ba913cd 0x6c45048b44932f 0x15dc44a8cd9189a 0x265c23b848b08f6))) (q (q (w 0x222c22183c30ae2 0x211c046808f11ca 0x19cc0b6864b1132 0x4d420a86cf055e) (w 0x225c6a988851126 0x467b45618ac2 0x19406780b11a2e 0x1d943b9825500aa)) (q (w 0x16f423d872b0f76 0x2f2c60c8225073e 0xc0433c867b1442 0x27443c8885917c6) (w 0x1dd43be88b10f02 0xabc0b6864b04f2 0x11dc20440018d9e 0x1b3c32588590cf6)))))) (q (q (q (q (q (w 0x181435d4765888e 0x129c27d838f098a 0x111c666840908ee 0x265e273842891cb) (w 0x89412a806d11c9 0x20045f18301059a 0x2f2c42f885d0f2e 0x6c400186f50ee2)) (q (w 0x1d94458827711ba 0x23404b808f10e6 0x192c0ce88950002 0x103c36782af02da) (w 0xa4a000c61d082a 0x11ec48c8d170b22 0x288409c8225073e 0x2f8c18086790cf6))) (q (q (w 0x27443c8885901a6 0x1df4458801d0f02 0x192c13c8a1b0eea 0x110c36782af02da) (w 0x15400e8b268ecb 0x1eec3b9805584aa 0x2f2c60c85bd0e56 0x11dc23d8577112a)) (q (w 0x19e433d8225073e 0x1e4442c8be30602 0x192c3be88b113a2 0x110c36782af02da) (w 0x222c3b2808f011a 0x224c6a98415081e 0x23962c189b68ee7 0x2f8c180822500a9)))) (q (q (q (w 0x2f2c42f87970e0e 0x1bdc37a87710e5a 0x225446e81b10006 0x23c3b9827711ca) (w 0x444584430eca 0x105420785610c3a 0x5b409a82af0d9e 0x354c32588851126)) (q (w 0x10241b2840c8003 0x1561cf85c28007 0x2e8a09ac47b0eb1 0x25c1308873057a) (w 0x1dfc46e8a0110fe 0x3364151867910be 0x1adc35e86d71136 0x2ec44a805d029e))) (q (q (w 0xb841448d4d1aba 0x354c05e864b038e 0x108c6ac43658002 0x352435b828909c6) (w 0x105636b81c705c2 0x35044c685d110fd 0x21cc36b8295056e 0x138c1db42b79302)) (q (w 0x1dfc46e82528ac3 0x2d140b5885f044e 0x15cc36589f71992 0x353444c8cd90786) (w 0x272c0548349112a 0x222c144876f0f42 0x24dc32f87cb0546 0x80c32581c705c2))))) (q (q (q (q (w 0x226c207854905da 0xb3435d416b882a 0x354c0b5889284a7 0x31ca0b5c3650002) (w 0x197444b4365838e 0x6ec2a244159122 0x1a2a3b2cab5067a 0x22641db8605117a)) (q (w 0x1d9444a876f9936 0x25c13c877b1182 0x1adc439887f09c6 0x260415b8a2b129e) (w 0x225c17084150dae 0x67436588988ee3 0x1664542419d84e2 0x2174400854509ea))) (q (q (w 0x129c25c867b071e 0x6ec052857708ee 0xf0c365833d0c96 0x211a138c88b1126) (w 0x9c4439809702c2 0x110c17088990d96 0x226c151819d1116 0x40b584150ee2)) (q (w 0xe3a0cec8931aa6 0x181427185778baa 0x253c35b807d0c92 0x9b46978a950b06) (w 0xb8420a819d0db6 0x676000816b1aa6 0x1dfc13c808d18e9 0x1b2c2b68cc910be)))) (q (q (q (w 0xa8c326889919b2 0x175622388951136 0xdfc109832d0bdd 0xf7c324836d0c0a) (w 0x306c2c3894f0066 0x175436d826d1a5e 0x1ea45c345d5888e 0x2164121855103ca)) (q (w 0x33245d08b450356 0x162436583c3189a 0x226c325889919b2 0x225c44a888b0ade) (w 0x1dce0df85568aa3 0x13dc05483570512 0x232c4e8880101a6 0x346c13c87750efa))) (q (q (w 0x13144398097091e 0x34bc35b85f3030a 0xa8c170864d129e 0x2a540aa86db0886) (w 0x110c2b7855104da 0x67444a85d51116 0x225c3b8889b0546 0x10540008d531126)) (q (w 0x17342a2400182d6 0x21fc3688d2082d7 0xc7c58e8d131132 0x266c3be87d713ae) (w 0x5b459e889b052e 0x6762bc843f0c9e 0x226c24382a31451 0x193c0ce888514ba)))))))) (q (q (q (q (q (q (q (w 0x26b20cec09b087e 0x258c5f7825f05ce 0x222c4f088990da6 0x266c3be87d717ba) (w 0x67444a864f052e 0x223c4428b3d1136 0x6766a988930002 0x226c2eac6d717e9)) (q (w 0x6743b8c2950546 0xb045b748479aa6 0x226c43986d7117b 0x260652284870912) (w 0x224c21f819d108e 0x354c000888f0136 0x1adc2b08648833b 0x34bc13783df0b0e))) (q (q (w 0xd4c4f088990da6 0x158659e82971136 0x15841a7845f0855 0x133c0548415017a) (w 0xa5c4cd877d13a2 0x44478d53033a 0x4cc68b45619126 0x133c2b082cd0522)) (q (w 0x122423c878113a2 0x266c52287750efa 0x224c21f864b052e 0x103c000888f0136) (w 0x26020cec19d082a 0x10fc0ce88850ee2 0x354c449888f0136 0xa5c44240018002)))) (q (q (q (w 0x1144019837e833b 0x14bc2b585731116 0x6cc13b877b1182 0x259c2f2889510fe) (w 0xe3c55a805f0756 0x2264270860b0c22 0x258c35b86b5185a 0x1b5445985a10c9a)) (q (w 0x211e66a88ba8ac3 0xdfc0c384db12ce 0xcc1ee8a970a1a 0x1a3c45984510afe) (w 0x294c17384ad0daa 0x2606305856892cf 0x15cc2b386071131 0xeac289498d8ad6))) (q (q (w 0xeae16181770bd6 0x844109801b03b5 0xeac43988bb143e 0x26042b486070d62) (w 0x222c1a6843b194e 0x1a3c2b082e712ce 0x1b540e384ad1166 0x2e2a108c8910002)) (q (w 0x83410583ab83d6 0xb1412181b3020a 0x16842f2808110fe 0x2b4345868f008a) (w 0xdfc1a085030832 0x222c2bf803306f2 0xf5c0308895064a 0x18441c7805f1a96))))) (q (q (q (q (w 0x30b426284e10c16 0x436a86b70d6a 0x1dd43ed8a4508ee 0x26c1cc877b0ed2) (w 0x1df43eb89d7063e 0x84444784351336 0x22440ce8d53110a 0x182c61745038c9e)) (q (w 0x22ec10981de8ac3 0x1ac42898187128a 0xcc1ee837f185e 0x294c18f81c70afe) (w 0x17ae36a868f0d16 0x2f744b3cca71129 0x2786327888b069a 0x1f5c4eb85030bd6))) (q (q (w 0x266c522877d08ee 0x844447809b086a 0x71c0ce864f1122 0x84644280011aa6) (w 0x11a40f880f30935 0x1f5c14782910732 0x1dd43be8a450f02 0x26c4cd80610882)) (q (w 0xb34529888b0fda 0x262449b865f111e 0x192c108840f155a 0x67427782030c9e) (w 0x354c36a86730a92 0x6ec2a142118002 0x182c1c745038af2 0x197e22889148bd7)))) (q (q (q (w 0x2fbc456899500bd 0x2264663860707b6 0x22523f6c57f09de 0x21643f68d551a56) (w 0x80c32f82791162 0x12bc206465f8002 0x23404b831f10e6 0x1dfc40582790a5a)) (q (w 0x3364695885f10b2 0x19342b2857d1132 0x329c44a898d0002 0x226c32f888b069a) (w 0x2fc444c465f838e 0x21646ae88951a56 0x469b82791162 0x226c32f840f07ea))) (q (q (w 0x245636688988cbf 0x158c2d086070cf2 0x2656327864b163e 0x265444a8d2b0fd9) (w 0x22444f084350afe 0x1f5c04d80010406 0x266c45888590efa 0x225418f85028fdb)) (q (w 0x222c2208bdd13ae 0x71c32787ed126e 0x223c4cd877d0fae 0x674442889b0cbe) (w 0x159a108cd530422 0x158a281c57d0c0e 0x1aca2b3c5691346 0x1284584465f8daa)))))) (q (q (q (q (q (w 0x324a3f6c615071e 0x347c1ff888b063e 0x1fb42e6868b08ee 0x26c4cd877d0fae) (w 0x197c4c4888f05ce 0x193c36a8aad1a96 0x227420a84dd033a 0x1fb610880010406)) (q (w 0x11fc418825305fd 0x1b340968cc90cf6 0x22b452942538c96 0x226466389958d72) (w 0x94e277858504a6 0x34f46a186bd0d65 0x278620a84dd07ea 0xbfc0b482cf1231))) (q (q (w 0x33245d788311582 0x27de32586cd025a 0x226466385831329 0x347c1cc847f13ee) (w 0x2164129888b0882 0x22c43c087d70f22 0x26c4cd87750efa 0x13bc32789e1111e)) (q (w 0x227420a84dd033a 0x84444280010406 0x2262129c7ed1136 0x1b34255849f1a8a) (w 0x111469e8d431142 0x27da255c41507ea 0x1b34590867b08fe 0x1dd43c0809b0c96)))) (q (q (q (w 0x266c45888590f22 0x226c12984ab111e 0x80c44e88850fda 0x27860ce80010422) (w 0x151c5ad81d50c91 0xffc33f831f0b42 0x112c1ed850d08ee 0x7562c1864f0c96)) (q (w 0x294c1ea8c2d071d 0x21cc0bb88cf0a26 0x110468f8d4f08ee 0x181430481d51116) (w 0x21644f08899198e 0x266c3be88b10fae 0x94c255888f0136 0x67427787ed1136))) (q (q (w 0x80c44e841509ba 0x75610888850002 0x3dc193858b1231 0xffc1c7822102ae) (w 0x12c425082fd10e6 0x14340aa817708ee 0x222c22583dd0a2a 0x1e44148828f17ba)) (q (w 0x22c43c087050fae 0x266c03087750efa 0xb341738a530136 0x1b545568989111e) (w 0x13740ce864f0c96 0x4101889d082a 0x75444a8211110a 0xc7c509887284a7))))) (q (q (q (q (w 0x9e4296808d012e 0x217c42c877f1016 0x226466c856d1a56 0x226c44a80010c9a) (w 0x97c2c38bf68957 0x10a405c84ab0db2 0x6741fa84451a7a 0x80c44e841509ba)) (q (w 0x84444b88850002 0x26523f6c25303aa 0x222c44c8cc70b0e 0x1f5c42c8bdd1a56) (w 0x223c4cd877d1162 0x674277864f0fda 0x80c44e841509ba 0x225410888850002))) (q (q (w 0x1fb6129889b03aa 0x17c3cf849f0a19 0x1b64304858707b6 0x34f421484ab0172) (w 0x13740ce83f5088a 0x4101889d082a 0x7541088897110a 0x21fa255c7ed04a6)) (q (w 0x16842de864904ca 0xf6c28684770cfe 0x2264663844b0b0e 0x21645ee8d2b1116) (w 0x266c3be88b10fae 0x94c44d84ab111e 0x192c44281d5112a 0x13740ce84ef0c9e)))) (q (q (q (w 0x80c108889d082a 0xb8435b419d8002 0x2ea108c4dd03ab 0xb840ea828909c2) (w 0x844129c6dd038e 0x80c44e86dd017a 0x1052255c19d0002 0x227436e84ab0422)) (q (w 0x60ce80010406 0x9f408f809710e5 0x78418881ab001e 0x15fc0168365174e) (w 0x7540a18c310ee2 0xa2405e80bb029e 0x80c44e82e1038e 0x676000828b110a))) (q (q (w 0x20640ce83d31115 0x19e442f885b0efe 0x1dc4325889519b2 0x159c2f98d4d1132) (w 0x75436b889b0d7a 0xa2405e80bb029e 0x80c44e82e1038e 0x676000828b110a)) (q (w 0x102a108c1c71395 0xc7c05286bb0846 0x2f3c44788730be6 0x336433b8855168a) (w 0x192c35e86d71136 0x15cc1e184430c9a 0x223a1e9c8951132 0x16cc2058bcf064a))))))) (q (q (q (q (q (q (w 0xb7443f8013002e 0x302417284230e46 0x15cc1a483d303aa 0x24fc3d084430786) (w 0x24dc05c87cb1116 0x1524326819d081e 0x353444c87710512 0xb841088895038e)) (q (w 0x80c44e828b110a 0x2624129419d8002 0x2f40ce88930dba 0x2274145888505c2) (w 0x184a0cec2030002 0x5843d342538376 0x9c443943d38c96 0x110c1e1827187a6))) (q (q (w 0x224c17082531116 0x1b5c44d86db1132 0x26c50843d38d7a 0x222c22183d3111e) (w 0x224c327864b04a6 0x1b5c44d82a30d7a 0xa2c4428203113a 0x17cc35d43d38002)) (q (w 0x193421383410aae 0xca2255c44705c2 0x24ec1ce803f1586 0x64052887302c2) (w 0x139c02f80610086 0x29dc0df81c30956 0x6ac2b68353005a 0x31340d9887f04ea)))) (q (q (q (w 0xa8c36d8899112e 0x227436b889b0c96 0xa2c44286bd0406 0x67420a8001111e) (w 0x110c2a84329863e 0x2ce429683291116 0x232c3a687d31016 0x9d4429885f10b2)) (q (w 0x33642b68c4d0cf2 0x226c15183d3112a 0x1af436d86d71132 0x2274327864d0c96) (w 0x225c14588850406 0xca60008893033a 0xade15182b71135 0x10543b284e30d6d))) (q (q (w 0xf0c365827087a7 0x9c6449888b0886 0x22642c18c991a5d 0xb8412981bb04e2) (w 0xca415b83d31136 0x80c44e82e1082a 0x674000828b110a 0x114012801884e3)) (q (w 0xc6c25f83ad032a 0x139c55a893f0d16 0xb0435b80a709c6 0xeb617081bb0baa) (w 0x23245df894300bd 0x22641368a950b06 0x27e44fd86cb0b42 0xeb444d82a3090e))))) (q (q (q (q (w 0x110c138888f0136 0x192c0dd82531116 0x67420a80bd0c9e 0x80c44e828b110a) (w 0x9c619480011126 0x9f43bd88c10edd 0x21cc27181b3012e 0xb0435b894f10fe)) (q (w 0x105417085d51456 0x2254194819d112e 0xa2c44282b704e2 0xeb60008203113a) (w 0x232c0ed83410ee5 0xeec42981ab06ee 0x15b45a28cc9189a 0x192c44c8cd90d96))) (q (q (w 0xf4e44d88950c9a 0x18142c38027071d 0x17cc49f83d31a5e 0x1adc4a784e309ce) (w 0x111c19982e1005a 0x100c142842a804f 0x76c00c86350772 0xce4012826d1932)) (q (w 0x21fc2de870087a7 0xf4c0d581b704fa 0xe3c4398097091e 0x18140ba806f00fa) (w 0x253c5fd8d2f09c6 0xd3c44d82e10d6e 0x9b454a88950ade 0x9c44584430aa2)))) (q (q (q (w 0xca413882b7075a 0x227420a88971126 0xa2c442819d0406 0x6cc62840278002) (w 0x28ac160887f10e6 0x1dc4170864f0baa 0x80c44e828b110a 0x9c444a83291126)) (q (w 0x4013888f0136 0xfc07b8ac8856f 0x65449d811100c2 0x5545df82bd10e6) (w 0x9b454a887f062e 0x16ec2d485bd0e9a 0x2ce44fd87d919b2 0x10fc15b889b090e))) (q (q (w 0x2254013888f0136 0x192c449832904e2 0x1dc417080bd0c9e 0x80c44e828b110a) (w 0x1b744c440278002 0xb840ce8415004e 0x4145889d110a 0x16cc5e740018406)) (q (w 0x2162013c3c3064a 0x284439419d98f2 0x80e23b848f0812 0x18c41108065133d) (w 0x20bc14786a706c2 0x202c3c088fd0f5a 0x16c42d18807101e 0x19343258ce90a66)))))) (w 0x9c61e18573064a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,974873),(1,990909029500379284),(19,18777455061154226675782452986002325549),(39,8117490718327281238169),(42,33853944816854227898548268),(43,222654191878160),(51,99135754527523827993837585),(69,15975249677297043800083),(72,12544200349672429264915),(102,572019281593049113),(111,6494001601654664929431),(127,999920078253449373),(150,792376530542399082087993245727),(154,2535571103425136322890264287133714),(159,130869688240410236721250326),(165,12819071131),(171,85837127663781255980458004),(181,1139539913710534820),(183,792320314938272089629398597649),(186,106114550341789),(187,123706736386205),(203,1008911880453062808),(206,943344466074815514615162150969),(212,15975321743688248623139),(234,140754602934465),(248,14610226672128756006928),(252,15504023750),(257,7969952790684185141341),(264,1892581),(269,71335257280263116025077900),(277,4686035998007800537148),(282,15704875175),(283,105014837387408),(285,140754602549415),(286,1445702213657100313),(297,1876169),(300,106114751766686),(301,132503030833310),(303,16174686366),(307,108203214751036999385817126),(308,9445818464105129156753),(312,11693429357960514271321286334429185648013513031716),(340,1711438235534368797),(366,106114013495441),(370,9445881489758954569872),(407,127558718431405),(411,8560320691627646886052),(418,3991994022591623291395634710700857069962592290),(419,169330495463449),(426,38388006967746293205270566),(434,15571148976),(437,8597182656227613221065),(438,1044945627421900945),(451,222658218901580),(460,12544182333624451440660),(466,126941195970631135958433804),(467,1080978822957408400),(469,22971250973315866709590029),(472,125907840041101),(475,139104396091610),(478,38387305919409498815537198),(482,107598235323386771133636629),(485,7727912532637671866965966688362585),(487,9445746392767196111008),(505,14647120165776485146642),(507,1427417854162540877768793094209919576348852245),(522,15436791927),(567,130568489947322884614144026),(569,139653010940059),(603,58490393022864028869547974510629879831),(608,1135030266232471708),(609,911162558709718157058575507504),(615,10330613577174810304534),(632,15369551974),(641,1148550411634393254),(647,68010268680586249578479773),(664,1135035214706016365),(672,1062977070777794733),(688,9408897950512460669094),(691,130857387606182),(699,1085497818029531354),(713,13134581738870691110980),(715,1039906509406668285353992667181),(737,33853944816854227697106988),(741,1085497816955584685),(746,140204712665276),(756,1135039063399366828),(757,1148549312122929356),(760,2535519103596072255525511036608534),(768,115457138711704185627746351),(777,15369576612),(779,990910679572709445),(783,279805582444985181619504750612),(787,314474553079750607391741894705),(795,141303285129407),(811,1909593320134033490),(815,1148557009174143198),(827,2596457950246947711946743836483657),(830,21270183535850636224070942279229472816),(840,9445872508950931800237),(851,14093889002892771967038),(852,8855468602854045434000),(886,450384154476167186),(887,213862125879372),(888,26374062098),(889,3320567072149603573778),(890,26642497554),(891,26910933010),(892,220459195646028),(893,217706389553168),(894,27447803922),(895,224853215133712),(896,765084727195193116863389728804),(897,14020660473501349281852),(898,3514653),(899,3547417),(900,1860071866442956860),(903,3252489),(904,3350793),(906,3219725),(908,213858098855952),(909,215507366297616),(910,15237379914348661735443),(911,220455168622608),(912,15237465491538748669987),(913,11611193489),(914,129661279064764051601522700),(915,14757800630218742456338),(917,3252503),(919,19608019702233996458672799008914849812),(921,3449113),(922,99437395542479395497361416),(923,115153431089379335219609608),(924,114852675792889672457035836),(925,7971249444725963217195511197171739),(928,52174673558427725714604733133211533330),(930,3416349),(933,216061149134924),(934,3547421),(935,15052948535398095282194),(936,29015916919841163728584720),(938,1052287421288860518264385323050),(939,124826092376219787239112746),(940,309517956961044659154419204114),(941,3252517),(943,3252519),(944,1860053724232958034),(946,139103590629589),(947,2190750330703507660596640982794252),(948,3481901),(949,3547437),(950,167678610489360),(952,17114341437),(955,18135953473684626538135560),(956,1153061708514517214),(959,3547445),(960,3383611),(961,3137851),(964,3547451),(965,576529479028211732),(971,3547457),(972,3219805),(974,3252549),(976,3285319),(977,72846340934452039239540872),(980,3449161),(981,3481929),(982,3514697),(983,8376927354313624386563727231098902),(984,34156065550755547924627469),(985,883927877845439789361527332912),(986,217710416576588),(987,32040076413534074370097180),(988,1878068122742440018),(989,224307486343244),(990,1896082521251922002),(991,1945622117152997458),(992,7707625168552931266524532009476126),(996,1927607718643515474),(997,1801509128167538774),(998,1715926987392352291),(1000,1153060608667246805),(1001,3449173),(1003,3514709),(1005,3383639),(1007,3449175),(1009,3514711),(1011,3481959),(1012,139103322177749),(1013,119697676243873786583547933),(1019,936845490254913676),(1024,3514721),(1025,130306423758996),(1028,3416421),(1029,3449189),(1030,3121509),(1033,21270041536699583039492975144288698416),(1035,3449191),(1036,3481969),(1039,95668116070537),(1040,11879686302),(1041,192967377928208),(1043,77077913394053208400593041),(1048,37783101318059661837344798),(1049,77077913344507014825640081),(1050,2292179711696774761222180664901661),(1052,302088503152126531267633643540),(1053,1144046262788399278),(1054,911162558709718157057434591277),(1055,71333744593204226374762653),(1056,1660400640111547662352),(1057,3505034512886699089938),(1058,140754602672223),(1059,631425893338373153313953128604),(1060,139104127500461),(1061,2576175538829722858174211600908345),(1062,3910916933401425756178),(1063,32156938825935116556159698609514964321845406597150),(1064,107598567364772951415431204),(1066,309519165960682791220285775897),(1067,115759370103549751624073264),(1072,3137845),(1073,12544200349672429731865),(1082,97314295775276),(1083,881473760608337893934381047852),(1086,103065648925529754084966432),(1088,16912842813),(1089,3219739),(1103,96718788444595699803684909),(1104,1031445275444158665),(1105,871548476862213607912668135453),(1106,871548477452536439868466921501),(1107,139103926198429),(1108,132506654736520),(1109,3416373),(1110,9445818464106941522065),(1111,1711438235534458940),(1112,3449141),(1113,1153060608667295957),(1114,477431043625074706),(1115,139103926231261),(1116,3416405),(1117,1148522921024913564),(1118,140754468479133),(1119,139103926198485),(1120,3481957),(1121,2924853),(1122,47189460020233070923902793477261525008),(1123,207184276570128400),(1125,3383655),(1126,2941285),(1127,77380144799411771899379857),(1128,3416445),(1129,3121473),(1130,2535603287145631800695834573996057),(1131,3121461),(1132,1085495064686436497),(1133,12544673227633303633940),(1134,1387177411485302829),(1135,871548477895258300936769241117),(1136,108858161438793),(1137,324284463951511561),(1138,16175112405),(1139,77380661380305079072645321),(1140,123706736386201),(1141,114852675792889670577651741),(1142,11400542747849615024153),(1143,316950433490457340159290130492),(1144,96718788228421268019585049),(1145,3137857),(1146,3137879),(1147,130857387729062),(1148,124825944802264998271008806),(1149,3137895),(1150,3383679),(1151,1414215503333277756),(1152,871548476862227118711416299549),(1153,3137905),(1154,968391031363502228),(1155,125733007899171268701061152),(1156,2318615),(1157,2596457951153051749319410840993824),(1158,97021019827457707723063328),(1159,2596457946921626782605488106635296),(1160,1139534415213011092),(1161,1153060607123488925),(1162,131950053400641),(1163,103670111691204286262673440),(1164,3911115109377417396240),(1165,61147084234342491280401618561539637278),(1166,871547570758171727247049990169),(1167,21270224100671354205007912149505785888),(1168,21270224100671354684636769964616515664),(1169,119310501748822),(1170,77380144799410671918325920),(1171,1062977070777934025),(1172,119310501748820),(1173,119310501748832),(1174,72846340934460285912662152),(1175,13134568225872584286281),(1176,3219755),(1177,2629941),(1178,1153060608197230765),(1179,15503909065),(1180,12544177830023884120084),(1182,3023205),(1183,12953460894),(1184,2596457951153457424542452978843660),(1186,12819243169),(1187,871548477452536442067221741593),(1188,12953444502),(1189,2924885),(1190,11400556267445663858724),(1191,140754603065537),(1192,1044961021927170212),(1193,871548476862218111511825719321),(1194,2793757),(1195,1032479775274921298433713315860),(1196,1711438235534327868),(1197,2393591759715254546336093397655590),(1198,114852675801898520173576237),(1199,15827702778744751554580),(1200,1040450275608436886),(1201,1148557009375518910),(1202,127558852313224),(1203,127006881923172),(1204,9445872508951737270445),(1205,1445688469493153812),(1206,316932297315487604913238941721),(1207,1139538264442904740),(1208,316938342129071137593569312793),(1209,187470759362580),(1210,132506520494216),(1211,11400484201054459166740),(1212,11208474768),(1213,14056995514745554264126),(1214,2596462903820825700850355348684860),(1215,106390194929469434022330395),(1216,1148547113099509926),(1217,15237474500387270852643),(1218,115457138711705834492715070),(1219,1139529467276009620),(1220,1153061707440644286),(1221,1148557008301646014),(1222,77077544287998656432087113),(1223,911162256478263253401684680784),(1224,3121493),(1225,131407210209416),(1227,1148536666664984726),(1228,1414200106143940650),(1229,1387155418501283865),(1230,103367511432038939215175702),(1231,38387305919409498479771664),(1232,14020102026598940508220),(1233,15638118599),(1234,111225344855152483302383633),(1235,169329153212452),(1236,127008023060633),(1237,131403519107230),(1238,77380661380308376332140718),(1239,1044952225028817049),(1240,118761551593625),(1241,95667780509840),(1242,1013430327178879174),(1243,15571132629),(1244,1040457422299799716),(1245,122607426191521),(1246,1153027620230865041),(1247,1387177408465313828),(1248,11363577188362517512217),(1249,1139531116543770772),(1250,2535603290470620526492734053548057),(1251,765085634516765142389776416804),(1252,115154906977544363202510896),(1253,15504023718),(1254,2535571103424988528257444377485330),(1255,7708197100478522779962659396091940),(1256,3514649),(1257,14631002263),(1258,9445818463005819084976),(1259,12544182333624451366937),(1260,102762421346446116274118676),(1261,102762421305910970848714772),(1262,102762421346442267177754649),(1263,12544240887016878317597),(1265,107598567396306945705582628),(1266,118761685827737),(1267,871543943390394556651951104032),(1268,1085497268072390820),(1269,196266852384788),(1270,13208440776058035019846),(1271,108203546837467422882717769),(1272,93392766444406249623814152),(1273,2361403943108284235792),(1274,2596457948433374528592112544874544),(1276,2596457951152867254853227287904276),(1277,2535603290470436162648534027829268),(1279,11363487116368627834900),(1280,169333179744276),(1281,12544339963460102823956),(1282,102763306790159455309414420),(1283,463925193485156370),(1285,267426484283635823224025587732),(1286,14056905430107817787428),(1287,208915800236124),(1290,1139532766214004890),(1291,169329153212436),(1292,154485410693140),(1293,26598581893029859986407432),(1294,29319587342394054225895432),(1297,38388006967746293205008420),(1299,29319698135462782697766941),(1300,27808540860944496229548052),(1301,1153060605781328045),(1302,18135953473686825762734088),(1303,19608222541185615862841066156418711620),(1304,1148550411634417862),(1305,8449622213886928822429),(1306,21104030026469165131906984044103401497),(1307,103367511445551387431854150),(1308,169333179580436),(1309,132504641388689),(1310,15839592677),(1311,118761685434463),(1312,32156158419647349106226666402746739451501127868436),(1313,59155351866309772061865675979248910372),(1315,743181909715239060),(1316,103367511405016791560798230),(1317,13134568225872584187940),(1318,7674638256168789745804),(1320,972895727750684808),(1321,17114325136),(1322,12953575568),(1324,995415928669397190),(1325,131407546106060),(1327,12544200349672563974164),(1328,77380661380310575825158317),(1329,77380661380308376802107568),(1330,115457138711705835902058558),(1331,3209940653101696606224),(1332,14020102026598940377148),(1333,111229993524735998929010736),(1334,4722929499898980532253),(1335,1153061708111863998),(1336,38387305910397901178519568),(1337,8892375604548789969060),(1338,972888031169290388),(1340,1148548761964437694),(1341,139101174472732),(1342,140754602959007),(1343,1391679359228018714),(1344,1950125713021960218),(1345,1715938532398694426),(1347,945824880326294207707515969559),(1348,2596457951152682773895092763861012),(1349,8781690615065086386346),(1350,1071983720276877384),(1351,77380661308244735987212448),(1352,7708157487304587147752997806112788),(1353,108203546859990918712041510),(1354,1148550409084076192),(1356,1139543211641413805),(1357,108203214751036998446268454),(1358,115457138711704186299146302),(1359,99139259480963673854910532),(1360,38387564200831634429640752),(1361,1837526928593756245),(1362,2596462902913688506184227795648582),(1363,14093889002892973367358),(1364,14093889002891899494462),(1365,12544222866021097381913),(1366,139103322169557),(1367,38689795687281382587236397),(1368,1080995318115123374),(1369,1720444883154165825),(1370,139104127590618),(1371,107900466719733738002497604),(1372,1328631713425252368),(1373,2941237),(1374,4722938475760207527956),(1375,1153060607123366045),(1376,4722659247634971361300),(1378,66498963705985443453706380),(1379,1153027620096811168),(1381,49848240565023718490065164868501340176),(1382,103371385356380809277882390),(1383,33853944789827131434958891),(1385,141304359002208),(1386,2596462902913799249707862002745392),(1387,14362337399),(1388,584378428267158789278670364817),(1390,14093889002893308862495),(1391,12544222869320035377172),(1392,13134590746069945851940),(1393,115457138711704186299146334),(1394,1153060605781188768),(1395,1720444884228038721),(1396,1783487582161379418),(1397,4722938486755927785497),(1398,1724945735411843154),(1399,3791513271771204167115181568139420045926440980),(1400,973128469445687188618243383332),(1401,14093889002893308993583),(1402,1387177409069383716),(1403,12544213862120780636180),(1404,1139536614571606189),(1405,96718788228420168507973657),(1406,7099685189522523655457626275430420),(1407,37480611550193828399513628),(1408,11543552037),(1409,462804624196584107091685449404726368239636),(1410,77380144799411771899715744),(1411,77380144799411771899748512),(1412,1153060609002873052),(1413,792320012116377258776055971865),(1414,115460643597584540124495934),(1415,6896781870461943987624692746223641),(1416,71334740861516989100040349),(1417,10994759392781251469346),(1418,15054074455646171471892),(1419,77077913403056559029412000),(1420,14610114065644726239257),(1421,124825944703176459210506262),(1422,1139543212379906244),(1425,792320313167218020418461048849),(1426,777511578442912554933228371986),(1428,454917994230415378),(1429,1153061708514549982),(1430,59489889687644719326815724927050891286),(1431,15237560108916996366418),(1432,15385134061506068652051),(1433,12544182333623511449619),(1434,14056833363716612964420),(1435,2596457951153457591195981700079636),(1437,12544200349122673451028),(1438,4612122914324849557529),(1439,38690238323562511285649468),(1440,20771662155537440301522509057554415676),(1441,990910679573143700),(1442,2596457951153642117196160751501372),(1443,115457138711704186097770583),(1444,13171551798108588179516),(1445,115154907193743536816980016),(1446,314474553079809162984064254000),(1447,128657961754837),(1448,21270224100671354795375788899416391760),(1449,477429394827739170),(1450,77380661308244186231382176),(1451,14765719765),(1452,123709353599129),(1453,72846340934460285912645768),(1454,1878047777884667929),(1455,9482761482503406125212),(1456,4722749324576260620313),(1457,3579051192006134145032),(1458,187470759526420),(1459,2941271),(1460,1391679362986426450),(1461,2810197),(1462,292182262422707962826025648148),(1463,140750441906333),(1464,4685981958111478079561),(1465,9408920472909785120959),(1466,2596388618048038948790389746933780),(1467,348491517696937058418797138045435510128672),(1468,124825944802264998271008838),(1469,107900983327660189825146950),(1470,118761551634585),(1471,102762421305909871135760404),(1472,1139531116745236628),(1473,118761551241366),(1474,114852565058374337016070204),(1476,103367511432038939215175750),(1477,2804112281281264484365),(1478,129757943210149),(1479,520010942204468248862222284622121455370302),(1480,871548477452536443167740338208),(1481,1153027619090079901),(1482,20771662180295334282184937491929726996),(1483,792320315380849830560816037933),(1484,106114483273878),(1485,115154907121677145612157008),(1486,2596457951153457591200931113533520),(1487,1252017190694215701),(1488,2596457951153642076648368861839408),(1489,846773498647257245),(1490,15570870438),(1491,15570616469),(1493,316950433490362758519331454996),(1494,38387564236874176417480720),(1495,14020102025498623565884),(1496,3173047162755119988752),(1497,316951037621258196304135905353),(1498,14020097521898996203580),(1499,65289410742128095838478472),(1500,1022575349041117874897105289234),(1501,316950432383517580598922641433),(1502,238048294404116),(1503,140754602434719),(1504,762589200153330989307521081360),(1505,2393581855892634958362446972370964),(1506,32040113316027771239383056),(1507,21270183525942279542350091517575086140),(1508,972865490710077449),(1509,980563363789814067391758082108),(1510,14020102025497146785821),(1512,8117540287062857719961),(1513,123709555384477),(1514,1387164214594306083),(1516,943340837526266554574853783568),(1517,948300457066335173413345624089),(1518,12544240880419607224345),(1519,114852675801898520979218492),(1520,1153027620231053345),(1521,792319407653467450361688490009),(1522,14020102025498220527661),(1523,6247130727656087513950657225891856),(1524,1072074209974676058032302137360),(1525,127554355789863),(1526,9445818464106941120593),(1527,1153061708514517151),(1528,1148550411634614487),(1529,1148550411634647238),(1530,140754602696892),(1532,72844717400282326107455628),(1533,140203907358895),(1534,218259836411922),(1535,118788325426383272970330141),(1536,8892371093799451132040),(1537,972864940955304072),(1538,972865491113812104),(1539,1044931881580167207),(1540,1153061707843117231),(1541,3099395317541934219282),(1542,21270224108095972384457102751944777764),(1543,118211795796121),(1544,106114751709337),(1545,122060287959193),(1546,13134568226422340083780),(1547,1032474637598514423531754258452),(1548,14020102025498220863548),(1550,11585104751532018212890),(1551,96718788228421268288045081),(1552,114852675801898519905140765),(1553,2596457951153051749317209938460701),(1554,127554490237073),(1555,765085634516693075998571724820),(1556,118757994471574),(1557,1153060609002922172),(1558,1153061707440677054),(1561,3501339510450383841171593301493163063425253392),(1562,1044945626281050257),(1563,1044945626281050265),(1564,108203214796077944535818278),(1565,124825944815779095688028198),(1566,14056991003448674394150),(1567,115759370166609492054605869),(1568,1144045712898310318),(1569,4612172457768705622036),(1570,32039854944494605918404621),(1571,13208440776058035019814),(1572,9445818460806795624557),(1573,13134590746619634556964),(1574,316950433490434824910536146980),(1575,15369576624),(1577,316950432383517580598922477588),(1578,7121298999746992914589),(1579,114852675801898520173617197),(1580,14056905428458348773412),(1581,2596457951152719667388187985289241),(1582,314474553079809160784839671856),(1583,1153060608599883949),(1584,125908041670854),(1585,161631296643111),(1586,38690238350582458104447001),(1587,8560194582591138570249),(1588,114852675801898520978882605),(1589,66497856833787026402918545),(1590,534836342184368728903346888740),(1591,127555161399432),(1592,15570673809),(1593,15570698406),(1595,7859236303493766676616),(1596,1042379669217645936607092088889),(1597,1013431976647172250),(1598,1387177411485212692),(1600,4169428086949341929492),(1601,2924887),(1602,108313707856036),(1603,302093036513269621684580171798),(1604,115457101809206640400670814),(1605,107598235323386772274618404),(1606,32040260867454665727688722),(1607,871548476862227118710610722833),(1608,1085496718383685796),(1609,129757741654212),(1610,792315780876008606474164346905),(1611,71335257226218820917821580),(1612,127556302176401),(1613,1603343596663906349),(1614,15200585546629831491620),(1615,314470925970277396723616317485),(1616,2892085),(1617,122060220711079),(1618,1416267480898560146354028689102053381230542864),(1619,127008962560166),(1620,129757741752484),(1621,129757741752521),(1622,14430052454),(1623,1049460773398061206),(1624,1044945627422122150),(1625,117658549944471),(1626,563005484932898836),(1627,1062952877965025437),(1628,4612140935321770893332),(1629,77380661380310577234706608),(1630,9445818464106941358256),(1631,37178638394745397732147213),(1632,1153060607928795293),(1633,500916914047733689173549862551594715021325),(1634,229252201381908),(1635,141295700803680),(1637,140754468577468),(1639,107599010140684363212816420),(1640,130307497607341),(1641,1080994217730908360),(1643,124826313813719210596687934),(1644,138554573095021),(1645,10201243669),(1646,17784127506),(1647,125733008178428534619750462),(1648,4686035998007800537153),(1649,1711437685778645057),(1650,693273020692386448246155976724),(1651,4807248026498936325304257583120444),(1653,111230657539967009063501872),(1654,262470491963639807555798409246),(1655,238048629948452),(1656,103368729025237493704482886),(1657,7121298999746992775321),(1658,114852675792889672456699949),(1660,114852675792884723245228092),(1661,1724925390554071065),(1662,309519165997558260570410696731),(1663,846786653983331405525146026057),(1664,316950432567985021336018157593),(1665,224852409786389),(1666,12544763301824874299460),(1667,1387155418836828189),(1669,11806492737749767356448),(1670,1787976333079535634),(1671,10066845735),(1672,121504357056540),(1674,127557375934609),(1678,1031445275377049801),(1682,15827761325539907411993),(1683,9445872482559699714205),(1684,633902377437140877206304964765),(1686,1148550412170936464),(1687,1153061708514386064),(1689,1148557009375502556),(1690,7707632599821125141878369209851922),(1692,1148541614467752134),(1693,1148541614333411414),(1695,316950432973885457347759243300),(1696,1153060608532979900),(1699,9408979020804788035797),(1701,1153060608197533901),(1704,77379554490086765215948960),(1710,15504023765)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1453084,get4 s1453084 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1453084 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ac4a2801303b5 0x39a15bc0291852 0xa241b28ba7128a 0x2a7a194c029038e) (w 0x17cc40785690f5a 0xc9432682710a66 0x1eac1ac42718786 0x10b41fe83410faa)) (q (w 0xbac0738151011a 0x6ac0ed8231128a 0x193c36483c304e2 0x224a118c325059a) (w 0x22641188271889a 0x2254194856b0afa 0x10bc224888f1396 0xa414b888b056e))) (q (q (w 0x71c05b82891352 0x196432d88971122 0x444e886f110a 0xc9421e83f88463) (w 0x2d2c33c43ad8c9e 0x100e0bf80ee87a7 0x100a255c03100bd 0x8c07740318062)) (q (w 0x223421b88868aa3 0x10c421e88888b47 0x10f433b45a38b46 0x66602d81988cef) (w 0x1dbe0dd80410031 0x173c1c7849f0809 0x15122f1c5450bc6 0x60c43947738bc2)))) (q (q (q (w 0x1e9e19e888e8f3f 0x121c44784490405 0x1e9c22489b08fdb 0x1ab42b347a7911e) (w 0x2f42356c1c70512 0xccc20548878976 0x17cc2b34889974e 0x202c4178629111b)) (q (w 0x18a620a864d0a5e 0x17c464c6110acd 0x5c1bf493b838e 0x15cc2d986289287) (w 0xd341e18ca7112a 0x2e2a314c4151116 0x14d416782d1073a 0x1da44608291041a))) (q (q (w 0x192c3ba877b0f02 0xc9c56549958c9a 0x1e1c40587690a6a 0x231a3c3c64d0f0a) (w 0xa4c16782d103da 0x9f404a87870522 0x3c44e98461132a 0x192c08288a70242)) (q (w 0x1e1c51388728f0f 0x231e03888950b66 0x22224cac2b70511 0x257a4d4c57f038e) (w 0x9f4447877d0862 0x3bc18f808d1352 0x78c68a807b06fe 0x2244327857f006a))))) (q (q (q (q (w 0x71c4ca80b31276 0x257e000886f082a 0x21ca4d4c8bf16ad 0x9f44ef808d0806) (w 0x2044407877f0fae 0x26a444783250a66 0x329c4c08895131a 0x257c017888b069a)) (q (w 0x19344ca80b31276 0x10540e3800110de 0x18a636886288807 0x181c2bf887f1132) (w 0x294c2b383290e46 0x257e20a81c70512 0x22640dd8243118d 0x158451d896503c6))) (q (q (w 0xa5c327857f1252 0x18407080dd085e 0x71c071872310fe 0x22a22b0c00110de) (w 0x18a444c88a984be 0x24ec391887f0ac2 0x100c4af80b301c6 0x21bc20a8297038e)) (q (w 0x6cc44a44038002 0x1c8c612887f0af2 0x6ac0e380b31276 0x1c8c58088948ac3) (w 0x15841448a531396 0x316433c4561838e 0xdfc2db8895063e 0x259468a88990376)))) (q (q (q (w 0x1934325857f1476 0x71c017872310fe 0x13340f48718918f 0x1c5c38984190dea) (w 0xc9c1bc803d0682 0x25410583f9063e 0x1dac3e98895013a 0x6ec2438bab0fb6)) (q (w 0x24a4429885f10b2 0x19e44b28d15085e 0x16dc4a0857f118e 0x22a444c824d0c52) (w 0x184017872310fe 0x226c49d82af0d9e 0x257c20180a90166 0x71c448864f0c96))) (q (q (w 0x443784150ac2 0x2342d98a0a807b 0x21fc44a856b1132 0x223c44588a901ce) (w 0x63439189cb0652 0x24ec2298457005e 0x22443268a7d132a 0x2e9a0f4c415038e)) (q (w 0x214444744038afe 0x329c4c088951352 0x2304201888b069a 0x3bc046827d0ef6) (w 0x1c8c43f818d0ac2 0xbc4548899038e 0x1b540f480b31276 0x100e000886f082a)))))) (q (q (q (q (q (w 0x27401b878710e5 0x16cc1928a0b0ece 0x329c4c088950ae6 0x374447888b069a) (w 0x934201845308ae 0x1c8c454887f1132 0x24ec030802f031a 0xa5c36a81e90166)) (q (w 0x15840e388910c9a 0x224c000886f082a 0x1ab40f44403807a 0x21444b341e9882a) (w 0x115c447888b069a 0x9f404680ef08a6 0x217c42c877f1016 0x226436685b70cf2))) (q (q (w 0x63439188a910fe 0x7a4059893b005e 0x224c201889b055e 0x10540e38561007a) (w 0xf6000886f0c96 0x15ac43f80271131 0x222c44988a9112a 0x272c1948723111e)) (q (w 0x113c22683490052 0xba4529842f0892 0x1f2c14489950f42 0x1a543268549038e) (w 0x1c6a013c0b7081e 0x3dc07985fb15e2 0xd0408888990aae 0x2254244856b0b0e)))) (q (q (q (w 0x313c44781e506ee 0xd40518013002a 0x232c38288c1011a 0x9f43ba877d0ef6) (w 0x3ac04681bf0c9a 0x1ec03e806102aa 0xd4076817f10e6 0x7a6000886f016e)) (q (w 0x17d407b80f31889 0x44408983ff0bf6 0x232c38287d70aae 0x193c32687750efa) (w 0x14b44a583fe8693 0x7c2201c64f0c9a 0x3d407b80f30dea 0x10663258291051e))) (q (q (w 0x246c26280f708dd 0xb3417982d10d76 0x20642ab85f30832 0x1d243a687811196) (w 0x100c19388c50e86 0x1b44327864d0c96 0x25541ff42f38912 0xbcc2d8852b118a)) (q (w 0x12241a08349142e 0x28c00a888f06ee 0xa5c000886f0c9e 0x22640d881b3011a) (w 0x15ac2c28587112a 0x21cc0f481ab03ca 0x18403e807b02fe 0x6fc0138897052e))))) (q (q (q (q (w 0xd4076815501d6 0x4437803d016e 0x2dc4cb805e83d3 0xd261db864485e7) (w 0x9c0f4834f13c9 0x21bc01e81c305e6 0x63444941e98002 0xbc07681e9031b)) (q (w 0x21bc01e80b705e6 0x39a0f4c1c30002 0x2312201c17f013e 0x24bc0d981b10746) (w 0x97c0f28583112a 0x44c4f381ab1132 0x203c3a687ff04fa 0x1f5c3ec87d30efa))) (q (q (w 0x59c04e848907f6 0x164017840310e6 0x4437864f00c2 0x139c6514419852e) (w 0xd3c449841900be 0x113c226888f1116 0x225c05b842f0892 0x4437803d004e)) (q (w 0x224a0f4c1e90386 0x1134447888b0832 0x294c2178449089e 0x225c0f48289132a) (w 0x221401e80b7004e 0xf6118800110de 0x151a0f4c17f00bd 0xcd41bd42318016)))) (q (q (q (w 0x11be0dc896e8833 0x19da295c4e30d65 0x1b2c62645578d96 0x62c0bc805e8c53) (w 0xa240e48c290cef 0xc3c01780ec8d5b 0x224405b86ad14aa 0x4437889d0cb6)) (q (w 0x140734713807a 0x21cc160809f0252 0x150a38bc4770912 0xfec18f808d148e) (w 0x14f23a1c64f07f2 0x158c0738637002a 0x295418782810046 0x71c1444563816e))) (q (q (w 0x196c44880b70c6f 0x196c44885630e93 0x43a4886e8ac7 0x6c04680e68ecf) (w 0x1eb43eb836107fa 0x71c5cc43618c9e 0x203c29685b310fe 0x15cc3b3830f06c2)) (q (w 0x2dc3268895064a 0x4437865b1122 0xf437088990786 0x14160811e86c3) (w 0x23404e80e710e6 0x13d43fe88b907f6 0x2dc01e864f0e2e 0x4437865b1122))))))) (q (q (q (q (q (q (w 0x10b426284730cee 0xf414481c90abe 0x227432d8891016e 0x11ce449800110de) (w 0x4c0408cd30a89 0x8c0738015001a 0x11cc52a830f061a 0x22641e183610ac6)) (q (w 0x2dc01e86bd0dc2 0x1124447842f1126 0x2244389844f1116 0x4437889d0cb6) (w 0x22542ba8742801b 0x1f4c43983ad0302 0x29a44fc8859013a 0x226c37384870546))) (q (q (w 0x113c447888b001a 0x224c389842f0892 0x2dc35e864f0c96 0x21bc44e865b1122) (w 0x2952006c03d0002 0x1ab4076830d805e 0x34226818f061f 0x227432d8891016e)) (q (w 0x36000886f007a 0x6f619e81bd0a89 0x38402f81c90511 0x1ab20e4c18b02f2) (w 0x1aea1b0c2e1016e 0x357444743ad89c6 0x13d601480ee88e7 0x283433c455f8146)))) (q (q (q (w 0x222c2b982a30ac2 0x1934325855f1252 0x223c44c800110de 0x5e449d455f912a) (w 0x21bc01e855f0316 0x11241b0455f8002 0x223c2398cd90abe 0x1b6c35e800110de)) (q (w 0xf400686d71136 0xa14308856886c3 0xac011834d00be 0xaec43940238166) (w 0x3bc046809f1756 0x21bc32586ad0046 0xf444882e10002 0x11ce01580e68047))) (q (q (w 0xae418a825910fd 0x1dbc49d4259852a 0x9645d5809d10e6 0x11cc07180b3066a) (w 0xb84000886f0c96 0x38e011803d1122 0x38c04682a31755 0x192c448802308b2)) (q (w 0x21ba011c3f51126 0x1af40118001004e 0x1b7436b889b06c2 0x2a32011c03d001a) (w 0x2eac4fc8891087a 0x21cc308809d0576 0x62c0c0817900be 0x21bc327864b0046))))) (q (q (q (q (w 0xd8424386bd0002 0x1b7444986d71136 0x78a011c03d001a 0x15fc013c1c71822) (w 0x22542ab888b006a 0x226444d83610046 0x1b7436d86d71126 0x4437803d001a)) (q (w 0x2340e980e6801b 0x30a42178a050e86 0x5e44bc40238c9e 0x21643e980230316) (w 0x1af43f687a7141e 0x2dc14486dd1126 0x4437841505c2 0x196444e86d71136))) (q (q (w 0x8e01e800d112e 0x113c076818b05e5 0xa413081e50b12 0x6ac0d9887f1292) (w 0xa8c0118895189a 0x1b5c05b88991136 0x225c32c889d0db6 0x192c35e800d082a)) (q (w 0x36000886f007a 0x443787491139 0x21cc03b8d268047 0x1de046809d01ce) (w 0x29542bc802f004d 0xf4000886f0046 0x29540e486ac8047 0x2dc18780e38316)))) (q (q (q (w 0x4437865b1122 0x25dc13e41c9807a 0xc943b38a5500ee 0x1124227888f1116) (w 0xa7c0d981c9085e 0x2b94011887f112a 0x196c44880b701c6 0x21bc01e864f113a)) (q (w 0x24fa011c00d0002 0xb8418d86370166 0x34000886f00ef 0x302433b803d0046) (w 0x44378023001a 0xc3431b4023807a 0x121c4fc808d01ce 0x113444788930d82))) (q (q (w 0xa8c0e4842f0892 0x196c44880b701c6 0x21bc01e864f0c96 0x8e011889b0002) (w 0xf2071c1c71821 0x34000886f00ee 0x19da03bc023113a 0x8c44e80771812)) (q (w 0x34000886f007a 0x139c4de805e8047 0x2dc14486b70476 0x225c32c889d05c2) (w 0x21bc0068023082a 0x26c2000c001007a 0xeec1ac400d867a 0xd6403383cc8047)))))) (q (q (q (q (q (w 0x1de00a8542807b 0x2e0a0e4c09d16e9 0x7a11dc0b70892 0x227212cc35d00ce) (w 0x5c1bc430d95ae 0x12f419f430f8012 0x29b21b0c1290032 0xfa40e444738cc2)) (q (w 0x19846114557911e 0x158649989a68abf 0x2aca2b1c1670abd 0x105c2bac7df10ce) (w 0x71c21785650682 0x22441f4889d0996 0x223c44984590afe 0xd0455b88508c97))) (q (q (w 0x6ac0db856910fe 0xf0c02f81db047e 0xc9444c8173128a 0x22542b5857d01ce) (w 0x84419480290806 0x113c31b809f1116 0x71c217864b016e 0x279a325c88f1126)) (q (w 0x2264326c7d30ffe 0xca444a857d13be 0x222c22c80b70422 0x223c2448167085e) (w 0x132c2ab46ad9126 0x192c43986ad1246 0x227444986c9085e 0x1ab6489889a8c97)))) (q (q (q (w 0x9342d988571565 0x226c35682c310fe 0x1ab644c88950d92 0x329442982d719ad) (w 0x16bc128862719c6 0xa5c35686611742 0x226437483c30ae6 0x227426588850d92)) (q (w 0x1592313c8951126 0x2aca356c1c70afa 0x59c5c887fb11fa 0x1ab444c862710e6) (w 0xd3444584cb194e 0x192c22484551122 0x224c442889d0d92 0x2672313c42f038e))) (q (q (w 0x192e2658aa911ea 0x2c742e9801713d1 0x1c5e2ed86e88e27 0x2e223a1c68f0d26) (w 0x59464747498996 0x71c44686a082cb 0x27452f46a18996 0x160429f47678912)) (q (w 0x1c5c34747878ba6 0x1a3c2e986e88e2f 0x1cb405747a18d26 0x2acc4798d0a8f4f) (w 0xabc36485628f5b 0x1f2e5b489a68ac7 0x147c2ff87b919bd 0x39c0aa891e8fbf))))) (q (q (q (q (w 0x1b24014866d05a6 0x14640ff852e8fdb 0x6ac0db889510fe 0x78c0ed85830ad6) (w 0xa3c5c882431132 0x202440081c30606 0x21ac02f87970f12 0x5540b9886d10ca)) (q (w 0xb4c07384030d4a 0x222c36480290cda 0xa5c21684c5112e 0x116405b834f085e) (w 0x7220ffc09f07ea 0x59c364891f0ca6 0x2c3421641c98912 0xb4c0e448578ca6))) (q (q (w 0x7fc21684c510e6 0x2dc313834f085e 0xa220ffc3f508b2 0x21c50348c792f2) (w 0x1e243dc88f38522 0x21b4432848508f2 0xa5c559864b0fda 0x21cc04f866d05a6)) (q (w 0x248c26583e90aae 0x1b24313842f112e 0x267223cc1ff07ea 0x2a449184cb0aea) (w 0x7fe21781ff08f2 0x39a0f4c17303d1 0x2ba23cc02f02fe 0x21c09980fd1212)))) (q (q (q (w 0x1f8c148841f146e 0xa5c436886b0f12 0x41433682d31566 0x192e265842f017a) (w 0x17fc111c2230ab9 0x1ca4396874b0e3e 0x3cc0438655015e 0xa4420f841702ca)) (q (w 0x1f8c40087e70606 0x123423e87970f12 0x247c436886b10d2 0x1b2433682d31566) (w 0xab40b384cb0686 0x2f4325887302cb 0x24a44458343085e 0x11244488627112e))) (q (q (w 0x17a0ffc1ff111e 0x27c23c80e702e6 0x343c2ac41738052 0x105c32986550d4a) (w 0x221223cc7db1196 0x23f423c41ff83fe 0x1bc43ae81c088f3 0x1aa412f8c4e8c4f)) (q (w 0x224a325c3350ede 0x70c0ed41ff83fe 0x1cb612b81b70d53 0xd0c43587e30e91) (w 0x66417547499566 0x19344ef4145828a 0xa140f141998912 0xbae059803504be)))))))) (q (q (q (q (q (q (q (w 0x20e1f880830839 0x342a0ffc1ff1139 0x155c439475d8ac2 0x1fb603684fc8aaf) (w 0x23d625d82c30d25 0x10ac075802b069d 0x1c5c47a4909816e 0x11e238bc2c30976)) (q (w 0x222a23cc7db19e2 0x224444b889916e2 0x7fc1a789e50b06 0x222c3a4888e91eb) (w 0x1d2644b88910b46 0x23d41a789e5136e 0x242247ac89503fe 0x300c3254913813e))) (q (q (w 0xd4489809f06a2 0x192e0ff88f5112a 0x222c43988e102c9 0xd3c05e8165912e) (w 0x7fc1a789e51122 0x10a44dd8c4e91eb 0x2dc07682890386 0x2dc0768145006a)) (q (w 0x24ee0ff8895006a 0xd420cc5850831 0x23d449d8351112a 0x3272325c1ff0c96) (w 0xd0c26581b308f2 0x21fc28c88e10ade 0x1b2444b888b1122 0x221c18f8717069e)))) (q (q (q (w 0xd3c4f2874903fe 0x224238bc64b03fe 0xd3c4f2871702ca 0x2aca0b2c1ff017a) (w 0x14641f4866d15da 0x1c5e44b8891111e 0x1c5c3a4c0a1130d 0x1c5e32581ff1226)) (q (w 0x263a0a2c1450511 0x9241ff899f0736 0xc0c329866909e6 0x20ac43386a30d4e) (w 0x205c2fc87971172 0x226440e88151196 0x1b242b585870ab2 0x7240f2805f00c2))) (q (q (w 0x10a426289bb028e 0x146415684890026 0xb4c44b888f10e6 0x27941a08909011a) (w 0x6fc325823b02aa 0xd407681450386 0x1c5c05b81ff02ca 0x223c2188556828b)) (q (w 0x1b2444884cb0393 0x13ce05180ea8477 0x7cc3784557806a 0x88403689190e36) (w 0x26641f884fd01e6 0x1ee440083030522 0x123423e87970f12 0x247c436886510d6))))) (q (q (q (q (w 0x1b2433682d31566 0xab40b384cb0a32 0x22642c382ea8d4f 0x1ee43f3841113da) (w 0x19b4559886510d2 0x21cc28c85570d4e 0x51411d88971122 0x7fc32581650e2e)) (q (w 0x59620c8894828b 0x8ee198858506f5 0x18da175c587135d 0x10460e380b7056e) (w 0xfa421885750835 0x1d2444744198996 0x265444880a90832 0x7fc0a28411038e))) (q (q (w 0x15e40dd89648833 0x106c32986a08aaf 0x15d626587db11fa 0x2d5a325cb911115) (w 0x15d43fd84f908ee 0x71c4ca80a90d92 0x22222bac8910996 0x15d421b888b0afe)) (q (w 0x21cc26581670392 0x10440e386c91122 0x221420c81ff028a 0x23f451f8a64828b) (w 0xb4c4398c2110a6 0x72636480b71226 0x1b240aa82031215 0x223c26582af0cc2)))) (q (q (q (w 0x28427a889b19c2 0x80e44d8ce1111e 0x336444c83cb19c5 0xd411d82eb02ca) (w 0x198410184371116 0x80e44d8ce1111e 0x22641dd858706f9 0x222c57184fb006a)) (q (w 0x217421b88fd1002 0x3084247856310a6 0x132c101887302ce 0x225c0e483511122) (w 0x226c15786610d92 0x329c29885648393 0x78c4d580ee8407 0x80c4d1834d06ce))) (q (q (w 0x21cc05084070ace 0x338c5348c2108ee 0x1a84447886511a2 0x265444880b319c2) (w 0xabc0e481c70822 0x7fc364889b0cc2 0x5164498885028a 0x6620e4cc3b0f9d)) (q (w 0x1944571419982ce 0x7fe46588fd0aaa 0x2272101c431111d 0x199c3e54145828a) (w 0xbae00b840a8477 0x1fb21b0c04d06c1 0x5c1bd436780d2 0xf2e1a0855886f7)))))) (q (q (q (q (q (w 0x1a42208c3ed1451 0x17e40ff44198586 0x59c15a830083ff 0x9343d98850886f) (w 0x17e455745318b66 0x15d604a8b328ac7 0xd82208c0950821 0x20f21b0c029036e)) (q (w 0x1a462b985b30786 0x9da350c1ad0de1 0x2572353c71b17fe 0x1d4238bc8dd11ae) (w 0xc0413c812d013a 0x9243cb877f0f12 0x2b9c550886d04a2 0x1d26363866d052e))) (q (q (w 0x17e446588fd171d 0x1a9e0ac86a68f67 0x15d23f6c7831331 0x1fe240bc09516ca) (w 0x1c34010483d8dfa 0x1b2457548878de2 0x21bc449888f02da 0x71c47b4889828a)) (q (w 0x12f42f2869291eb 0x12141e084fe9213 0x247e19384009227 0x227a12ac76d04a9) (w 0xd1c16988b10f22 0x10023b6c6c70516 0x33143c7493b8c9a 0x257e1f9876092ab)))) (q (q (q (w 0x22124b3cbe519d9 0x1c443e3496f9112 0x1a3c62f88a68e23 0x25de11382548f8f) (w 0x13524bccb031405 0x160c44a49879046 0x175e2eb8648931b 0x25ba4cbc57d112d)) (q (w 0x267e34a82ed07ea 0x2d6a4d1c1690e35 0x156a4d4c007002a 0x10cc1a18a4916ce) (w 0x26be2fc8b4c9357 0x292a4d8c49310e5 0x22544ae85bd101a 0x272e44b888b10fe))) (q (q (w 0x225c44a8c4d1131 0x272c22b837b0b0e 0x198400481b70376 0x15b462e437b8356) (w 0x15bc5e149cb8bf2 0x27a623f867a93c3 0x16d42d288d10e96 0x15c454e884b10ca)) (q (w 0x10cc67f49ed8cc2 0xbec56a49f787d2 0x23aa17dc6611096 0xacc63442b5856a) (w 0x15b42d782fa9097 0x202c497889491d7 0x24b24fec67910b2 0x92c181492d8b0e))))) (q (q (q (q (w 0x1a7e34f8552940b 0x58e15881631409 0xc942d78b49199d 0x124c59a82b4940b) (w 0x3bc05984aa9413 0x12ae22b88e901d2 0x20e663682751071 0xc0c318806b02e1)) (q (w 0x214c26982b50f82 0x16d43a9878d1056 0x2ecc4f687b3154a 0x1ae2fc857105f6) (w 0x1d820b8c19d19c5 0x1e9401e419d87d2 0x16ec3a587c3033a 0xc944fe8b3f0b52))) (q (q (w 0x225428c88eb0ade 0xabc33082d309de 0x11344488343085e 0x1aa01ec99f10de) (w 0x1984169899f09de 0xa42035c34307d2 0x1d2c39480af010e 0x29c2057c2af0642)) (q (w 0x2bc03383f90922 0x1a8c26884d30bfe 0x1ea43e98a490c02 0x1e043ed88fd08f2) (w 0x1984169885310b2 0x22441a183e9085e 0x2be4cf886f089a 0x39a17dc2af06f5)))) (q (q (q (w 0x1f6c52480a90052 0x1c4400f44d390de 0xd64033835d079a 0x151c18f84d30f4a) (w 0x12440c1809f05f6 0x338c33d88730b42 0xd3c27780af056a 0x160c1a1866106a6)) (q (w 0x1134448806b1132 0xabc217899f10de 0x1d82057c897007a 0x134e47e86a30a96) (w 0x22441f4866105a6 0x152e4cf886f089a 0x1ca44338a87173d 0x281c3a587bd190e))) (q (q (w 0xc7c1fe85750fbe 0x124423f82fb0a8e 0x214c671867b0b42 0xb4c057854b0f9e) (w 0xfa43308353069e 0x1ac44c85830686 0x267c437844d1122 0x225c01e82af085e)) (q (w 0x10cc1928838807b 0x152e4748c28815f 0x292405489950386 0x1c46437899f0fb6) (w 0x338c2d0837b0a8d 0xd0c18f871110a6 0x198405788950b06 0x2244219806b1132))))))) (q (q (q (q (q (q (w 0xd4c1a7803d13ca 0x225c157899f10de 0xd745e483fc86f7 0x60c38887a50f9e) (w 0x19841bd8a0910e6 0x22441a1843307d2 0xd4c1a7803d13ca 0xdee44b899f10de)) (q (w 0x134e1f4866109a5 0x281c07480a9190d 0xc7c1fe8575011a 0x11fc0c182fb0a8e) (w 0x19ec43985a10922 0x1f3c42982b519c6 0xfa4169837b09a6 0x2bc44a85830686))) (q (q (w 0x10cc03588990cc2 0xd3c01e89e51122 0xabc4cf886f06a6 0x14643b0403d912e) (w 0x3a62e98a3c80d7 0xdee44a82fb8b06 0xfa43d9889900d6 0xf144ed406b8686)) (q (w 0x154a1e2c519064a 0x1f8c3f38a4911e6 0x21b443588690f12 0x14f2269c5f9153a) (w 0x134a29ec5830ba6 0xc8429e88991766 0xf32269c343063e 0x1c3c3a587c51766)))) (q (q (q (w 0x1f7c1ca801f0e1a 0xd64033835d07f2 0xf1444a829709a6 0x1ac3d287cf100e) (w 0xfa421782d309de 0x21bc22688910686 0x3a444c470f933e 0x15ac2b78571112a)) (q (w 0x1a7c23c4711912e 0x1c3a328c6511196 0x67234fc89b0cda 0x201c1e2419d8a32) (w 0x3ba1e2c19d0f9e 0x6c046809d0f3e 0xa5c269835d07fa 0x267c03587a50f9e))) (q (q (w 0x22541a1843307d2 0x10cc43782d3078a 0x1a7c4f288910cda 0x225c01e889b0e22) (w 0xf64378353069e 0x265407681c311d1 0x24b4475889880d7 0x225c05b835102ca)) (q (w 0x2a721e2c03508ae 0x2264336851915da 0xd440b283e9125a 0x225c03580b71122) (w 0x222c01a899f08ae 0xf643782d3007a 0x1a8a0b8c5af02e1 0xd82269c8fd111a))))) (q (q (q (q (w 0x21440c1887f0586 0x23404e827510e6 0xfd43e7880713b6 0xd4c1a681f9112a) (w 0xd8433684d286c3 0x5c644c81711136 0xd340fc86ad112a 0x71c217844d1122)) (q (w 0x22a21b0c353133e 0x22540b884d38052 0x22441a6843303f2 0xd844ca80b70166) (w 0x5c64cf81c706a6 0x12aa1b0c1c70acd 0x24dc1b08993174e 0x5c4445857f006a))) (q (q (w 0xb4c4cf803d038e 0x202c497403d90de 0x5c662b85bd10b2 0x97c47480b501d9) (w 0x115c0f081e5045e 0xffa05ac587006a 0xedc346422f982a 0x154a255c68f0942)) (q (w 0x232c34dc9f70d36 0xd0c4ed87cf0fb6 0x267c217844d1122 0x1a7e28c803d10de) (w 0x276c34b8b790f9d 0x22441a180af0866 0x1c441a7869f13ca 0x1b0c44d886f06a6)))) (q (q (q (w 0x2be01e88970a32 0x222c22b85871351 0x22644378895015e 0x2344cf803d0d8e) (w 0x1b0c44d889905f6 0x195a34bc03d0d8e 0x195e1f489f70d32 0x1a66448844d13c9)) (q (w 0x201c46087db0cae 0x2bc1a782750a66 0x21bc1a98711064a 0x14644cf86c31136) (w 0xd42057c03d112e 0xd449680eb016e 0x2bc1bd427588ae 0x21bc34b82751116))) (q (q (w 0x1b1c361889b1132 0x2e9a057c99f007a 0x1ab213ac1c70afa 0x134a32bc44d069a) (w 0x71c32b89950166 0x115c01a8c0089a7 0x2bc13ac27509a6 0x1b1c44c886f133e)) (q (w 0x12c4345403d807a 0x2812057c3b7071e 0x30d402f46578ae6 0x77234bc58704be) (w 0x161c12f86970386 0x1c3e00381da8d3f 0x191c32485c90c35 0x1d4e0e181cb0e53)))))) (q (q (q (q (q (w 0x7023cfc28b0079 0xb4c3a441c19572 0xad646982b48e93 0x19841478acf1341) (w 0x217c3bf899a8f67 0x20e623f867b0f8b 0x17f409882510ea1 0x1a8c53282ff0602)) (q (w 0x214c42f88fd0f2e 0x56c58c45fd8cc2 0x4c6098875090cf 0x1dd41f484351635) (w 0x17fc0b48a70911b 0x27dc30086a3183e 0x217c3ed88fd0f2e 0x1f0c1e648a990a6))) (q (q (w 0x2a7447d89ee879b 0x1a8c0cf81c08f87 0x92446588fd1526 0x288c4e5885304a2) (w 0x17e42d786611342 0x234e21989da8383 0xc0412882490d4d 0x1a9e3cb877f05fe)) (q (w 0xc04475c15b1345 0x22c447e87910c02 0x2f943a5899b0eea 0x23ce15786610d86) (w 0x227a47dccfb0d45 0x5a45d649378d8e 0x264e18086a302b6 0x19ac329c65312f1)))) (q (q (q (w 0x2724425466b8cd2 0xbfa425c2b3049a 0x23f43cb86a30c46 0xc12311c85310be) (w 0x23d2182c16904a2 0x1a8c44a88970be6 0x17f447e86a7153a 0xabc330885310be)) (q (w 0x84610888968bfb 0x1a9e0af809901a5 0x9e247ac0b900bd 0x1b546a54979812a) (w 0x261636089849347 0x315a4d4c28b1679 0x197413349c98d86 0x272e22a8b7c84cf))) (q (q (w 0x24224edc65d13ed 0xa8c62149098586 0x278632e89e093db 0x1dba0b7c6d102dd) (w 0x1b04610476f804a 0x10de367843693df 0x12aa3e3c2c30f8d 0xa8c63244ab8dbe)) (q (w 0x28162b68c9e93ef 0x1eba2cbc66f0b2d 0xab44b647af8cba 0x256e2b7895a855b) (w 0x2e2a4b6c5790651 0x1b442984a0980c6 0x7fe32c81fe8a63 0x2bd24d5c65d1355))))) (q (q (q (q (w 0x43e54a0b8516 0x1f7e32c87de8f97 0x215a2afc2bb0abd 0x11ec5e348578c9e) (w 0x1d4e0e38752941b 0x19aa508c0011729 0xacc4b3466b8cc2 0xd16327834492cf)) (q (w 0x165a3b3c4310ecd 0xa2c15645978b4e 0x256e32e895a855b 0x1f7a11dc0010475) (w 0x1b042af46698cd2 0x1d4e0e787528abf 0x259a3efc2b91989 0xfa41a24967848a))) (q (q (w 0xbfc0348130868b 0xc9c44a41318602 0x18945d688f70e4a 0x3dc08485f30c42) (w 0x23f414886a30216 0x1dd43be81c70f02 0x2743a48279112e 0x1a44cf84ef0cda)) (q (w 0xb4c17f830102b2 0x1a6363829b0f3e 0x1a43c788ab1a0d 0x4dc42140698f3e) (w 0x1a943c1812c8213 0xc043a881310cda 0x13bc17f82510492 0x1e7c1698069133e)))) (q (q (q (w 0x15e4237410b8d8e 0x42e14b810a82b3 0xa3c14881a10211 0x25e433689a70d4a) (w 0x22ac14b86c70f3e 0x1e343c7878111fa 0x1a616980690216 0x42619385b1045d)) (q (w 0x21f2034c00100d1 0x1224326410b8912 0x4cc0438bb0845f 0x23ac2fb873a8b63) (w 0x2bcc35186a508d6 0x1e0447e89990522 0x1db43ba815f02b6 0xd1c575866d052e))) (q (q (w 0x416980690d8e 0x18962dd852c80d3 0x1d02326c4a3071d 0x19640e04725873e) (w 0xedc45941c18d86 0x154239dcb810dbe 0x69431345518146 0xa3c133860107e2)) (q (w 0x1e0446588fd0ec2 0x69628c800110a6 0xa3c133860118c5 0x1d063c088cb11fa) (w 0x28e4299808d0c2d 0x1efa30bc8070eea 0x1d645a980f51502 0x1d7c3a086170362))))))))) (q (q (q (q (q (q (q (q (w 0x14640008bcd0f6a 0x338c2dd8c1912ba 0x19840d28a6908ee 0x1f2a30bc6c3055e) (w 0x1d2c1e647418cda 0x16a43d2835900ce 0x6741a18b3f0b76 0x22442b7832513fa)) (q (w 0x10bc22b844d1116 0x1a54176814509de 0x1b0c44780690002 0x21bc44a8661055e) (w 0x205c59f8758879b 0x224463684330362 0x27f40b889e50b52 0xf4445834f064a))) (q (q (w 0x1b0c2a488950002 0x5c64378661055e 0x24b41a880b700d5 0xf340b8806b806a) (w 0x1a54176886f028a 0x223c03488990002 0x19440ce41718a92 0x232c34d83430002)) (q (w 0xd0c28c80010fb6 0x7c0d88cdc833b 0xd7403385750a66 0x6743d287cf100e) (w 0x224438883250686 0x10bc22b844d1116 0x434a82ed028a 0x21bc28c8549111e)))) (q (q (q (w 0x9642ba8cdc80cf 0x6740d887a50f9e 0x224463684330686 0xd3c388832513ca) (w 0x21bc2a4888f1116 0x1524033806b00ce 0x5140b8889b112a 0x434a82ed10de)) (q (w 0x19e44780691132 0x21bc0a28275112d 0x19c000869505da 0x19e44780691132) (w 0x1e9a035c4d3112d 0xb4c09841718dee 0x23f43c889db0c02 0x9dc3ba88b10fb6))) (q (q (w 0x11cc33082af09de 0x113444886c3007a 0x1a54176886f028a 0x514035888f0002) (w 0x434a82ed10de 0x222c44780691132 0xa240e68230833b 0x4c405482cd01da)) (q (w 0x10cc1a189db1492 0x18041a789e51122 0x16842c1806b0a92 0x23f43c8885919c6) (w 0x1dd445881830fb6 0x674536827710e6 0xbb4437814509de 0x2264000803d0d2a))))) (q (q (q (q (w 0x1b0c033888f00d2 0x6764458661055e 0x4c2118c00111dd 0x23f43cb89db0c02) (w 0x4c6429885f0fb6 0x81c5cb87b90f1d 0x19a42e142758002 0x12440988ce304ea)) (q (w 0xfa4239823108fe 0x19c292803d09de 0x222c33082af0d86 0x1a444c819d00d6) (w 0x1a541768145111e 0x1a64169886f0002 0x5140358549069e 0x434a82ed10de))) (q (q (w 0x8c644780691132 0x1ed418f88170de9 0x16841cf847f0a8e 0x10cc0988ce30cf6) (w 0xabc3618001007a 0xb4c34c81ab0cc2 0x1ac2a4851f069e 0x21bc0a284ef0b06)) (q (w 0x1a444c869505da 0x6740d1888b00ce 0xf4330823114da 0xf6361888f0002) (w 0x160401583350f45 0x1a444c8067007a 0x1a541768145111e 0xd42015c86f0002)))) (q (q (q (w 0xd44968965016a 0xbec44c403d88ae 0x226c033888f00d2 0x15c42a9402b8056) (w 0x304c44840678bf2 0x6941b08896816b 0x13142f980b5081e 0x214c47e8a650d46)) (q (w 0xbb40a2802b08a6 0xabc36180010d2a 0xb4c445889b0cc2 0x101a05ac86f112a) (w 0x185c44841318146 0x134c2b7834f181e 0x2d46718cd900d6 0xbb40a2802b08a6))) (q (q (w 0x226c43780010d2a 0x2d644a82d31116 0x2dc1a781c71329 0x15bc30b419d981e) (w 0x33642fe8ce2834b 0x2cc40f42319132 0x9d6144824103c6 0x9d40e188e909e9)) (q (w 0x79c04683030486 0xa441478a39020e 0x2a742f988990b06 0x23f43cb877f0d46) (w 0x114c429885f0f02 0x1a5417681450056 0x198415786c30002 0x24cc0b1427590de)))))) (q (q (q (q (q (w 0x16543d98a711472 0x1a8c54e8601021a 0x23f4148828f14ca 0x2f3433080010f02) (w 0x1b0c5078495055e 0x58e0468408821b 0x11dc08687751472 0x226c3618275141e)) (q (w 0x225c448852505a6 0x114c0ce834d03f2 0x434a82ed028a 0x9d605a886f0056) (w 0x31cc0e182870a95 0x28e408383030486 0x2a7444c85830522 0x1e0447e87970efe))) (q (q (w 0xac229885310be 0x434a82ed028a 0x21bc33082af0d86 0x1dd40b1827c820f) (w 0x41c33d8477021a 0x198415786c304ea 0x224429282d31136 0x6741a681f9112e)) (q (w 0x1a54176814508a6 0x2d4437802b0002 0x45ac8144816b 0x21bc05a8873020f) (w 0x2d6015869505da 0x3ac05b83610789 0x1a8c13e85f3011a 0x214c42f88fd0efe)))) (q (q (q (w 0xbb40a2802b08a6 0xabc36180010d2a 0x2d401a889b0cc2 0x250c01e410d90de) (w 0x33640b1c3db0b0e 0xac229810d19c6 0x434a82ed028a 0x2d4169886f006a)) (q (w 0x11dc45042759136 0xb4c086867b05f7 0x514015845304ea 0x1b0c000869505da) (w 0x2d444d8661055e 0x13bc118410d90de 0x1a54176886f028a 0x58c44d86c30002))) (q (q (w 0x514015845305a6 0xd4000869505da 0x16842a0416390de 0x17f44258ce310fe) (w 0x16143d1889905a6 0xd408681630662 0xbb4437814509de 0x1b0c01580010d2a)) (q (w 0x4c205ac0b51136 0x1b7c584410d867a 0x58e0518b428263 0xbb40a284530fd1) (w 0x21bc01580010d2a 0x114c0b140b5816a 0x1a541768145095a 0x58e437802b0002))))) (q (q (q (q (w 0x76c02f82330acd 0x265405980290e46 0x22443e18897038e 0xb4c336888b033a) (w 0x114c44a81b310fe 0x1a5417681450056 0x2d40d5886f0002 0x114c08642318d8e)) (q (w 0x434a82ed028a 0x9d6015823110de 0x23f45738d5d112d 0x9d423b8a6910a6) (w 0x8c4363889b055e 0x12b408642758056 0xac229823104ea 0x434a82ed028a))) (q (q (w 0x16144a8423190de 0x225c2bf896484eb 0xd413a88950382 0x21bc015889b055e) (w 0x58c11880b50356 0x69443941638462 0x674083806b1122 0xbb40a2802b08a6)) (q (w 0x226443780010d2a 0x2254445889b02c6 0x2d3c086406b85a6 0x114c03585831922) (w 0x1a5417681450056 0x2d40d5886f0002 0xf2035c1631132 0xbb443781450b0e)))) (q (q (q (w 0x2d40d580010d2a 0xf603581631132 0xf422980a30e75 0x51401581631132) (w 0x1a54176886f0002 0xf62de8c0c8057 0x1ae1ea85dd1621 0x2d623183ef082d)) (q (w 0xc02083c4cb1469 0xa2c0af809712d6 0x5162da87b6821b 0xabc1458001020d) (w 0x16bc2b98d3e820f 0xc020b1c2af0d86 0x57c04b819d92aa 0x282a0d2c6c30516))) (q (q (w 0x2f020e0c85f0efe 0xabc14582d705aa 0x11ac04787248463 0x28046718a0f026e) (w 0x22ac468829114ca 0x1e343c7878111fa 0xa2c00086610d86 0x2af216ac2d3055e)) (q (w 0xa2c0af82d7812e 0xd8628f8552866b 0xb56361833505a9 0x7064e481b30381) (w 0xaa01ec1b30079 0x1fb435143c58516 0x89e12a82270442 0x338c0d88be910bd))))))) (q (q (q (q (q (q (w 0x89c2d781630492 0x342c57d82ff02d2 0x1b0c00082d50382 0xf1414e82d30cc2) (w 0xac445889b112a 0xac1e288d482c7 0xfac4fc43cd8cc2 0x16b43dd444d88fe)) (q (w 0xe7c3db44578b82 0x2d44d08a6917ca 0x134e3f2885f14d2 0x23ea118c1ad0461) (w 0x338c47985c30b1a 0x2eec23f84911152 0x19843618069078a 0xac21d85251136))) (q (q (w 0x9145f38a0a89eb 0x307c17f815b02d2 0x69426987970efe 0x134e083828b0d86) (w 0x29a426885ff00a9 0x29943518a9d19c6 0x1e343c788fd11a2 0x95202ac6610d86)) (q (w 0x952299ca9d0c02 0x1f042c7858d0446 0x29a41cf80b50f6e 0x23443f187e719c6) (w 0x14cc432886b10d2 0x307c17f815b02d2 0x41c26981a500aa 0x198436184f50516)))) (q (q (q (w 0xc3416985251136 0xd0c015843b0d2a 0x58c1a681f9112e 0x261a02ac8911116) (w 0x29940ad8169048a 0x1e3c4328c1f05fe 0xf345dd847f16ba 0xa2c00086c30882)) (q (w 0x1b0c19a40b58056 0x223a083c89b0056 0x22642c180b5136e 0xb4c361888b1096) (w 0x58c14e8055081e 0x2d644d802b0516 0x1a8c0ad816912ed 0x1e3c4328c1f05fe))) (q (q (w 0x1984361806916ba 0x2f4a0b1c28b0002 0xb545858893088a 0x58c447810710e6) (w 0xb4c02a828b016a 0x15644d829d0056 0x25f205ac343112d 0x1bfc3fa845709aa)) (q (w 0x56c0b482450e3e 0x2354361830105fe 0x27c413f41078cc2 0x9340d982ac82c7) (w 0x88e5ed8ab2834b 0xe7e0d98561126d 0xcd443982c310fe 0xac14580550d8e))))) (q (q (q (q (w 0x23b41a343cd85a6 0x16fc5a9445787d2 0x230428c8a4b0f96 0x134e0d989a70ef6) (w 0x225a26ac1c70ac9 0x7bc0f684d30d5a 0x269c3ba8781051e 0xa2c1a6887f0366)) (q (w 0x222c4488895052e 0x134c2ed88b289a7 0xb4c1e688990dbe 0x225422b888f0cda) (w 0x154015888b1122 0xe7e169839e879b 0x13443dd83230a6d 0x1a8c3528ae10c42))) (q (q (w 0x1dd43bd88fd1182 0x1b1c33682d3134e 0xd5c1d244d18ae6 0x264c24c85270a52) (w 0x274406a8761083a 0x1c7407d87db11fa 0x1df4458808f07e2 0x299c378803b0eea)) (q (w 0x1e6426881b11782 0x92438d86ff0e2a 0x10ec1828afb05fe 0x115c14b866d05a6) (w 0xa2c1cf86c7066a 0x23c0d8884c8077 0x1a8c50b89a70bee 0x23f4455828f15e6)))) (q (q (q (w 0xec3c6878f0f02 0x12ac44c86c7073e 0xb4c3368297079a 0x222c02a867309de) (w 0xa2c34a830d1122 0x1eb201dc8950056 0xec449816d0d92 0xee448802b0516)) (q (w 0x1df429e87d711b5 0xfa41a3809b1132 0x10ec02a888f00d2 0xec445802b1122) (w 0x93455084f081ab 0xa5c1e2803b069a 0x3ec098889881f7 0xb1425a803b00aa))) (q (q (w 0x4c602a82ed03fa 0x8a40d0801d14cd 0xa3c35180d901a6 0x1e443c088fd0e66) (w 0x10ec08688f10f1a 0x57c14b866d05a6 0x22cc06a4305812e 0xb0c43983050d7a)) (q (w 0xac098887f0bc2 0x1a5418688911116 0x3561e280550076 0x2be2098c2d30445) (w 0x3ec447887f095a 0x354255889900d2 0xf1414b81311126 0x15401588910076)))))) (q (q (q (q (q (w 0x14d42df8afe8077 0x2f74200865507d6 0x26c22081b3064a 0x7bc162810506f6) (w 0x223c445867303fa 0x88412a40d589de 0x286c17e801d01f7 0xb0c439815f01e6)) (q (w 0xa4414780d510fe 0x1e043eb88c10f22 0x1dd43be877b1162 0x2264169866d068e) (w 0x25bc03484410136 0x15434a82ed111e 0xac14580011116 0x2ab402a40d5852a))) (q (q (w 0x34a06ac03b01aa 0x1bca043c08f010e 0x7f40f682c5020a 0x68408688728447) (w 0x88c43f884d0586 0x165411484c9010e 0x266456e86a30d4a 0x1e0447e87330522)) (q (w 0x110c585878d0f22 0x354449816d0d92 0xbb414a82d30cda 0xa2c000888b00aa) (w 0x12ac44c40d58056 0xbb4447896f00d2 0x35400080550d2a 0x55438481248447)))) (q (q (q (w 0x9e455e88730eea 0xac1458011066a 0x101414b866d05a6 0x244404684ad088a) (w 0x12ac44c86c70076 0xee02a822301aa 0x1bcc37a848d0f69 0x1540d089a680ab)) (q (w 0x8a426483bd09fe 0x1a8c35280870b2a 0x2004148899915ba 0x1e0447e88ab0e66) (w 0x1e343c787910f2a 0x5b436484431616 0x19b414b803b1126 0x222c000828b05a6))) (q (q (w 0x6c4589403b8056 0x23f469f89990d46 0x1ce442986230f02 0x198436180010b5e) (w 0x21e196838e80ab 0x15ec1ba800b06f9 0x8844cc40d58696 0xbfc3ba82550f02)) (q (w 0xb5450b815b02d2 0x26a4449412595d6 0x56c3e289668447 0x1e3a182cc1f05fe) (w 0x2eec24883050fbe 0xcb604d8435089a 0xcb40008839020d 0x255401586c30cc2))))) (q (q (q (q (w 0x26c092802b0136 0x1a4361802b078a 0x226c44782d3053a 0x23ac4988054820f) (w 0xbfc60f81c10492 0xac14586c305aa 0x2bec0b48227055e 0xb4c16a8c1f05fe)) (q (w 0xa2c00086610d86 0x225444d81c1055e 0xbec53440558056 0x226c14e84510d86) (w 0x496083803b00aa 0xc1c4ff824b0461 0xa2c361815f012e 0x12bc45041c18056))) (q (q (w 0x1e5c3bf81c110e6 0xa74228812510be 0x41c01d80551136 0x21fc0dc85e28383) (w 0xcc422881c1044f 0x70601d810700aa 0x1dfc2a181ab1415 0x49444c885f0b02)) (q (w 0xcc444d86c31096 0xa2c01d810700aa 0x114411381c10056 0xec08380550662) (w 0x41e098889080ab 0xabc16982d5183d 0x224c0b6889b0d86 0x26da02ac02b00aa)))) (q (q (q (w 0x161c4b441258b0a 0x70644a81b310fe 0x1a940aa84c51609 0x1f5c3c8866b183e) (w 0x1df445884b511fa 0x4344e088730eea 0x1b7c1ed82d30382 0x4444809b09de)) (q (w 0xec015869505da 0xf14034889900aa 0x89e14b842f111e 0xd0418f858706f1) (w 0x1f6c3eb8b8913ae 0x58c3ba877d0036 0x1a740e0809b1382 0x15401582f105f2))) (q (q (w 0xf6c35e842f078a 0x1a5418680691132 0x224c225889107d2 0x223c01d82270d92) (w 0x19412288e28463 0x2ac5948740853b 0xe644e886a70902 0x1df43eb88630136)) (q (w 0xb561f4802b1382 0x34c17e80ad0539 0x11a4594416382c6 0x106c05587410522) (w 0x58c0aa8b05098a 0x21cc335841910fe 0x218c1cc847705aa 0x1f6c4e887d70f22)))))))) (q (q (q (q (q (w 0x1dd43be88b10f02 0x70404d82971382 0x224418683e90462 0x1b2444983db0896) (w 0x1a5421782270d7a 0x15401d83530056 0xf1444a80691132 0x90c4ea4163911e)) (q (w 0xac21a82d4844f 0x16842c38a428463 0xa7628c801b044e 0x89c1db84d90851) (w 0x33c05483db0dbe 0x224406a8897053a 0x22540af82fd0462 0x274404d82d302c6))) (q (q (w 0x1e443bd88c10efa 0xf6c0e089c11162 0x226414b803b0dbe 0x1a5402a888900d2) (w 0x223c1e2800105da 0x10d433540d58056 0x13642f988910d56 0x89c2c383b70c8e)) (q (w 0x55426282fd0486 0x21cc25a85170a1a 0x23f43eb879101aa 0x27043ba877d1162) (w 0x13bc36f83db0382 0x4444809b052e 0xbb41e2816305a6 0x15401d802b0d2a)))) (q (q (q (w 0x35644780691132 0x1542e98b8d0f0d 0x1a444c80d50b02 0x202034c88f0076) (w 0xa2c16b40d58066 0x12b42288b5682c7 0x70602a80690076 0x70444986c902c5)) (q (w 0x24920b1c02b02be 0x226439d86df0232 0x154161887f073e 0xa2c01d806908a2) (w 0xa2c1cf41198056 0x46425588990056 0x58c688889510e6 0x154034867307ea))) (q (q (w 0x3c42628a148383 0x1e0447e82910d4a 0x2e040468a170eea 0x17441c7866d052e) (w 0x70443f82d31212 0x464349868f0d7a 0xac22880010516 0x344443988950076)) (q (w 0x19cc03483f502c6 0x6cc3ae411980aa 0xac0b688950516 0x70608c88930d92) (w 0x70443f82c30e85 0x58c4398d110232 0xfd4339869505da 0x228208cc05500d2))))) (w 0x1e820b1c4ad08a2 0x1a408c81630d2a 0x706176803b00aa 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,119),(1,990909029500379284),(6,125908578640025),(17,99139628415845147576156228),(19,1044962120096227464),(21,8523358232),(24,7969898749689559416977),(29,13422813249),(30,316951038063984563171021520941),(39,8117490718327281238169),(42,16912474177),(43,222654191878160),(51,886403455877045606088843010118),(52,14228119617),(53,72846082657519208192385181),(59,127558718095509),(65,103367511405016790553763859),(67,1053962173867958469),(69,15975249677297043800083),(72,12544200349672429264915),(87,9445872508951871627482),(90,126449676263495),(102,572019281593049113),(106,7674750854956036792460),(111,6494001601654664929431),(113,127006546469017),(116,139104396050661),(125,4132291373084822454288),(127,999920078253449373),(131,64682217259262285082722329),(132,7221379652282700511306904238661652),(133,844313795997921729416268087325),(134,38688024583653880494268441),(140,15301861441),(146,15369674953),(150,792376530542399082087993245727),(152,38386973832963681686061081),(154,2535571103425136322890264287133714),(159,130869688240410236721250326),(162,2535581007852477025574502607257628),(165,12819071131),(171,85837127663781255980458004),(172,139103724937389),(177,1139536614907355337),(178,972888033719287908),(181,1139539913710534820),(183,96718234970215894344990737),(184,153138881615814674),(185,95668048961686),(186,106114550341789),(187,123706736386205),(198,88520954880096),(203,1008911880453062808),(204,279804977834505925314868682781),(206,38688024583653881836470292),(210,38689795646728091461722137),(212,15975321743688248623139),(222,129757741752493),(224,120958896562241),(228,103065280062715770543317030),(234,140754602934465),(244,95668317429913),(248,14610226672128756006928),(252,15504023750),(255,1022577162761933733861903810598),(257,116554742833239),(264,1876070),(269,71335257280263116025077900),(273,1008875041712513049),(277,4686035998007800537148),(279,6916581478613796245965975121559581),(282,15704875175),(283,105014837387408),(285,4612127416275209486372),(286,1445702213657100313),(297,1876169),(298,4132291374184401190928),(300,812168458712623150095024029720),(301,132503030833310),(303,16174686366),(307,13208332683068834390054),(308,9445818464105129156753),(312,119311441272928),(314,125908377215140),(340,1711438235534368797),(342,4722659243236119519257),(346,97021019953573890250776605),(347,972882534013804694),(366,106114013495441),(370,9445881489758954569872),(373,118761551339668),(377,9408812373320561533072),(386,3568293477107776284615426003326193911193772057),(391,1044949476249747621),(404,127558852223126),(407,127558718431405),(411,8560320691627646886052),(418,59485244981182859578362135917439287330),(419,169330495463449),(420,77380587593335930925744304),(426,38388006967746293205270566),(432,108203214782565496453390406),(434,15571148976),(435,106390194929471083826782225),(437,8597182656227613221065),(438,1044945627421900945),(445,16980516964),(451,222658218901580),(460,12544182333624451440660),(467,1080978822957408400),(469,22971250973315866709590029),(470,1148548761561784510),(472,125907840041101),(475,139104396091610),(485,108206203191132585085124646),(487,9445746392767196111008),(489,2596457951153642117196160751337520),(505,14647120165776485146642),(507,1427417854162540877768793094209919576348852245),(513,707149264204210312),(520,3394597273063037272083),(522,15436791927),(539,96718677692073663508447261),(550,316950433490335737471323045908),(555,3726634162791054319641),(567,139103792046253),(569,4722938508747502714909),(572,68623991745297986480025215896327479366),(603,58490393022864028869547974510629879831),(608,1135030266232471708),(609,911162558709718157058575507504),(615,10330613577174810304534),(618,15571148998),(632,15369551974),(633,972894627769270408),(641,1148550411634393254),(647,68010268680586249578479773),(661,1153061708313092311),(664,279804977834492407918379769892),(680,972894628239057041),(683,15504023688),(687,38388006895683750492110877),(689,38690312209626245336793133),(691,130857387606182),(698,1531272257522401299),(699,1085497818029531354),(713,13134581738870691110980),(715,15495773987504701325357),(721,963886881912397913),(728,387334858533429264),(737,33853944816854227697106988),(741,1085497816955584685),(746,140204712665276),(747,77380144830940816776495277),(756,1135039063399366828),(757,1148549312122929356),(760,2535519103596072255525511036608534),(777,15369576612),(783,279805582444985181619504750612),(786,107599010100150317097787460),(787,25291384963090),(788,309521886228271401866434674724),(795,15503704214),(805,871570238670763887947879743520),(806,1053966022695551133),(809,56494705144215067146147939322301743124),(811,2596457951153642076651117640908836),(815,1148557009174143198),(827,106114550341785),(830,21270183535850636224070942279229472816),(840,911162558709686628011282538541),(843,1085478022793167006),(847,132504641372318),(848,216057055059986),(851,693273021504083733080027897878),(852,96768768639112),(886,450384154476167186),(887,213862125879372),(888,26374062098),(889,3320567072149603573778),(890,26642497554),(891,26910933010),(892,220459195646028),(893,217706389553168),(894,27447803922),(895,224853215133712),(896,765084727195193116863389728804),(897,14020660473501349281852),(898,3514653),(899,3547417),(903,96768164659349),(905,139104396042469),(906,3219725),(907,38690312263668338602213421),(908,213858098855952),(909,215507366297616),(911,220455168622608),(912,15237465491538748669987),(913,11611193489),(915,14757800630218742456338),(916,5192925808548235067940539735605422),(917,3252503),(918,11745468552),(919,19608019702233996458672799008914849812),(921,3449113),(922,99437395542479395497361416),(923,115153431089379335219609608),(924,114852675792889672457035836),(930,3416349),(933,216061149134924),(934,3547421),(935,15052948535398095282194),(937,77380624540868922469310629),(938,1052287421288860518264385323050),(939,124826092376219787239112746),(941,3252517),(944,1860053724232958034),(946,139103590629589),(947,1531277205459083293),(948,3481901),(949,3547437),(951,1031432077344669841),(952,17114341437),(953,1139536612960870564),(955,18135953473684626538135560),(956,1153061708514517214),(959,3547445),(960,3383611),(964,3547451),(965,576529479028211732),(971,3547457),(972,3219805),(974,3252549),(980,3449161),(981,3481929),(983,1022572628662875835702933266454),(984,34156065550755547924627469),(986,217710416576588),(987,32040076413534074370097180),(988,1878068122742440018),(989,224307486343244),(990,1896082521251922002),(991,1945622117152997458),(992,7707625168552931266524532009476126),(994,1715918191299330073),(995,140754468315293),(996,1927607718643515474),(998,1715926987392352291),(1000,1153060608667246805),(1001,3449173),(1003,3514709),(1005,3383639),(1009,3514711),(1011,3481959),(1013,119697676243873786583547933),(1019,936845490254913676),(1024,3514721),(1025,130306423758996),(1028,3416421),(1029,3449189),(1030,3121509),(1033,21270041536699583039492975144288698416),(1036,3481969),(1040,11879686302),(1041,192967377928208),(1043,77077913394053208400593041),(1048,37783101318059661837344798),(1049,77077913344507014825640081),(1050,2292179711696774761222180664901661),(1053,1144046262788399278),(1054,23555489810),(1055,71333744593204226374762653),(1056,1660400640111547662352),(1058,140754602672223),(1059,631425893338373153313953128604),(1060,139104127500461),(1062,3910916933401425756178),(1063,32156938825935116556159698609514964321845406597150),(1064,107598567364772951415431204),(1066,309519165960682791220285775897),(1067,945851177082421079851427061822),(1072,3137845),(1075,1783461189653897241),(1082,97314295775276),(1083,881473760608337893934381047852),(1088,16912842813),(1089,3219739),(1091,324277866076438537),(1094,93393873388691400723472406),(1103,96718788444595699803684909),(1104,1031445275444158665),(1105,871548476862213607912668135453),(1106,871548477452536439868466921501),(1107,139103926198429),(1109,3416373),(1110,9445818464106941522065),(1111,1711438235534458940),(1112,3449141),(1113,1153060608667295957),(1114,477431043625074706),(1115,139103926231261),(1116,3416405),(1117,1148522921024913564),(1118,140754468479133),(1119,139103926198485),(1120,3481957),(1121,2924853),(1122,47189460020233070923902793477261525008),(1123,104464209068176),(1124,1148544912935215270),(1125,3383655),(1126,2941285),(1127,77380144799411771899379857),(1128,3416445),(1129,12544240881519320178708),(1131,3121461),(1132,1085495064686436497),(1134,1387177411485302829),(1135,871548477895258300936769241117),(1136,108858161438793),(1137,324284463951511561),(1138,16175112405),(1139,77380661380305079072645321),(1141,1765446791144415257),(1146,118209178165392),(1148,124825944802264998271008806),(1150,3383679),(1151,1414215503333277756),(1152,871548476862227118711416299549),(1153,3137905),(1154,968391031363502228),(1155,125733007899171268701061152),(1157,2596457951153051749319410840993824),(1158,97021019827457707723063328),(1159,2596457946921626782605488106635296),(1161,871548477452536439869004161056),(1162,131950053400641),(1163,103670111691204286262673440),(1164,3911115109377417396240),(1165,61147084234342491280401618561539637278),(1166,871547570758171727247049990169),(1167,102762421323925919114043412),(1168,21270224100671354684636769964616515664),(1169,119310501748822),(1171,1062977070777934025),(1172,119310501748820),(1173,119310501748832),(1175,13134568225872584286281),(1178,1153060608197230765),(1180,12544177830023884120084),(1181,18777313062001057649614182724296507412),(1182,3023205),(1183,12953460894),(1184,2596457951153457424542452978843660),(1186,12819243169),(1187,871548477452536442067221741593),(1188,12953444502),(1189,2924885),(1190,11400556267445663858724),(1191,140754603065537),(1193,871548476862218111511825719321),(1194,176475643248660),(1195,1032479775274921298433713315860),(1196,1711438235534327868),(1197,32644797613785568709779494),(1198,114852675801898520173576237),(1199,8377618127575923848278317246087186),(1200,1040450275608436886),(1201,1148557009375518910),(1202,127558852313224),(1206,127008962191510),(1208,316938342129071137593569312793),(1209,187470759362580),(1210,132506520494216),(1212,1387155418501283859),(1213,14056995514745554264126),(1215,106390194929469434022330395),(1216,1148547113099509926),(1217,15237474500387270852643),(1218,14093884498192760496190),(1220,1153061707440644286),(1221,1148557008301646014),(1222,16175145060),(1223,911162256478263253401684680784),(1224,3121493),(1226,118758397124758),(1227,16175145062),(1228,1414200106143940650),(1229,1387155418501283865),(1230,103367511432038939215175702),(1232,14020102026598940508220),(1233,1148557008570163405),(1234,111225344855152483302383633),(1235,169329153212452),(1237,272378244514514779922241994774),(1238,77380661380308376332140718),(1239,314474553079800153585719148592),(1240,85770296336469),(1241,95667780509840),(1242,1013430327178879174),(1243,15571132629),(1244,1040457422299799716),(1245,122607426191521),(1246,1153027620230865041),(1247,1387177408465313828),(1249,1139531116543770772),(1250,2535603290470620526492734053548057),(1251,765085634516765142389776416804),(1253,14295834777),(1254,2535571103424988528257444377485330),(1255,7708197100478522779962659396091940),(1256,3514649),(1257,14631002263),(1258,9445818463005819084976),(1260,102762421346446116274118676),(1262,102762421346442267177754649),(1263,12544240887016878317597),(1264,31133566489239492302782484),(1265,107598567396306945705582628),(1266,118761685827737),(1267,871543943390394556651951104032),(1268,114852675792889670980509756),(1269,196266852384788),(1270,563009333223522324),(1271,14020097521897922068509),(1273,2361403943108284235792),(1274,2596457948433374528592112544874544),(1275,4722929486155085021209),(1276,2596457951152867254853227287904276),(1277,2535603290470436162648534027829268),(1280,169333179744276),(1281,12544339963460102823956),(1282,38387564200851428122165293),(1283,463925193485156370),(1284,2804112281281264459785),(1286,2596457949944125916191783693893692),(1287,208915800236124),(1288,2535603288355037357266215996194836),(1290,1139532766214004890),(1291,169329153212436),(1292,154485410693140),(1293,26598581893029859986407432),(1294,29319587342394054225895432),(1297,38388006967746293205008420),(1300,27808540860944496229548052),(1301,1153060605781328045),(1302,18135953473686825762734088),(1303,19608222541185615862841066156418711620),(1304,1148550411634417862),(1305,8449622213886928822429),(1307,103367511445551387431854150),(1308,169333179580436),(1309,132504641388689),(1310,15839592677),(1312,32156158419647349106226666402746739451501127868436),(1316,103367511405016791560798230),(1317,13134568225872584187940),(1318,7674638256168789745804),(1320,972895727750684808),(1321,17114325136),(1322,12953575568),(1324,995415928669397190),(1325,131407546106060),(1328,77380661380310575825158317),(1329,77380661380308376802107568),(1331,3209940653101696606224),(1332,14020102026598940377148),(1333,111229993524735998929010736),(1335,1153061708111863998),(1336,38387305910397901178519568),(1337,8892375604548789969060),(1338,972888031169290388),(1340,1148548761964437694),(1341,139101174472732),(1343,1391679359228018714),(1345,1715938532398694426),(1348,2596457951152682773895092763861012),(1349,8781690615065086386346),(1351,77380661308244735987212448),(1352,7708157487304587147752997806112788),(1354,1148550409084076192),(1356,1139543211641413805),(1357,108203214751036998446268454),(1361,1837526928593756245),(1363,14093889002892973367358),(1365,12544222866021097381913),(1366,139103322169557),(1367,38689795687281382587236397),(1368,1080995318115123374),(1370,139104127590618),(1373,2941237),(1375,1153060607123366045),(1376,4722659247634971361300),(1378,66498963705985443453706380),(1379,1153027620096811168),(1381,49848240565023718490065164868501340176),(1382,103371385356380809277882390),(1385,141304359002208),(1388,584378428267158789278670364817),(1391,12544222869320035377172),(1392,13134590746069945851940),(1393,115457138711704186299146334),(1394,1153060605781188768),(1396,1783487582161379418),(1399,3791513271771204167115181568139420045926440980),(1403,12544213862120780636180),(1406,7099685189522523655457626275430420),(1408,11543552037),(1410,77380144799411771899715744),(1411,77380144799411771899748512),(1412,1153060609002873052),(1415,6896781870461943987624692746223641),(1418,15054074455646171471892),(1419,77077913403056559029412000),(1425,792320313167218020418461048849),(1426,777511578442912554933228371986),(1428,454917994230415378),(1429,1153061708514549982),(1430,59489889687644719326815724927050891286),(1431,15237560108916996366418),(1432,15385134061506068652051),(1435,2596457951153457591195981700079636),(1437,12544200349122673451028),(1440,20771662155537440301522509057554415676),(1442,2596457951153642117196160751501372),(1443,115457138711704186097770583),(1447,128657961754837),(1448,21270224100671354795375788899416391760),(1449,477429394827739170),(1450,77380661308244186231382176),(1451,14765719765),(1454,1878047777884667929),(1455,9482761482503406125212),(1456,4722749324576260620313),(1457,3579051192006134145032),(1460,1391679362986426450),(1461,2810197),(1462,292182262422707962826025648148),(1463,140750441906333),(1464,4685981958111478079561),(1465,9408920472909785120959),(1466,2596388618048038948790389746933780),(1467,348491517696937058418797138045435510128672),(1469,107900983327660189825146950),(1471,102762421305909871135760404),(1472,1139531116745236628),(1474,114852565058374337016070204),(1476,103367511432038939215175750),(1477,2804112281281264484365),(1480,871548477452536443167740338208),(1481,1153027619090079901),(1485,115154907121677145612157008),(1486,2596457951153457591200931113533520),(1488,2596457951153642076648368861839408),(1489,846773498647257245),(1490,15570870438),(1491,15570616469),(1493,316950433490362758519331454996),(1495,14020102025498623565884),(1496,3173047162755119988752),(1498,14020097521898996203580),(1499,65289410742128095838478472),(1500,1022575349041117874897105289234),(1501,316950432383517580598922641433),(1502,238048294404116),(1503,140754602434719),(1504,762589200153330989307521081360),(1506,32040113316027771239383056),(1509,980563363789814067391758082108),(1514,1387164214594306083),(1516,943340837526266554574853783568),(1519,114852675801898520979218492),(1520,1153027620231053345),(1521,792319407653467450361688490009),(1522,14020102025498220527661),(1523,6247130727656087513950657225891856),(1525,127554355789863),(1526,9445818464106941120593),(1527,1153061708514517151),(1528,1148550411634614487),(1529,1148550411634647238),(1530,140754602696892),(1532,72844717400282326107455628),(1533,140203907358895),(1534,218259836411922),(1537,972864940955304072),(1538,972865491113812104),(1539,1044931881580167207),(1541,3099395317541934219282),(1543,118211795796121),(1544,106114751709337),(1547,1032474637598514423531754258452),(1550,11585104751532018212890),(1551,96718788228421268288045081),(1555,765085634516693075998571724820),(1556,118757994471574),(1557,1153060609002922172),(1558,1153061707440677054),(1561,3501339510450383841171593301493163063425253392),(1563,1044945626281050265),(1564,108203214796077944535818278),(1566,14056991003448674394150),(1567,115759370166609492054605869),(1568,1144045712898310318),(1571,13208440776058035019814),(1572,9445818460806795624557),(1573,13134590746619634556964),(1574,316950433490434824910536146980),(1575,15369576624),(1577,316950432383517580598922477588),(1578,7121298999746992914589),(1581,2596457951152719667388187985289241),(1583,1153060608599883949),(1584,125908041670854),(1587,8560194582591138570249),(1589,66497856833787026402918545),(1590,534836342184368728903346888740),(1591,127555161399432),(1592,15570673809),(1593,15570698406),(1595,7859236303493766676616),(1596,1042379669217645936607092088889),(1597,1013431976647172250),(1598,1387177411485212692),(1600,4169428086949341929492),(1601,2924887),(1602,108313707856036),(1604,115457101809206640400670814),(1605,107598235323386772274618404),(1606,32040260867454665727688722),(1608,1085496718383685796),(1609,129757741654212),(1610,792315780876008606474164346905),(1611,71335257226218820917821580),(1612,127556302176401),(1613,1603343596663906349),(1616,2892085),(1617,122060220711079),(1620,129757741752484),(1621,129757741752521),(1622,14430052454),(1623,1049460773398061206),(1624,1044945627422122150),(1625,117658549944471),(1626,563005484932898836),(1627,1062952877965025437),(1628,4612140935321770893332),(1629,77380661380310577234706608),(1630,9445818464106941358256),(1631,37178638394745397732147213),(1632,1153060607928795293),(1633,500916914047733689173549862551594715021325),(1634,229252201381908),(1635,141295700803680),(1637,140754468577468),(1640,130307497607341),(1644,138554573095021),(1645,10201243669),(1650,693273020692386448246155976724),(1651,4807248026498936325304257583120444),(1653,111230657539967009063501872),(1655,238048629948452),(1657,7121298999746992775321),(1658,114852675792889672456699949),(1660,114852675792884723245228092),(1661,1724925390554071065),(1662,309519165997558260570410696731),(1664,316950432567985021336018157593),(1665,224852409786389),(1666,12544763301824874299460),(1670,1787976333079535634),(1672,121504357056540),(1674,127557375934609),(1678,1031445275377049801),(1682,15827761325539907411993),(1684,633902377437140877206304964765),(1686,1148550412170936464),(1687,1153061708514386064),(1689,1148557009375502556),(1690,7707632599821125141878369209851922),(1692,1148541614467752134),(1693,1148541614333411414),(1696,1153060608532979900),(1699,9408979020804788035797),(1704,77379554490086765215948960),(1710,15504023765)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1453084 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36427e835118cd 0x6ac39988011372 0x325415687910f2a 0xaac0b68331049a) (w 0x41c4494227812e 0x1a408c81630516 0xaac015803b00aa 0x34743448caa820f)) (q (w 0x1540348119020e 0x2ad465541078076 0x46408381c1094a 0x41e01d805500d2) (w 0x34740e0c16b117d 0x4c408688910356 0x1b24161887305a6 0xac0b1828b1126))) (q (q (w 0xcc4083887f052e 0x46403480550076 0x249c2c086e88057 0x21fc2f0802b126a) (w 0xbb408c8163020e 0x1a402a803b0d2a 0x1bd40d689be8057 0x1565b48a008077)) (q (w 0x2662034c06504a9 0x19944f4410783da 0x4662488cf8821b 0x4c666389891121) (w 0x8c64498a791121 0xe3c25980491589 0x1824302817700be 0xb4e12180d4853b)))) (q (q (q (w 0x35622d825f01a9 0x1ad461684e10539 0x13bc66388990d6e 0x24643e08b22853b) (w 0x34b216acbaf0232 0x1b6435b86b509c2 0xbc6626889485af 0xbe60bb84b3119d)) (q (w 0xbee1c783911231 0x4e609781390e5d 0x20ca186c4ef0261 0x5dc1ea804901aa) (w 0x2f41c7887305ae 0x13844c48c2d07ea 0x1ad430286090d6e 0x2eec23b84930db2))) (q (q (w 0xb34015830d086a 0x12644c82af0516 0xbec331851f00a9 0x3561c583890002) (w 0x1f02097c12f19c9 0x216416a430d90b2 0x434157828b0f22 0xabc1a388b110b2)) (q (w 0x12602482cf05a2 0x4c209cc13d0271 0x28a2098c4ef0056 0xe3c16780d508fe) (w 0x181c3028061112e 0x1ad4616889905ae 0x4c421a83e90272 0x404d82af0d9a))))) (q (q (q (q (w 0xa2c16680490d7a 0x3560e388968093 0xac44e80490445 0x442098c89b0093) (w 0x2e4447142d58912 0x1fd456f80d909ae 0x262c449432d8e3e 0xe7e0218218866b)) (q (w 0xe963698c2d015d 0x22421dec6d51981 0x296c34643c5866a 0x20bc31643cd9996) (w 0x167411c86148833 0x176425e868a891b 0x129641184d68933 0x1a3c34684a9076d))) (q (q (w 0xac19644a98da6 0x1f5c4e8809b0516 0xcb60b6877d1002 0x12965c8801d0949) (w 0x4c212dc25b0101 0xcb219ac2cd066a 0x4bc1a38ac100ca 0xcb604d828b01b2)) (q (w 0x2cba255c28b12e1 0x1dd455188970cde 0x25e41f6841112c6 0xcb437f8bb11132) (w 0x364255822500ca 0x26c166812f01a6 0x286414580010262 0x96a097c28b0136)))) (q (q (q (w 0x126402282c5032e 0x2f406c801b079a 0xe3c1ec84e71316 0x1adc27186b50c0a) (w 0x1b4444c8a191a5e 0xb34176812f0d7a 0xcd4098809b0516 0xf12097c891052e)) (q (w 0x5b44494225887e 0xb340988225025e 0x4bc4c58890825f 0xa4a097c131059a) (w 0x148c0d3891908d2 0x1bfc1cc8b150ec2 0x1943c087d714ce 0x2b043ba877d1452))) (q (q (w 0x34c06c82cf068e 0x10d400083e90272 0x96e04d828b025e 0xa2c12d8b5d0e61) (w 0x153c2e2852e84b7 0x18c41287210412 0x22d448c83870362 0x1d843378671051a)) (q (w 0x2c2444b88950a32 0x4166861d12c6 0x21fc0d9820c8413 0xa3608282c31412) (w 0xa341c785e50589 0x16842cc8ab5112a 0x224c616868f0d16 0xe6410488990da2)))))) (q (q (q (q (q (w 0x1da446084771712 0x286c51487db0fae 0xd1c3ba877d0ef6 0x131439780ab059e) (w 0x1af417b86b70d6a 0x12416682ed04b6 0x41f481390262 0xa2c097809b086a)) (q (w 0x69c5334209852e 0x126c3b084690526 0x1f5c4ce8399162a 0x28a43cc87810fb6) (w 0x23ac37f87750efa 0x1adc26282cf068e 0x12416688930daa 0x41f481390262))) (q (q (w 0x26c145812f086a 0xbbc0b6816902be 0x179434540498412 0x16c2098c4b1025f) (w 0x1a9c088811300c6 0x2640af87070e9a 0x4e6015889c80c7 0x18c06c40498092)) (q (w 0x442031c0990e0e 0x1a9a104c15f0132 0x255c449425b8e66 0x934663428d9136) (w 0x4343e042ef90fe 0x12cc583410d8232 0x4663598605071e 0x144a17bc43f1125)))) (q (q (q (w 0x128c08c432d8766 0x262208cc177119e 0x46452943358d7a 0x224426e833505ce) (w 0x1b3c44986bd10e6 0xd7208cc6cd1132 0x23d4216435d8e6a 0x233c1828255043e)) (q (w 0x2eec23b847f0922 0x1b6430e834f0882 0x5a40aa82ff09ba 0xd1a10fc0490602) (w 0x87a1c3c78f1156 0x4641c3830102b6 0x87e44880491116 0x20cc1e2ca5305ad))) (q (q (w 0xc0423b815507b3 0x116c21a80491776 0xfd405e821f081e 0x2ac33a8bb88823) (w 0x107459d839915ee 0x1df43ed87d7082e 0x222c1a183470eea 0x10d41f48411112e)) (q (w 0xe1c000809b043e 0x22643e2810c843f 0x2454180815b05fe 0x87c086c23d0092) (w 0xf6c26e8d50843f 0xdc4324423d8db2 0x29841c7806b0bba 0x90c439830510fe))))) (q (q (q (q (w 0x136c1ed851705fe 0xc040aa86d9160a 0x11dc23f84910092 0x8f444884351776) (w 0x1ae024830102aa 0x1aa182c6d911cd 0x294a035c09b12aa 0x224419a823d030e)) (q (w 0x1e6c195423d90e6 0x15428c851f0dde 0x24e41cc847f0cea 0xd1c3be87d71676) (w 0x225c11e83e9086a 0xd4c000809b00d6 0xf6210fc10d043e 0x2d8211ecb1708b6))) (q (q (w 0x2eec23b823d02aa 0xfd405e888b0882 0x87c303806b0092 0x1df4692889480d7) (w 0x222c1a6834717e6 0x1ac08c83e9081e 0xd04518423d843e 0x55428984c5082e)) (q (w 0x90c59d82fd08ee 0x298c3ed87d70f22 0xf6c3ba877d1162 0xfa411e8435068e) (w 0x404d806b0232 0x43410f80490db2 0x156333805480d7 0xde2035c06b0445)))) (q (q (q (w 0x1ac44d410d8066 0x466242891e80d7 0x307a10fc1b313c5 0x233a111c16d0da2) (w 0xe9452984db030e 0x1a2c2e48499071e 0x19c4329423d896a 0x8f444c43358cde)) (q (w 0x23fc63d423d80d6 0x10bc1eb838f066a 0x197c28885130b32 0x19cc4c584dd14a6) (w 0x24621d2c4b509de 0xa440f781eb08d2 0x2cec1cc8335051e 0xe9444883e9086a))) (q (q (w 0xbf40aa815b02d2 0x19cc024887f049a 0x1e043eb879109de 0xd1c3ba877d1162) (w 0x12d4161868b047a 0x21cc04d806b077a 0x45408b82d2847b 0x18e423a842d069e)) (q (w 0x138c17e80a90c0e 0x34bc0b684cf0a56 0x12444c8893076e 0x1e444e8868b0d1e) (w 0x1ac1a3877d1162 0xe646194335847a 0xbf403280ab015a 0x2d8c2678adf07d2))))))) (q (q (q (q (q (q (w 0x21fc449889102da 0x22c43c887810092 0x1df43eb809b13a2 0x2b61a3877505ee) (w 0x1ac34782c3066a 0xeec0404335847a 0x131400d824309ee 0x47459580d905fa)) (q (w 0x229c697816d0236 0x11dc44c88930952 0x46c3e380ac8237 0x33143c787310ffa) (w 0x26c11e82f7066a 0x224a056c04900d6 0xd1c45887910446 0x8f4056811b8092))) (q (q (w 0x1b4c44c40ad90e6 0x2b436a811b023b 0xc02035c28b00d6 0x263441340ad856a) (w 0xcb208dc5a10b7a 0x32f435c8641128a 0x8f61ea86070afa 0x2441f58d0d03e1)) (q (w 0x55c35388b907f6 0x1e043a28733051e 0x1243c6878f0f22 0x55e33384930132) (w 0x86c43f8cb51319 0xd3a10dc2430c92 0x11d215ac42d195e 0xcd626e832d8202)))) (q (q (q (w 0x44c054825b0e8d 0x86c3248037056a 0x124c04c815f0486 0x44c1d1867e8437) (w 0x1e3c0ab874511a2 0x199c249809902be 0xbb4164821a82af 0xa3a10dc89b020a)) (q (w 0x217c3c080630442 0x86c2d0867f10a6 0x57c024815705fa 0x199c030840f0926) (w 0x1374595806b1136 0xf844c482e717e2 0xa1c51d41579a5e 0x10bc220888b0852))) (q (q (w 0x13744c48d2f02ae 0x27ec1d18bb882af 0x105444b866701ee 0xfa42f880ab0f9e) (w 0x1d3408984350412 0x55c4488b3b0fb2 0x226c24980991132 0x27ea10dc06b02be)) (q (w 0xf8433386450b42 0x86c30386b514a6 0xbf4121843507d2 0x224459d87d90f2e) (w 0x124c04c889902ae 0x124035815f1136 0x2bc250833482af 0x13744c58b2b05d2))))) (q (q (q (q (w 0x116c187869e8437 0xba431a86390a1a 0x136c616868b0d66 0xd441fa80bd0942) (w 0x22e459d42218436 0x191412182fd0f1e 0x1a2c30283e108ee 0x1241db80af078a)) (q (w 0x86c448809902be 0x882057c06b020a 0x55c05784db0ef2 0x2be03581051132) (w 0x17c52986110d69 0x251403a81e282af 0x1b3433380ac8437 0x2b60af80491136))) (q (q (w 0x1a9c10482490b61 0x1e3c398870505fa 0x1241a38cc50efa 0x1a2c23b809902be) (w 0x294c30a80610b32 0x13744c586b305ce 0x2bc056861d081e 0x4c4162420980d6)) (q (w 0x30b41e682ed071e 0x11dc51442218d6a 0x8842cc868b04b7 0x2b404c81050d6a) (w 0x22441f4806b015e 0x6bc44342218412 0x20243998c4b01b2 0x1cbc3c787910156)))) (q (q (q (w 0x187c12684c505fa 0x185444a887f0d66 0x1241c589a30262 0x2b430e809902be) (w 0x105444b806b015e 0xb9c104889107d2 0x6be1108a5300c2 0x1ac08284db108d)) (q (w 0xcd455886b2866b 0x1a3c34585a1035e 0x1ac05780ad0c3a 0xfa412d822105ce) (w 0x1ac04c82091122 0xb140db8218835f 0xe1c17e420985da 0x1bc104868c8443))) (q (q (w 0x18542cc859d128a 0xf7426e86b30a2a 0x222c44882e714a6 0x10bc2208435044a) (w 0x2b430e8105035e 0x305a0d7c06b015e 0x222c3c78573064a 0x1434126844b05fa)) (q (w 0x4c41eb889510fe 0x1a2c2d084dd1346 0x824196838e8413 0x182c4c58a5305d2) (w 0x182c45b84dd0d66 0x222a104c4dd0d66 0x22540ef84570afe 0x84c0ac81c70036)))))) (q (q (q (q (q (w 0xbb412182c51436 0x88404c815f020a 0x824448868f0d16 0x26405780ad035e) (w 0x124035810502be 0x82444883e904b6 0x2640af81050092 0x6bc03580af015a)) (q (w 0x1acc25885ea82b3 0xf7426e89b50a1a 0x222c4488a530696 0x10bc2208435044a) (w 0x2bc05681af02b2 0x1e3c21b40ad80d6 0x264024889b051a 0x52c35b40af9126))) (q (q (w 0x1a2c1db84e308ea 0x20400d8a1a82b3 0x138c25f83a9076a 0xbdc04c815f07ea) (w 0xbb408280bd032e 0x1ac05688991a5e 0xda432441af8486 0x10a421682b508be)) (q (w 0x90c05e83f50506 0x15720efc0ad0d6e 0xde41a0800f180e 0x193c445803305a6) (w 0x100455589dd063e 0x146403187d9103a 0x18d443f8895048a 0x77c2ed85d30c72)))) (q (q (q (w 0x90c0d786b30be6 0x65c17b809902be 0x224c24482ed017a 0x564697840f112e) (w 0x41405680af1132 0x255417e406380d6 0x2640af804900c6 0x264514406380d6)) (q (w 0x2b4449848905ee 0x18c44883e900d6 0x15f45f684f680c7 0x22544ee87d30ffe) (w 0x12244d6888b0e26 0x1acc262825f0c0e 0x258c3038bef05ce 0xbdc0af889900c6))) (q (q (w 0x1ac05680af1126 0x18c368819c80c7 0x2640af80491126 0x2752031c06b015a) (w 0xa2c03140ad87be 0x57c024819c80c7 0x1ac14586bd0132 0x1934467404980c6)) (q (w 0x2272031c17705f2 0x62024c02b0092 0x122035c025036e 0x1bc0914049852e) (w 0x139407f4099824e 0x3fe0d98c4c815f 0x2374091c8c31495 0x225c44a85bd0366))))) (q (q (q (q (w 0x161c2be85831116 0x6762bb8826832f 0x30b416b860504de 0xc7c29a41af8d6a) (w 0x8260d98a4a83bf 0x23c01d42138b7a 0x122c3da803b84f2 0x1eda110cbe50d02)) (q (w 0x2ebc3178665072a 0x1e4c46888190cf2 0x89648783070f1e 0x28cc6ae834f084d) (w 0x233a12dc44509ba 0xa360c388ad0d62 0x18741e28583053a 0xb3c5f342b58d2a))) (q (q (w 0xc1c44f89a702d2 0x1e043cb877f025a 0xb5e33c885310be 0x226448a85b7049a) (w 0xbb41638667056a 0x224c43f889b0566 0x16dc33382d6856b 0xad435e8cc705de)) (q (w 0x21fc44d82b30d2a 0x22ac4688220856b 0x32544e2878f0cca 0x1b3c15985b7049a) (w 0x1c6c04786a08443 0x1dfc0968a01134e 0x92c12287810f2e 0x19e44e2885310be)))) (q (q (q (w 0xb5e33386cf0566 0x1e043c8812d1231 0x242c3ba88b108f6 0x9141038bc5134e) (w 0x199c36782b30496 0x2262096c5c10b5a 0x223c15a822111ca 0x81e43f889b0092)) (q (w 0x283c0d58cef10bd 0x88444c85831922 0x129c449838f0d9e 0x226c23b84af0972) (w 0x21fc1038049111e 0xf140cb828c840f 0x1af43668915053a 0x269c45888590cf2))) (q (q (w 0xbb444982c70cce 0x6cc2de82b30d2a 0x16f416b887f1136 0x21fc44d8207112a) (w 0x12bc16b8892832f 0x65c2de8049111e 0x21fc44d8207112a 0x7e45b9865e832f)) (q (w 0x17341a684db185a 0x22cc12d8163156a 0x58e25d8d330daa 0x225c1e185710c65) (w 0x81e68e8d5d1116 0x130a092c12508b9 0xcc429f888b0ad6 0x6ac5c08407156a)))))))) (q (q (q (q (q (q (q (w 0x1b4456089a7011a 0x299c2fd88968443 0xf0c00e81f90c5e 0x76448888b069a) (w 0x2f410381250441 0x1b440b6824d0976 0x1e4c40c878f1156 0x12444782ab192a)) (q (w 0x1fbc24e41259126 0x2e444f384630df2 0x1b440b680490886 0x81c655888a840f) (w 0x4942d085a70b72 0x224c64a87951002 0x414699889902c6 0x223c15584bb0ce6))) (q (q (w 0x136c03141258092 0xf141db85c900b6 0x1845c540638daa 0x13841c7805f0722) (w 0x1adc6168a6f0c22 0xbf416682d10d6a 0xe4c5c54163820a 0x81e2b985370c5a)) (q (w 0x34a41c782e714dd 0x222c22883cf16aa 0x1bfc4148603040e 0x58c0aa815b02d2) (w 0x82c44b81ef03d6 0x22641268c4b041a 0x230440c879100c6 0x269c3bd88b10ed2)))) (q (q (q (w 0x1a5436a88b30b42 0x12444784bb020a 0x432031c1b30556 0x292c29a888b063e) (w 0x225c1a8805f0a32 0x182431c863509c6 0x1b4c35a86b712c6 0xb4c445410d876e)) (q (w 0x225c08b81151496 0x138c3038639142a 0x1a2c1db84a90a56 0x2d5a08ac4bb0da6) (w 0x77c1bc411788ba 0xf7c44b83510a32 0x45c2c389ad0066 0xbf20b1c6d3112a))) (q (q (w 0xb9c5298163022a 0x2bc12f810d059a 0x2264369868b076e 0x22c44608791192a) (w 0x12ec05e89a70ef6 0x224c0b681b30556 0x223c092889500c6 0x47434540638092)) (q (w 0x225403185a10b66 0x21fc0cb84bb024a 0x4b2031c049111e 0x34ec447410d82da) (w 0xc145958b4e822b 0x8f41c7411d89ba 0x181c26e852b1656 0x4b62218a40824b))))) (q (q (q (q (w 0x35020b1c3b30bd9 0xcc40e041979856 0x110c5358b768383 0xd3a0efc6d10786) (w 0x223c08a811d024a 0x217c5074115881e 0x1b3c2478097177a 0x12444c81151126)) (q (w 0x226c439887f0562 0x2e403e8192823b 0x137428684290a22 0x11dc2478893088a) (w 0xc1c3c788d10d02 0x47412686cd0b6e 0x21fc15882ed017a 0x124447887302be))) (q (q (w 0x235c500411d9136 0x123c04b8125941e 0x21cc34a8cc70327 0x81e08e86bd1136) (w 0x22ac110c09704f1 0x81c12683070f1e 0x21fc158811d0d7a 0x56208ec87302be)) (q (w 0x65c45d86b51a8e 0x222c0e088a082b3 0x15c40ef412d825a 0x225c09684471116) (w 0x1ccc40c88011aba 0x1e4c3ca88950356 0x32540d282ad0f22 0x2ab404b88930da2)))) (q (q (q (w 0xac40ac8899049a 0x223c439815f10fe 0x566031811d0092 0x34c445834f096d) (w 0x3574096842f088e 0x69415688950356 0x1e543998801012e 0x226464a824d0f22)) (q (w 0x1af436a86d31126 0x124447811d02b2 0x21cc0af887f0562 0x32d444a411d80c6) (w 0x4b623b8b4f1976 0xf1413783e116ae 0x160c65d819c82b3 0x5620cec3e104de))) (q (q (w 0x241a0acc873012e 0x1b3c16b8cc5021a 0x25c0af82b10872 0x199c53f8a16821b) (w 0x136c23a82cd01e2 0xf142c1819d035e 0x6be0e38502833b 0x22540d9812304fd)) (q (w 0xf8408d812d033a 0x6bc44b83c504de 0x564228888b069a 0x25c1588049111e) (w 0xec3f5411b90e6 0xc1c3c788ab11a2 0x2454126803b8b6e 0x434449811b1132)))))) (q (q (q (q (q (w 0x21cc0af887f0562 0x226c08e889100c6 0x331c177803a8237 0x226c08d86bd021a) (w 0x57c43f82b10d2a 0x474448806310e6 0x12b4162868e8077 0xb140cb410d85da)) (q (w 0x161442282268237 0x169c6a0801d1176 0x229405588b50b16 0x200406980d91146) (w 0x6b444a87331032 0x6943c887930f2a 0x9343688c95055a 0x224c21c811b1132))) (q (q (w 0x223c1768097021a 0x57c43f82b10092 0x72086c89110e6 0x2ac45a85a704ea) (w 0x36444a81ab035a 0x25c0d282ad01a6 0x206440088a3114a 0x1e443c987950e66)) (q (w 0x226421c824d192a 0x1af436a86d31126 0x474448803b021a 0x21fc43982b102be) (w 0x760318049111e 0x3f4236846b0835 0x29ca01dc6670522 0x18e2c381b90662)))) (q (q (q (w 0x2252055cc5f1a81 0x23944558bc117aa 0x18412a8be30f1e 0xabc44781fd1a5e) (w 0x12408a88930c3a 0x36600e82d1059e 0x6842c880850269 0x28044d38a0f0cf2)) (q (w 0x22ac468828f0522 0xc043c6878f0f02 0x224c0b686cf01b2 0xabc0fe8049022a) (w 0x224a06cc01d0cce 0x1941e28a1b0872 0x7f4560825500c2 0xb44167861d003a))) (q (q (w 0x46e0818120821b 0x5dc61684e1008e 0x182435b83c5095e 0x144090411d8d6a) (w 0x13940a68147071e 0x3f43c082928247 0x271439f85910f1a 0x95438f891917c6)) (q (w 0x122c091805f00c2 0x10e4485847708f6 0x234047811d1126 0x181430484c5021a) (w 0x223c0fe86b50d6e 0x199c30e82af0092 0xb3c16680d91122 0x36600e887305a2))))) (q (q (q (q (w 0xb3c56080691435 0x29408e406985a2 0x3643678893023b 0x74024888f059a) (w 0x2144e640d990e6 0x283c33c81a10b22 0xa3c1488a01134e 0x1e3c3c088ab11a2)) (q (w 0x199c15783010f1a 0x136c134838e810b 0xf844678a610d62 0x99408e83c5030e) (w 0x364042411d895e 0x474449816d0d9e 0x12444781fd10e6 0x123c09240d9803a))) (q (q (w 0x45444986cf023b 0x2244157810c822b 0x3640af8097022a 0x177456c41158092) (w 0x181430482c9071e 0x99417686b5078a 0x4543678893185a 0x226c06c8105059a)) (q (w 0x7f40424115803a 0x7406c815f0247 0xbf407980fa825b 0x1e043c8828f0522) (w 0x199c50087751162 0xabc0fe83c500c2 0x3640af80970c3a 0x4b43678893003a)))) (q (q (q (w 0xc3206cc89b022a 0x2b04458848b08f6 0x3ee1578a01024a 0x214a08ac19b0235) (w 0x169429181f30eae 0x1ce2096c667175e 0x1bc46ae88950f9a 0x18402d871b0c2a)) (q (w 0xe3c25c8051022a 0xbc208ac6671132 0x98c10c81ab0372 0x183c44b805f008e) (w 0x4d6537859d0b32 0x3ec046808f022a 0x224c33382cf05a2 0x1adc4c484e309ce))) (q (q (w 0xabc17680bd0d6a 0x223c16689151132 0x224a07dc89b0092 0x25c1668989023a) (w 0x226c48a80fb10e6 0xa4c0d381f481f7 0x20c41f7846900aa 0x15c5d786790ec6)) (q (w 0x22c4128878110b2 0x28040928ac10eea 0x15e33382af0002 0x1efc0d087890525) (w 0x14841f784690476 0x1c6c3f886f1092e 0x199c15780010dfe 0x33640dc8218822b))))))) (q (q (q (q (q (q (w 0xfbc17d411d8b42 0x1bc4290812d0ec2 0x19e412888530e36 0x8e444b811d044a) (w 0x226402f815704ae 0x226c33385f3122a 0x5340c3811a829b 0x41435a838f00a2)) (q (w 0x30b444784af09de 0x138409a86b709c2 0x1adc35a89151132 0x1bc20a6c89b0cce) (w 0x4b638d8919025a 0x4b40b783c91219 0x10e4485848b08f6 0x234047814d1126))) (q (q (w 0x199c16782d100ae 0xabc000804903fa 0x224444d89151132 0x131435a85f301f6) (w 0x15a096c2cd0d6e 0x25c02bc2cf05a2 0x22640fe812d10e6 0x3ec448889b122a)) (q (w 0x4b62228a8e81f7 0x10ec0fc80b5082d 0x125c445834d07de 0x22542da81b904ea) (w 0x1f6c42c87390cf2 0x280409287751162 0x22443338001111e 0xe3c028811a816b)))) (q (q (q (w 0x21cc44984af00a3 0x15b444a411b911e 0x47410c83d30372 0x225c02f804704c6) (w 0x29bc2ce85990c1e 0x138405a808d0236 0x1ad435b85f3098a 0xbd448a8899055e)) (q (w 0x226c33382cd185a 0x4b416788eb0f32 0x224c0af8873095e 0x223c07d815502da) (w 0x118c24b40fb8092 0x48a05ac125016a 0x36407d889b122a 0x33f433c411b803a))) (q (q (w 0x1e4442c829105fe 0x4943ba88b10f02 0x47633382af1402 0x1adc270813500a1) (w 0x199c44c8c2d0d6a 0xfbc0d187bc80a3 0x19e412488311782 0x1e3442989a705fe)) (q (w 0x43c287811162 0x14209ac667055e 0x3c4090804714a6 0x47404681350522) (w 0x12bc09688910cce 0x5a40b688731126 0x46c0aa815f02b6 0x36444c891501f6))))) (q (q (q (q (w 0x223c00e889b055e 0x328450b40518092 0x161c445844309ee 0x2cac1dd8643098a) (w 0x22fc4498a610c0a 0x99434588b308ee 0x21cc04b815f0bb6 0x366024888f157e)) (q (w 0x136c616814b1429 0x4c445985d1071e 0x4bc1c740fb957e 0x6dc1cf411b917e) (w 0x183c02f8263025b 0x139c08d85d10b3a 0x46e35b86b509c6 0x2b0450d825111c5))) (q (q (w 0x2f445f811706a6 0x21cc04b815f052a 0x36444c86d1157e 0x10e405582d1059e) (w 0x224c166811b1122 0x124447805101f6 0xdc10c412f803a 0x9fc08982430356)) (q (w 0x1e5c3bf874d060e 0x1a2c23b84f9100a 0x10e409785d10b3a 0x1adc262811b1122) (w 0x2ac14a82cd0d6a 0x2afc439809702be 0x223c07d88930da2 0x14406c88990092)))) (q (q (q (w 0x22ac50b4037803a 0xdc08dc2230f1e 0x36444c80fb1126 0x2ac4398295012e) (w 0x223c00e8051157e 0x235c39c40378092 0x96c44a86671402 0x14402b889080a3)) (q (w 0x1ce2028c2af03fa 0xb3c168825117b2 0x33642f982250cce 0x103c12d8231112a) (w 0xb3444d82af111e 0x3f202bc87309de 0x6843b0829307de 0x2f0444180ab8346))) (q (q (w 0xc1c13b82510e36 0x217c3c087970efe 0x105a06cc00110a6 0x4541a18251122e) (w 0xd3421d81f9112e 0x118c1f780011116 0x2ebc33c85b50f6e 0x199c06c8a0f0092)) (q (w 0x9d207dc2af1122 0x19e466c80fb0372 0x199c16782d101b2 0x14404780571122) (w 0xabc024888f10e6 0xc32028c4ef1136 0x2b0445884950906 0xabc50082d1024a)))))) (q (q (q (q (q (w 0x331c44d8051012e 0x1af434a84ef0db2 0xfca028c01d006e 0x14645e580550112) (w 0x2a44b08895112e 0x19444580cf00c6 0x10bc22189d110b2 0x1df4458847b04aa)) (q (w 0x28040928ac100d2 0x4024888f03fa 0x224c00e86bd055e 0xdc17686eb0c3a) (w 0xb44167889b0cce 0x1fcc26b4055881e 0xd9c27f872b08c6 0x15e03680c30162))) (q (q (w 0xa4c3b0851b1099 0x1bdc3c086f30e4e 0x25fc426829280d3 0x22540d88069070a) (w 0x35c221888b00c6 0x954032806d00ae 0x1c1c4008307134e 0x21743c087970efe)) (q (w 0x223c0fe885310be 0x23c30e80010092 0xfcc0d8823a80af 0x22545e58b290dea) (w 0x283c245847b11ca 0x103c02a808f00ae 0xabc024888f0d2a 0x226c33388930d7a)))) (q (q (q (w 0x14437582d1059e 0x15600e803705da 0x1d843038a07112d 0x131c209848b0d76) (w 0xd9c06b84ff098a 0xc1c12a806500da 0x21743cb87071002 0x40fe885310be)) (q (w 0x7401b86bd055e 0x15e21c861d1136 0x2252031c5830a7d 0x224c0d580631a6a) (w 0x8ea031c6790b42 0x19450380d70826 0x131435d8607112e 0x1e44183825506ce))) (q (q (w 0x1df445889d11002 0x122c23d806304ee 0x4340478057141e 0xb4402a88910872) (w 0xabc0fe8667059e 0xb3444d801d0d7a 0x144375861d1126 0x224c0c9803705da)) (q (w 0x226c01b86bd00a2 0x16d412d80b480a3 0x22c442c867919b2 0x224c439888f1402) (w 0x222a02ac89b0cce 0x22541dd83631742 0x137412d84070a1e 0x15e2578d39088a))))) (q (q (q (q (w 0x1e043bf80ab134d 0x18e000885310be 0x9d408a834d09e1 0x19e466c85b50372) (w 0x223c4488063141e 0x15c44d8667055e 0x154046808f0dea 0x219c47588830f32)) (q (w 0x331c36c8667059e 0x5b417a88731126 0x5540af815b02d2 0x124447869500a2) (w 0x7401b86bd055e 0x1af409140519136 0xdc028889b003a 0x21643d4835a80ab))) (q (q (w 0xeec1b187391116 0x101c2878895063e 0x111426e825b0682 0x1bd202bc4af1a72) (w 0xec4d3873d0342 0x214c42f87db0efe 0xabc333828f0002 0x19e423481448077)) (q (w 0xa4401d8a0f175e 0x199c27782af026a 0xee024811d011e 0x32401d80571121) (w 0x47404680bf018a 0x56c0b488730cce 0x331c02a815502be 0x124447869509de)))) (q (q (q (w 0x226c01b86bd055e 0x5b4042403b80a2 0x226c028803b1126 0xdc35e801d03fa) (w 0x16c1318ba28077 0x111c32540518336 0x135c0528409085e 0x1df437f88010ff2)) (q (w 0x11845608a1704a2 0x344416186931092 0x2264339869510e6 0xb44167888f081e) (w 0x279c23e84a480ab 0x285c50d877d1002 0x15e221829702da 0x15c445844716ad))) (q (q (w 0x1a54024888f081e 0x15416882cf1132 0x1b54024889302da 0x213a02bc6bd0da6) (w 0x20043fc811101ee 0x9443be86ff0e0a 0x22fc2c58ac1142e 0xb4402a805708ee)) (q (w 0x226435e8695059e 0x1b54449816d0da6 0x1244478297081e 0x224c36988990236) (w 0x14202ac2970daa 0x444248129015e 0x3444161840d0d26 0x154046809710e6))))))))) (q (q (q (q (q (q (q (q (w 0x223c33982ed017a 0x1032008c6d50092 0x2d5c052845d0666 0x146024888f017a) (w 0x1efc2098b910041 0x8648c866f0a36 0x11bc05e8585022d 0x2294451802080ab)) (q (w 0x2744400870b01a6 0x9443be877f0e32 0x22545608a171436 0x223c028887300aa) (w 0x10e4000816d0092 0xa5c35e88931122 0x44c452803e8043 0x1c6c38288010e2a))) (q (q (w 0x2b0450b82510efa 0xb4401084771a22 0x1240fe8297059e 0x224421c816d0ce6) (w 0x224c36988990022 0xdc35e803b0daa 0x6843764021803a 0x8414b811a807f)) (q (w 0x1b5444986d31132 0x1172010c0370076 0x21245c089c30666 0x21cc68882c30d26) (w 0x44010808d012e 0xdc01d86730daa 0x7402480bd111e 0x762e7853e8023)))) (q (q (q (w 0x8635d863b0d6d 0x232201bc6671899 0x160c2eb403b838a 0x1464a588d28093) (w 0x1561c4838d0bdd 0xb6414782290d45 0x18e21f8d0080af 0x9da032c93d0a6d)) (q (w 0xd82034c1b3053e 0x4dc352406d8bea 0x107a042c2db0522 0x234454840898996) (w 0x5842af40ab9172 0x2c64a6827c815f 0x6ac0d9887503c9 0x2fe15c8716816b))) (q (q (w 0x14da061c861168d 0x3162df820d073a 0x32613388cd1495 0xfbc5a98c8d0c49) (w 0x33e40487b907e2 0x34e3608c3f1309 0x266407980f51081 0xd9206bc66d0522)) (q (w 0x19b43b040d98afa 0x7bc3aa40fb8002 0x2dc27940fd8cda 0x782086c0350892) (w 0x273a08ac0350afe 0x14b208bc80911a2 0x15da08dc5af0ae6 0xb7c49f411d8b8e))))) (q (q (q (q (w 0x254a091c31d0632 0x14442841258912 0x4be1538cf480a3 0x19da098c00112bd) (w 0x4d61368a9517f6 0x161c3238c410159 0x9da056c3df00b6 0x199422641378546)) (q (w 0x52e2278a50828b 0x25220a6cbfd0f69 0x1dca070c67701c2 0x121c4ac41578372) (w 0xb8436b86b682b3 0x52c4a4867682b7 0x186a0a5c035016e 0x199c097415f847e))) (q (q (w 0x5a60d98050825f 0xd3a0b6c06d14e1 0x15242c4416f8a92 0x61e2a4861a82ef) (w 0x18620c9c54906a1 0x15a444b419b8a92 0x6862a48614833b 0x225a0d1c57f112d)) (q (w 0x183444b41a58af2 0x6be5458896834f 0x225a0e0c965112d 0x25b444b41c58ace) (w 0x9e0138896838f 0x225a0efc329112d 0x29bc44b41f39302 0x7e631b889683eb)))) (q (q (q (w 0x1052103c365112d 0x38c44b42238a92 0x8962ab889681c7 0x225a113c5490e51) (w 0x1524558422989aa 0x36606c88968463 0x225a08ac115112d 0x1524246403b8076)) (q (w 0x2b62a480ac8477 0x19fa0afc54902bd 0x22c43eb88591406 0x27415d827d0efa) (w 0xb8c35c423d8926 0xa9406b423f8c12 0x91626580ae81af 0x9263ed88cb1659))) (q (q (w 0x19745248c83125d 0xa8413e424b8686 0x9564d9817284a3 0x303a08ac0d50229) (w 0xc6a086c10d02de 0x35a12dc3150d0e 0x5c64240d7820e 0x9d607b811084d3)) (q (w 0xc6a13bc2a3115d 0xefc0b6427f8302 0x91c12788cb08f2 0x17e44d78853168a) (w 0x15c42db8661176a 0xd4013416d8686 0x161c61b40278346 0x3c45418a0e851b)))))) (q (q (q (q (q (w 0x199c094811f08ee 0x6e410b411f8546 0xffc32a811a853b 0x37c4a4411b864a) (w 0x102a06fc6770386 0x170a153c36906c6 0x4e4442414d829a 0x114444941398da6)) (q (w 0xabe3718892855b 0x224a0c4c1891125 0x12b444942b18dba 0xad622988928567) (w 0x224a161c5051125 0x60c44942c78dca 0xb3e25788928307 0x224a169c6d91125))) (q (q (w 0x137444942d78966 0xb9e26d889285c7 0x224a174c4e11125 0x140444942ef89be) (w 0xbd61ed889285e3 0x224a17bc3dd1125 0xf8444942f98a12 0xbfe285889285fb)) (q (w 0x224a180c4451125 0x141c449418f831e 0xc1e24f8892860b 0x224a186c4a11125) (w 0x5f4449431989b2 0x5ee0bd889282fb 0x224a0c8c1911125 0x1444449431d8a2e)))) (q (q (q (w 0xcb628988928653 0x1302198c5151125 0x13bc274433589de 0xd2e27784ea868f) (w 0xf9a1a7c4ef07c5 0x13bc375435189de 0xd86277845c86b7 0x6521b1c4ef097d)) (q (w 0x13bc22f419589de 0xde6277845886cb 0x22721c2c4ef0dcd 0x1b8409c43878cb2) (w 0x8fe36d823e8273 0x19a1c8c6bf17bd 0x1b4434840678cb2 0x87e2d9821e8727))) (q (q (w 0xf2044c65b0111 0x19b4042403d8572 0x15e3368056810b 0x192206bc2a501ad) (w 0x5f402f42a585ea 0xe764008946872b 0x91e2fd82470c61 0xe7e36d826d062d)) (q (w 0x5c21d1cb93158d 0x336c44741338266 0xfa421983fa82e3 0xed636884c2874b) (w 0x2e2a183c3071141 0x2e844a083bf078e 0x199c14f85b30366 0xf1617186b6877b))))) (q (q (q (q (w 0x325a152c5870549 0x12e02583b9002e 0x191c3248599030d 0xdf617a837c830f) (w 0xee60be819100bd 0xf1e1c4838d0bcd 0xf360c482e30659 0x87410b806f046d)) (q (w 0x3d407b88b4842f 0x8de3c080d681ef 0xf3e52a81910245 0x1b144c78903154d) (w 0xc341b28a5887ab 0xf6613780ac87af 0x292a1edc2b30d15 0x265c2f9834316f6))) (q (q (w 0x130a1eec6490c8a 0x6cc29843e18d96 0x66621e819887c7 0xf3a1f3c6ef0e15) (w 0xb1c18b43f3858e 0xc5a1f9c26d07e6 0x48c1e7817d127e 0x63c18d4123855e)) (q (w 0x115407743ff858e 0x24ac53a4407806a 0x6340bd805e8813 0x2264362889c8823) (w 0x12241e189208827 0x223c448866d0996 0x168c44e88731116 0x104c20ac8990002)))) (q (q (q (w 0x63c06d80e10816 0x364013831b04fe 0x106e0fc80b701c6 0x36c070840b0829) (w 0x364013818f0302 0x226220ac0b701c6 0xde220ec0e301b2 0x10d6157825b081a)) (q (w 0x195c21bc2b5111d 0x3bc21a889b070a 0x222c44a80130cda 0xc5414a841d113a) (w 0x17cc20d86bd082a 0x2dc02f81c50076 0x29540fc80170166 0x38c06c80d5004e))) (q (q (w 0x103220ac2250356 0xbe41bc834f0752 0x4c07742f981ba 0x3c52682f9069f) (w 0x36401381f9137a 0x5c20a818b01c6 0x36600980e6804f 0x10540c580270506)) (q (w 0x9c05b80d8804f 0x226a013c4150316 0x1420c5c89d0d7e 0x223c43f8873013a) (w 0x14644a888b1122 0xbe644d8cd90f15 0x38c01381d9040d 0x9c01481da804f))))))) (q (q (q (q (q (q (w 0x21da013c0d501c6 0x2ff443d8ae90296 0x1ee413e83e907d6 0x21e433682a11662) (w 0x1dfc4048c9b10e2 0x30e428c881d102a 0x3202071c0270bf2 0x105643f81d9853e)) (q (w 0x9841368899112a 0x39c00a8543011a 0x30440bc80b303a2 0x5e60148027127e) (w 0x224444d86671755 0x5dc0a5841b9252 0x9c36d82b10dae 0x5da20ec08d0d7a))) (q (q (w 0x5621ffc3ff1256 0x222c44d89df1322 0x56635e85870dc2 0xe1444c82bf01c5) (w 0x223c04f887302b2 0xffc44e88950146 0xa54013841d070e 0x334416540e3811a)) (q (w 0xe141bc83ad013e 0x2aa0acc3f50d0a 0x2a2443943878926 0x222c44d88910cc2) (w 0x9c4158889d013e 0x23414a86bd02b2 0x28c44741598d0a 0x15141188159075b)))) (q (q (q (w 0x5407185850b06 0xc6c18a80ed01ce 0x6fc0e182850502 0x5e40ed81e501be) (w 0xd1a06fc0270052 0x219442b40e388e2 0xd449580ec82b3 0xffe491888a82f3)) (q (w 0x7340178a550511 0x252433b80d901be 0x37a0e6c0df01b3 0x31b4447434f869e) (w 0x2600480de883b 0x6ec205841d1129 0x6ac0138891002e 0xd3c0e680db01be))) (q (q (w 0x15bc64540098012 0x292464180db8a32 0x18406b441d8686 0xc6c43982cd14aa) (w 0x84c44d86e1117a 0x1f943ee87891012 0x24fc5b880891132 0xad41a180e10166)) (q (w 0x6ec44a841d111e 0x2a421782231122 0x2401381ab039a 0x2606f81b710fe) (w 0x16cc63981bf0191 0x227409a889902ee 0x9c0db887f0012 0x2cc49f83530356))))) (q (q (q (q (w 0x37c0dd88951122 0x2dc06c4009839a 0xd3a004c0df0012 0x39a044c18f1256) (w 0x222a06cc9490cee 0x222070c0091396 0x9443be87d70ece 0x21cc070888f013a)) (q (w 0x52c44880350356 0x22606f80091116 0xa5416086bd0835 0x10240a58cf304fe) (w 0x2cc49f818101de 0x24445803501b2 0x16f41fb40e18112 0x226c43f84870cce))) (q (q (w 0xa5416082bd0d7a 0xa0c679827f01c2 0x36420480b3127e 0x52c11180350356) (w 0x225428c80091116 0x60401380df0376 0x224447809f0112 0x9c0508406804f)) (q (w 0x2444580890302 0x9e3e787668013 0x5da044c00f0fed 0x2dac3b340a185fa) (w 0x37e0148c6e81b3 0x634070c2fd0111 0x17840de413584de 0x60612b86a88297)))) (q (q (q (w 0x1fe627807f18c1 0x63e1c9893d1935 0x18f431f8a530d69 0x7360f081db04de) (w 0xa5c12bc0091109 0x9fe0d888c484df 0x2dc0fc816f13c9 0xfde1298894869f)) (q (w 0x24ec44c4407869e 0x79400c8583063e 0x10bc07289bb00de 0x1ad2072c1bb0052) (w 0x2ad408e823106b6 0x39407380150a8a 0x2740b38489118e 0x328c43984e709c6))) (q (q (w 0x5bc01481730376 0xffc44a888f113a 0x240158407089e 0x43414481c304ae) (w 0x39644880b703f2 0x13dc2c9839701ed 0x1ffc2aa82d50226 0x6c4465874d1182)) (q (w 0x1f643ea87d3098a 0x277c65180b10f9e 0xffc0b783250ade 0x14640df842f089e) (w 0x476244809d0002 0x202413e810904fd 0x20543bf874d1172 0x15ac0ec8559103a)))))) (q (q (q (q (q (w 0x4c34f81e51132 0xd0427389bb00c2 0x10a461482f301d6 0x122408e834f13ca) (w 0x5cc439809d02ce 0x223c44e80010052 0xa240e181bf04de 0x39412b802b0a32)) (q (w 0x224405b81f9021a 0xbbc0c688c681cb 0x39413884291852 0xada072c891016e) (w 0x394084c0b70502 0x3b2086c89104e2 0x2242017c02f031a 0x226a084c0e50212))) (q (q (w 0x1b3c1dd825f0692 0x279c48084f71132 0xfa08ec48902ce 0xb5407a828f0402) (w 0x1e243a682510226 0x280c04e84890efe 0x223c244809d13be 0x4743fe88b9100a)) (q (w 0x138c201887302ce 0x227452986af0d62 0x2dc015888b111e 0x434166825704de) (w 0x424224844f085e 0x3940a884c51122 0x224405b842d0052 0xf8c391887e807f)))) (q (q (q (w 0x227444a889914a6 0x77c4cb888b111e 0x5bc06a81c70056 0x4242278449007e) (w 0x2dc12b80e5021a 0x6ec00c403f9122 0x294c35d40b7867a 0x8cc20680e301cb)) (q (w 0x2dc0ed807100be 0xa4051833d0376 0xdf2084c03f081e 0x13ca01ac0351256) (w 0xbdc050410d856a 0x98c63880430102 0x47606a87228143 0x12041f341518142))) (q (q (w 0xd7c1d28399003e 0x9241dd87a50f9e 0xd0c21985f50102 0xfa44d5804310e6) (w 0x223c04f888b1132 0x6fc2b585850146 0x6e411281db03ca 0x2a4046815112ea)) (q (w 0xfc05e802f01de 0x7e13180610002 0x1ac040831f0045 0x10bc13180dd0086) (w 0x281c07b808a8047 0x21cc1d283990902 0x8c0738403011a 0x1f3c3f385590a42))))) (q (q (q (q (w 0x1f943f085f50f4a 0x10bc52489ab0492 0x15c401f834307d2 0x76c0df89751132) (w 0x1a2a040c2630372 0x124c44d85e115a6 0x22e015889d08ee 0x17ec37d875b0369)) (q (w 0x15642ad82510a42 0x1f3c3ec88cb0efe 0x22c5b683a50276 0x39c201808d10e6) (w 0x15c40df80810152 0x25d40dc889903b6 0x1840fe80010a4a 0xad4447842f04c6))) (q (q (w 0x24ac445803f0686 0x7e00f811d0142 0x294c144803b1365 0xee06a803f081e) (w 0x206059872d00bd 0x225416982310a89 0xba44f080e50d6e 0x231c00981bf0386)) (q (w 0x294c01d80150512 0x234445888f113a 0x3b40738179056a 0xfc00f802b0102) (w 0x231c529889c803f 0x6340bd802b0102 0xc34196401f803e 0x42c3b3408185ce)))) (q (q (q (w 0x1ac2a883ad0406 0xdbc1b986d102ce 0x293405088990776 0x10c638807f0d2e) (w 0x24442805904c6 0x4540c980290302 0x22e01f840f036e 0x3d40998acd02a5)) (q (w 0x94416a81b101e2 0x1f643ed877f0e9a 0x2740b383e90f9e 0x10bc49488950ece) (w 0x3014129801f0536 0x22c529805f0166 0x103c05e81150446 0x2214015889d007e))) (q (q (w 0xa40db81810012 0x39c05183788117 0x17c0598c05003e 0x6dc0c0803f081e) (w 0x9243d240a18052 0x28c07380a90046 0x31c42b580290aa2 0xfc1a1840f0446)) (q (w 0x92401388728047 0x3b407780a9013e 0x2384011888f06f2 0x15ac1a68029003e) (w 0x2444280a118e2 0xfc1a1840f0446 0x1c8c0df80d51116 0x8e00488850142)))))))) (q (q (q (q (q (w 0x3bc035837118e1 0x21cc04f804d04aa 0x6dc0c080230116 0x17ec48c40238052) (w 0x131c2aa866f1226 0x232c3b087ff099a 0x2743e787d316ea 0x9e36883e90ece)) (q (w 0x176c53087d1071d 0x2fe419c82c90da6 0x13603e80430032 0x51c5df863b0d75) (w 0x5dc0268a5300be 0x7a40ed80df01aa 0x13601481b70302 0x17cc1a185191025))) (q (q (w 0xec368856d0786 0x26ec131889901ca 0x4026824304ca 0x227401f80a3003e) (w 0x8c00488850056 0x222c01481b70302 0x6640bd404d8a4a 0x221413288211132)) (q (w 0x2782035c0230012 0x76c0df80d5013a 0x21cc01f888f00d6 0x134011818103d2) (w 0x13644581b70052 0x17c5df815706b5 0x28c19e80b70086 0x604011802b113a)))) (q (q (q (w 0x221400f8975036e 0x1d9a035c0290012 0x1ac447808b845e 0x25d400f889911c2) (w 0x222c1a6804d112a 0x24442803f081e 0x6040f4887302aa 0x7e0118029036e)) (q (w 0x25d4495832f06a1 0x5942c2807f18c2 0x4540c98029112a 0xfc20781b7003e) (w 0x6fc2f981c8809b 0x51c14480e50ece 0xfc529805f0166 0x103c111802680d7))) (q (q (w 0x1c8c0df856d0a32 0x2274101806b00c2 0x55400488850056 0xa40c081e910e6) (w 0x7c08a82230046 0x13401f840f036e 0x9941464027911e 0x64021805e809b)) (q (w 0x115405183331806 0x10440268899004e 0xa40db8181003e 0x2edc2a8401f8046) (w 0x832011c4550666 0x1dac41786711986 0x202c2fa809d0ec2 0x15b41f488071022))))) (q (q (w 0x6cc0ec85b30a32 0x22544478c9b155e 0x1b4412989cb052e 0x21fc0048885049a) (w 0xfc20781150446 0x10240c18872804f 0x223c0ec808d013a 0xa449581651396)) (w 0x13601f840f0326 0x9e43f8115004e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,119),(1,990909029500379284),(4,1581209),(6,125908578640025),(8,140192095076377),(14,1058473471150235812),(15,1417369),(16,1148550411768807614),(17,7859218307787290452104),(19,905318094108565617),(21,1040449),(23,972861642219069536),(24,7969898749689559416977),(26,8892375589155761234016),(27,38690238422649950498684964),(29,140198001377382),(30,38690312263669990621462573),(31,1253462),(36,9445818459157528182957),(37,4787228088898774625694164188504209),(38,7416280230503547404333),(39,8117490718327281238169),(40,564565343267803089761641308196),(42,1135037413527871660),(43,115464000905005954993979439),(49,38690238350582458104610841),(50,13614183572338788302884),(51,108203546837467422681276486),(52,169331569131565),(54,108203214796076295335501894),(59,127558718095509),(64,77380661434344975260450912),(65,103367511405016790553763859),(66,115464000905005954993979423),(67,1053962173867958469),(68,936845490590580881),(69,2292152472179838269516141994180637),(72,12544200349672429264915),(76,8117414155484147122321),(85,1032480683002335215376782557204),(86,77380624486803734560645223),(87,38388006895683750492086297),(88,31435797993673398776266772),(90,8559901801329984012325),(91,1031441422589460616),(95,4722938508748576456749),(97,93394242503737203659382871),(98,7221280614359363798183568682098724),(100,32644797613785567904186404),(102,572019281593049113),(103,567611759686305653902569706120396097003554),(105,314474552637028746872188534829),(106,1368166),(107,11585127269530155065360),(108,1544788004341194781),(109,13134545706773861965860),(112,8892123367782868983904),(113,1004424227301081185),(114,140203706269840),(116,139104396050661),(123,477423344225067035),(125,227057674764370),(126,128453054316015210740858925),(127,316950433490434824910536146989),(131,11585127269531161829411),(132,77077470568576359561633889),(134,959350843336884320),(139,1032479775680835256241600561188),(140,102762421346443917250895892),(141,7221379655909810011544118534676500),(142,11611021414),(143,465513817597031817393113899070),(145,139101174464608),(146,871548476862200095464048795673),(150,1062946280693907601),(151,1711438235534499885),(152,1022658462838767815244674400274),(154,1085458230174425184),(155,169333179744292),(156,17249050865),(159,130869688240410236721250326),(162,38690238323562511285583892),(165,139103590588589),(166,277331515939624789599697805330),(172,1030031099753826938544567509054),(173,140204712902849),(175,1144045712696664167),(177,9298240007368016109740),(180,34155881038276065239605268),(181,1139539913710534820),(182,174245675893546967294415129437489095737389),(183,13423403111),(184,14228324373),(185,95668048961686),(186,106114550341789),(187,1080992018976014439),(190,106113677910112),(195,633902075796035822703521153127),(196,106113677893728),(197,139654889218161),(198,88520954880096),(199,34155954888309351930929197),(200,106113677795424),(201,14362927207),(202,5940563246247708852321),(203,1153060609002741948),(205,1144046262787883111),(206,130855172620390),(208,1080995317913337959),(209,15638012006),(210,15638241382),(211,131407411535974),(212,15975321743688248623139),(215,8781505959783715651686),(222,129757741752493),(224,127554355789926),(226,130856246362214),(230,1148550407272038536),(234,140754602934465),(236,508963389520060436),(248,14610226672128756006928),(249,1148547110884655206),(250,1153061708111528038),(252,12751913062),(255,1022577162761933733861903810598),(257,116554742833239),(259,15570698342),(260,13134568225872584187949),(264,1876070),(265,13134644787066249486381),(267,71333670860272776936456353),(269,1044940128051798161),(271,13134590742770135670829),(272,1387141674337280025),(273,14362271847),(275,5192925808548235067928442960199783),(276,15570878566),(277,4686035998007800537148),(280,1080995318114664551),(282,15704875175),(283,15237582596124646285328),(285,131957435752551),(286,4612172455571360088093),(287,1148550411030372527),(290,38388006895680451890094105),(291,911162558709700142109169147949),(292,8376927351593282970459234346778646),(293,267426182052135883570458206230),(296,169327206834196),(297,1876169),(298,95668048961680),(300,812168458712623150095024029720),(301,9335047902930306203808),(303,16174686366),(307,13208332683068834390054),(308,13221888166),(314,85837127803408787548905492),(315,208915800236140),(319,386577552191802747614724795760260918968336),(334,8707894630471481794730),(338,9445818463005349118048),(339,959381633085530260),(340,1711438235534368797),(342,119311307448416),(343,141304224292960),(344,141304358510688),(345,139103053717600),(346,119311307055200),(353,141302077005920),(355,141303418986592),(359,121510330343520),(363,121509793472608),(366,106114013495441),(369,140202699579488),(370,9445881489758954569872),(371,140202699612256),(372,140202699120736),(373,118761551339668),(375,122609976205408),(376,122610378874976),(378,132505178546272),(380,9298240002413098729492),(381,70730203705302985696591888),(382,132505178087520),(383,141301808111712),(384,119311441764448),(386,121510598811744),(387,8449595192838920413280),(391,1044949476249747621),(396,122610245099616),(398,9445723876418527690848),(404,9445732885817342558304),(406,9445732885816805687392),(408,9445732883617782431840),(410,1135028616360591457),(411,8560320691627646886052),(418,59485244981182859578362135917439287330),(419,1004422578033639521),(421,1144036915529629793),(424,1080978823225409633),(426,38388006967746293205270566),(429,1157563658807017569),(430,17281748978009432141264988485082857480),(432,977398780306587745),(433,8154442781860312612961),(434,977397680794959969),(435,106390194929471083826782225),(437,8597182656227613221065),(438,1044945627421900945),(444,977398781112287329),(445,16980516964),(450,1157564759124344929),(451,1032480683002317199327327658004),(456,14020097521898996146236),(457,111225344823623436009480237),(458,869290396399829088),(462,1062191243502485004401686872089),(463,1148550409084190908),(465,1153027620096811165),(466,12544200349122673844244),(467,1080978822957408400),(469,22971250973315866709590029),(470,10268876884),(472,125907840041101),(474,911158025053409143213663985712),(475,139104396091610),(476,106114550341728),(478,21270183513564087374145950720255574044),(482,1153061706769350752),(483,1135039063399366875),(485,108206203191132585085124646),(486,633902377252650914072489074784),(487,1153027620298260576),(489,2596457951153642117196160751337520),(490,314470926117855854012431728702),(491,626464461110578422127183577240),(492,9445877012549283749991),(493,1153060608667197536),(494,2854823456830076599438489555228681942690504740),(496,911161652015353446086694477872),(497,34155881083312061513474093),(505,132504104697952),(507,1646692),(516,905311496300560480),(520,95668317397088),(521,139654083911777),(522,774681265227735060),(524,126941380519152061321445424),(526,2393579379407613862448666138411030),(539,119307280056404),(569,4722938508747502714909),(632,15369551974),(680,972894628239057041),(687,38388006895683750492110877),(689,38690312209626245336793133),(698,1531272257522401299),(715,15495773987504701325357),(741,1085497816955584685),(746,140204712665276),(756,1135039063399366828),(777,15369576612),(787,25291384963090),(788,309521886228271401866434674724),(830,21270183535850636224070942279229472816),(843,1085478022793167006),(847,132504641372318),(886,450384154476167186),(888,26374062098),(890,26642497554),(893,217706389553168),(894,27447803922),(895,224853215133712),(896,765084727195193116863389728804),(897,14020660473501349281852),(898,3514653),(899,3547417),(903,96768164659349),(913,11611193489),(923,115153431089379335219609608),(933,216061149134924),(934,3547421),(935,15052948535398095282194),(937,77380624540868922469310629),(944,1860053724232958034),(946,139103590629589),(947,1531277205459083293),(949,3547437),(951,1031432077344669841),(952,17114341437),(955,18135953473684626538135560),(959,3547445),(960,3383611),(964,3547451),(965,576529479028211732),(971,3547457),(974,3252549),(981,3481929),(983,1022572628662875835702933266454),(984,34156065550755547924627469),(986,217710416576588),(988,1878068122742440018),(989,224307486343244),(996,1927607718643515474),(1001,3449173),(1003,3514709),(1005,3383639),(1009,3514711),(1011,3481959),(1019,936845490254913676),(1024,3514721),(1025,130306423758996),(1028,3416421),(1029,3449189),(1030,3121509),(1036,3481969),(1050,2292179711696774761222180664901661),(1053,1144046262788399278),(1054,23555489810),(1055,71333744593204226374762653),(1060,139104127500461),(1066,309519165960682791220285775897),(1067,945851177082421079851427061822),(1088,16912842813),(1094,93393873388691400723472406),(1105,871548476862213607912668135453),(1106,871548477452536439868466921501),(1114,477431043625074706),(1116,3416405),(1118,140754468479133),(1119,139103926198485),(1120,3481957),(1123,104464209068176),(1125,3383655),(1128,3416445),(1132,1085495064686436497),(1135,871548477895258300936769241117),(1136,108858161438793),(1138,16175112405),(1146,118209178165392),(1148,124825944802264998271008806),(1150,3383679),(1152,871548476862227118711416299549),(1154,968391031363502228),(1157,2596457951153051749319410840993824),(1164,3911115109377417396240),(1165,61147084234342491280401618561539637278),(1166,871547570758171727247049990169),(1168,21270224100671354684636769964616515664),(1172,119310501748820),(1175,13134568225872584286281),(1183,12953460894),(1187,871548477452536442067221741593),(1191,140754603065537),(1196,1711438235534327868),(1197,32644797613785568709779494),(1198,114852675801898520173576237),(1209,187470759362580),(1213,14056995514745554264126),(1217,15237474500387270852643),(1226,118758397124758),(1227,16175145062),(1228,1414200106143940650),(1229,1387155418501283865),(1232,14020102026598940508220),(1234,111225344855152483302383633),(1239,314474553079800153585719148592),(1240,85770296336469),(1243,15571132629),(1249,1139531116543770772),(1251,765085634516765142389776416804),(1253,14295834777),(1256,3514649),(1257,14631002263),(1260,102762421346446116274118676),(1269,196266852384788),(1270,563009333223522324),(1271,14020097521897922068509),(1273,2361403943108284235792),(1274,2596457948433374528592112544874544),(1275,4722929486155085021209),(1276,2596457951152867254853227287904276),(1277,2535603290470436162648534027829268),(1280,169333179744276),(1282,38387564200851428122165293),(1286,2596457949944125916191783693893692),(1287,208915800236124),(1288,2535603288355037357266215996194836),(1290,1139532766214004890),(1294,29319587342394054225895432),(1297,38388006967746293205008420),(1301,1153060605781328045),(1302,18135953473686825762734088),(1303,19608222541185615862841066156418711620),(1307,103367511445551387431854150),(1308,169333179580436),(1309,132504641388689),(1310,15839592677),(1316,103367511405016791560798230),(1321,17114325136),(1322,12953575568),(1324,995415928669397190),(1332,14020102026598940377148),(1341,139101174472732),(1354,1148550409084076192),(1356,1139543211641413805),(1357,108203214751036998446268454),(1361,1837526928593756245),(1363,14093889002892973367358),(1370,139104127590618),(1373,2941237),(1381,49848240565023718490065164868501340176),(1385,141304359002208),(1392,13134590746069945851940),(1393,115457138711704186299146334),(1394,1153060605781188768),(1399,3791513271771204167115181568139420045926440980),(1406,7099685189522523655457626275430420),(1408,11543552037),(1412,1153060609002873052),(1415,6896781870461943987624692746223641),(1426,777511578442912554933228371986),(1435,2596457951153457591195981700079636),(1437,12544200349122673451028),(1440,20771662155537440301522509057554415676),(1448,21270224100671354795375788899416391760),(1449,477429394827739170),(1451,14765719765),(1455,9482761482503406125212),(1462,292182262422707962826025648148),(1463,140750441906333),(1464,4685981958111478079561),(1471,102762421305909871135760404),(1474,114852565058374337016070204),(1477,2804112281281264484365),(1485,115154907121677145612157008),(1486,2596457951153457591200931113533520),(1489,846773498647257245),(1490,15570870438),(1491,15570616469),(1493,316950433490362758519331454996),(1498,14020097521898996203580),(1503,140754602434719),(1506,32040113316027771239383056),(1520,1153027620231053345),(1525,127554355789863),(1530,140754602696892),(1534,218259836411922),(1541,3099395317541934219282),(1550,11585104751532018212890),(1555,765085634516693075998571724820),(1564,108203214796077944535818278),(1566,14056991003448674394150),(1571,13208440776058035019814),(1572,9445818460806795624557),(1574,316950433490434824910536146980),(1575,15369576624),(1577,316950432383517580598922477588),(1578,7121298999746992914589),(1581,2596457951152719667388187985289241),(1589,66497856833787026402918545),(1592,15570673809),(1593,15570698406),(1595,7859236303493766676616),(1596,1042379669217645936607092088889),(1598,1387177411485212692),(1604,115457101809206640400670814),(1609,129757741654212),(1612,127556302176401),(1613,1603343596663906349),(1617,122060220711079),(1620,129757741752484),(1622,14430052454),(1624,1044945627422122150),(1625,117658549944471),(1626,563005484932898836),(1627,1062952877965025437),(1628,4612140935321770893332),(1631,37178638394745397732147213),(1635,141295700803680),(1640,130307497607341),(1644,138554573095021),(1651,4807248026498936325304257583120444),(1653,111230657539967009063501872),(1661,1724925390554071065),(1665,224852409786389),(1666,12544763301824874299460),(1672,121504357056540),(1674,127557375934609),(1686,1148550412170936464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1453084 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xca434582e71569 0x11dc249889b15a6 0x22e45bf83a5112a 0xbc0548a490fba) (w 0x6341a1840f0446 0x1a3a017c43307d2 0x11dc249889b15a6 0x114040838e80d7)) (q (w 0x64569816b00e6 0xff4249831f1136 0x1161f4809d074a 0x1bc423385210f91) (w 0x9641df870d0e96 0xc7c1fc857506b2 0x225402288730ede 0xd0c20782231936))) (q (q (w 0x1f9c03683e90ae2 0x1f8c45c88090f56 0x37452487dd0fc2 0x88c01480bd0152) (w 0x6342b88343081e 0x2b4c38140458866 0x168411886b30d7a 0x1f4c262854510b2)) (q (w 0x7641fd8b6d112a 0xb14046801500d6 0x22740b980e710e6 0xa430e887f0056) (w 0xa5c1a1840f0446 0x10cc1f48009110a 0x1b601f80271116 0x23404f802f10e5)))) (q (q (q (w 0xfc036804501de 0xa443f802b113a 0x16c00f80271116 0xbe0048885031a) (w 0xbc44782b50aa1 0x169c48c402f831a 0x228c1da8247027a 0x20ac18184fd114a)) (q (w 0x59c124878d0ff6 0x10407388730152 0x42405b81bf00de 0xeb40c782ab112a) (w 0x934015889d111e 0x88c02c80610052 0x15c401f8343081e 0xf0c00488850da2))) (q (q (w 0x21cc06c8a48808b 0x3bc076809f0152 0x21ca02dc029007e 0x16c0aa817f0116) (w 0x238402283f506f2 0x22141118343005e 0xd34445887f0012 0xfc207801f004e)) (q (w 0x241f18884805f 0xf4a022c01f10fe 0xb5c027405b8be6 0xfd402281b300a2) (w 0xa40ed807b1116 0xe3c43f84f1112a 0x7c013834d03e6 0x354081803f081e))))) (q (q (q (q (w 0x2214015889d005e 0x31da022c0590012 0xe3c022888f075a 0x7c013834d03e6) (w 0xac44e803f081e 0x76c0388009110a 0x116014802f01aa 0xc7c0d980650725)) (q (w 0xeb42a88019056a 0xa40048885111e 0x2340b4404f8b66 0x13c1fa833f0032) (w 0x1ec03880450712 0x7040ed88950ad6 0x21fc01780d509e2 0x9c1a6888b0052))) (q (q (w 0xbe01f840f003e 0x39435b85f319d5 0x2db43ea84c51032 0x168441a806b07f6) (w 0x21cc16288950a8a 0x23404f801503b2 0x88c529887f049a 0xec2b88343081e)) (q (w 0x9c445843307d2 0x2214015889d007e 0x2b4c44d40458012 0x234440c812f076a) (w 0x1ad43ee87e10d7a 0x76c05482331492 0x95402e81c3118e 0x15141d885a100a6)))) (q (q (q (w 0x88c529887f049a 0xec2b88343081e 0xfc013888b0866 0x24442802b113a) (w 0x13e01480450032 0x5dc2d98beb12b5 0x146445861d112a 0x39c5df837905fd)) (q (w 0x70c142805f01d6 0xb9a029c03f081e 0x13141c78a2f0786 0x8cc11686bb0b3e) (w 0x7840ed853904e6 0x13c18f833b00a6 0xfa4219804500a2 0xa430e887f07ea))) (q (q (w 0xd0c207822314a6 0x227401d8571007e 0x222c00488850056 0x42415a4045804e) (w 0xa240bb80b3001a 0x32a2006c02903c2 0x51c0bb8a15156a 0x7940a08bbf06b6)) (q (w 0x9cc02f810d01ce 0xeb400681c3050a 0x294c01d8045111e 0x22740148027005e) (w 0x7c00488850056 0x3414018400d8c3a 0x2b2c43983270742 0x1d84046809d0ce2)))))) (q (q (q (q (q (w 0x201c28c806103b2 0x1dac106880f0fae 0x16cc0d98c9b1022 0x92c0c78436804f) (w 0x9a017c42f0b66 0xbc445892907d2 0xbe0008299049a 0x2744458023111d)) (q (w 0x6340c981d9031e 0xeaa011c17f10e6 0x82c106816702ba 0x1dac4048303018a) (w 0xe4c41b882d0f2e 0x16cc14c824d0ae6 0xeec20c40318da2 0x87c2f987f71016))) (q (q (w 0x8a444781c503ae 0xa1415a8573005e 0x3bc445834d0152 0x103c0c6840901ce) (w 0x24442824d007e 0x16cc009800f0052 0x4fa007c1bb112a 0x2f140ae80f905a2)) (q (w 0x7bc1e087b11716 0x8343b3862f03d6 0x1dac45c88190416 0x29243f287dd0fc2) (w 0x68c2f982290682 0x10c44458027038a 0xfc20783e907c6 0x16cc0008299049a)))) (q (q (q (w 0x2444286d100c2 0x27d445f889a804f 0xbc2b983c303e6 0x102c445834d08ee) (w 0x9c44789cb081a 0xfc20780a9050a 0xa64126802b113a 0x2444286d10b66)) (q (w 0x7e401180e6804f 0x221401f840f004e 0x86a013c0290012 0x39c44580230346) (w 0xb3414082830062 0x103c030800f004e 0x2444281ab007e 0x22540098029002e))) (q (q (w 0x32fc3b0400f8376 0x2d4c44782031202 0x222c1e089cb178a 0x1b440c789a50c66) (w 0x15b42d98001049a 0x20bc4078801100e 0x146464d880b0b2e 0x10bc1678b568047)) (q (w 0x2540418873111e 0x3241a186270126 0x7b4011804d1116 0x1dac105820d03d6) (w 0x76440388110fb6 0x16cc007803b1936 0xa640dd8001112a 0x934015889d007e))))) (q (q (q (q (w 0x7c43f8009110a 0xc3a006c00d0356 0x54075400f87be 0x6ec01483790a86) (w 0xfc2078285136e 0xa40e640158b06 0x2214015889d0376 0x1dc07340238012)) (q (w 0x104414281bb0052 0x8c0e18253002a 0x36c44740158b06 0xa14014810d0366) (w 0xfc13388151012 0x8e44a887f037e 0x97a013c5870069 0x294c1448c730166))) (q (q (w 0x2214015889d11b2 0x2cc696402f8012 0x4d452982890d6a 0xac44e8029039a) (w 0x222c0118009110a 0x22140158cc7004e 0x103c0c980150012 0x65a011c899007e)) (q (w 0x38c01040278da6 0xa0c20e888f081a 0x238411180a90166 0x2562010c40f0326) (w 0x226c10986cf101a 0x10341628477004e 0x39c529837902fe 0x4c0108289132a)))) (q (q (q (w 0xa40d981cd002e 0xa64015889d005e 0x225443f8009110a 0x226401f840f002a) (w 0xd4c00f800d0046 0x1bf40f681a88043 0x16fc2d580830f76 0x14640d9820904fa)) (q (w 0x202440e877f0686 0x99c40d87e3102a 0x99c40d87e3146e 0x23841a18021037e) (w 0x21fc00488850532 0x64c00a88950446 0x8c44c803f081e 0x17a010c01f001a))) (q (q (w 0x3e2c38697001e 0x9e3b3809d12e5 0x21cc01389cb111d 0x6cc007805904aa) (w 0x222c2c3802f0386 0x5444a80230042 0x226401f840f0326 0x24442800d0532)) (q (w 0xba004c01f10fe 0x226400480d5132e 0x9b41034009801a 0x4444e400d910a) (w 0x34008c02b0516 0x22644cb800910de 0x561308206801b 0x62c297880d04ed))))))) (q (q (q (q (q (q (w 0x225430e889b19b2 0xc941a0835c803f 0x8e444780cd033a 0x110c44e815503f6) (w 0x1b5c18a82151386 0xafc2e888490246 0x68c445856b1456 0x2a400a81a5112a)) (q (w 0x14003801b0512 0x98406a81b703b6 0x5c44d8811a8043 0x1f4c4058127111e) (w 0xe3c42c83b31006 0x85435e859b04ee 0x31e2011c5a1062e 0xb0c20640298882))) (q (q (w 0x9e4014888f0816 0x9dc42f88590efe 0x223a015c2a30d7a 0x216440180298052) (w 0x22740d38bb5071e 0x1ddc47a83c5035e 0xac18d81551966 0x83c439809710aa)) (q (w 0xa8c4e98023057a 0x1684010889b078e 0x2a40d1888b10de 0x6c0d288950512) (w 0x1c30e80150016 0x3540db81db000a 0x8608e8a5504c2 0x109442c840b0051)))) (q (q (q (w 0x8e444e819d176a 0x32cc3bb88f5078a 0x2154015831b02aa 0x226c66c8873012e) (w 0x87414a82bf057a 0x1c00280210432 0x6dc0ed801b0016 0x47452a82890152)) (q (w 0x68c0d2888b112a 0x3544378261002a 0x27ac10f40158c3a 0x223c0d9829f02e2) (w 0x3400a887f0043 0x21437d40238012 0x1e0447e86f500ae 0xbe428e8853011e))) (q (q (w 0x226c0c5801f176a 0x2254000889d0c3a 0x28542cf82fa803f 0x3c42f984c508d6) (w 0x1a8c35281e703de 0xa3c1488057010a 0xa6336878111fa 0x33404b8a7b0245)) (q (w 0xae14f806904fa 0x22f419180f710e5 0xa4435e8ae10a6e 0x1e0401488c1020e) (w 0x7c01587750ef6 0x15cc2d98001053e 0x295403082cd112a 0xa6170889d0cda))))) (q (q (q (q (w 0x3400a887f10de 0x2410888950046 0x25c1de402f8356 0x31f402b8085049e) (w 0x226c0c5801f138e 0x225400085730b66 0x23f43c08695053e 0x104c0b0839c803f)) (q (w 0xac1598d110efa 0x11dc1fa861d0ce6 0x214c5da40318d2a 0xc444d801f803e) (w 0xc614f88950b66 0x21cc16786cb128d 0x45c06380970ffa 0x16cc380813718fa))) (q (q (w 0xd623b829f0ae6 0x22fc01dc6d703e9 0xc444e80351136 0xbc00b8013081a) (w 0x5443f886f0356 0x84444a8023001a 0xec44e402f8012 0x22540d98031117e)) (q (w 0x33400d8a2c8077 0x76c439889d02c2 0xb0436b8311055e 0xa7c01d86930d16) (w 0x6cc01482890152 0x7a01dc0d5112a 0xa7c44a81b30b66 0xac4196401f9136)))) (q (q (q (w 0x20bc1f0814f0286 0x76c4058243127e 0xc7c1d3800b0a6e 0xb742b983530c3a) (w 0xb2c35e8bf4807f 0x103404680a505f2 0xd400f889d007e 0xa4144803b1136)) (q (w 0x187406a886f0366 0x21fc10888950b66 0x2254011802f002a 0x7e004800d0422) (w 0x1dac1e483c11595 0x25c42f867d141a 0x199c65a8b850d96 0x6cc2d9829f0002))) (q (q (w 0x9f433680c28053 0x56c04b889d0826 0xab4014889b1a22 0xc1bf8477085e) (w 0xd0430e83f5054e 0x9f2001c1b3053e 0xc0b8888f111a 0x41a0886f0366)) (q (w 0x84444a4003853e 0x90c2f9814f0006 0x2ec0168ba7174a 0x8a410380a9038a) (w 0x68c4488cb10512 0x5443f80d5195a 0x7140ad883a8007 0xb7c144814f0172)))))) (q (q (q (q (q (w 0xa606a893f04ba 0xbe20680130e1d 0x1a2401885d51139 0xba018c8950366) (w 0xa406a803104d2 0x22542f480230c3a 0xc4458211003e 0x24437801510fe)) (q (w 0x2212001c00d0c3a 0x21bc001800d8022 0x3443740038012 0x116c18e40118012) (w 0x150c4db8689074e 0x202464d88950a7e 0xabc0be855b102a 0xd4c5b885f90246))) (q (q (w 0x103c00088990ae2 0x76444a40158686 0x21cc11880970a7e 0x226436b88bd129e) (w 0x28144db8894803f 0x10b417783c306ca 0x227400a88910856 0xd4c0b7886f003e)) (q (w 0xe9c1e640159132 0x21cc44886bd0d96 0x32401a8c4d081a 0x6cc010808d012e) (w 0xa7c1a9886f03b2 0x7e33388990b6e 0x253c35e8b370561 0x8c418f888f02e2)))) (q (q (q (w 0x225429f8543136e 0x199c4d7889d003e 0xa7c00a889b0b6e 0x6fc0e581d1050a) (w 0x97449f824310de 0x15c4130887f04d6 0x16a00ac26d1132 0x227435b86bb0d7a)) (q (w 0x226c2db8667135e 0x116a00fc29f1132 0x8619683310566 0xe9c1f285df0a89) (w 0x326c44a81bb0042 0x2dc43d782af100e 0x7c0ad889d0bf2 0x10ec44c857106a6))) (q (q (w 0x53c0a1886f1122 0x5414480a90172 0x24fc135887f05be 0x24008826d04c2) (w 0x158a00ac2430006 0x21fc44c83f70d7e 0x9b413082431136 0x6cc31482e88043)) (q (w 0x15b44408667003e 0x22641218253112a 0x226c130887f04da 0x8444e893f05be) (w 0x20443bf802a803f 0xfdc010cc9b0366 0xa240a7815b113a 0x21fc136889910de))))) (q (q (q (q (w 0x7c49f82df04c2 0x2400180151116 0x253c2f98c388047 0x227440386d71196) (w 0xfdc00080211936 0x21fc00f8023037e 0x21bc13682611132 0x5444580030012)) (q (w 0x36004886f001a 0x560b0873713dd 0xdd402a8599010d 0x161c17a82a50c8e) (w 0x624165401f858e 0xac4010c31b062e 0x2264511889d05c2 0x10e421d888b003e))) (q (q (w 0xae40fe8673085e 0x103c0c981b30a4a 0x22745118898803f 0xc6a011c2b1058e) (w 0xae14480299966 0xcb41ee805509d9 0xb2c44582cf0ade 0x29541848a3b05fa)) (q (w 0x22641f9802b05be 0x19cc000889d1446 0x103c2de852503fa 0xc615c81b30046) (w 0xc4010c2e10041 0xae40fe86730046 0x34c44e40238366 0x3222018c2cd05c2)))) (q (q (q (w 0x1f6c47e841f0a9a 0x132c01e89a110a6 0x16f428c82b90002 0x1b6c01b8898806b) (w 0x2a435e8035113a 0x8c01882890056 0xae4437840f003e 0x15ac639401f8366)) (q (w 0x8e0d985190a5e 0x1cf468181ed1649 0x23c23281310e9e 0x216463e867f012e) (w 0x202c3c087610efe 0x199c01188071022 0x21bc28c85bd003e 0x7e15c83f50002))) (q (q (w 0x1af436580210315 0x2a9c44e40218ce6 0x902011c2cd05c2 0x10340b1859b0b32) (w 0xcf416e805f0a8a 0x8c14480b9000e 0x8413b885311fa 0x76c2c188990b6e)) (q (w 0x7f433981bb03ba 0x8c435d889c8057 0x53c2a2843b02da 0x2ec19e888b00ba) (w 0x224443782530376 0x31ca018c8990512 0x401880378b06 0x7c44a802b0572)))))))) (q (q (q (q (q (q (q (w 0xc435e80288063 0x7c44a802b0512 0x19242cc815e8053 0xae2c182fd0c8e) (w 0x1af436086bf1132 0x25ec0974031913a 0xae163802a8077 0xc401d80371131)) (q (w 0xb3452a82e1113a 0x7e00f88950052 0xc6a014c4390489 0x52018c2c3060a) (w 0x172c1c24015812e 0xe8c25c84a7196e 0x1a5400a8873057a 0xf0c67340158ce6))) (q (q (w 0x17cc11d88990432 0x1adc35d823f0d7a 0x23d42118015113a 0x222c217803106c2) (w 0x14016802f0816 0x76c00d80070016 0x31cc0db87230ad6 0xa2405486670546)) (q (w 0x2e00f887f10de 0x5643f872314a9 0x61402380a50251 0x168414e8cd88063) (w 0x2344147867903ce 0x8c43688650f12 0x1af418582c71132 0x227433082cd0ce6)))) (q (q (q (w 0x1954033403785c2 0x7c00a800a807f 0x4400680030012 0x1f9c01f84168017) (w 0x1aac43588690fc6 0x82200ac3430bf2 0x2c2444a81b313d6 0xf6c2d080151132)) (q (w 0x10bc18084c51122 0xcc18e832d1116 0xacc44e800100f2 0x225429d83da802b) (w 0x78c070889903b2 0x21fc04b801503b6 0xa5416082bf10e6 0xb340918191055e))) (q (q (w 0xb8444e866d14aa 0xb040528098802b 0x3c406b88731a22 0x226c1fa829f0522) (w 0x19b452a8061059a 0x31aa00fc2e1113a 0xfe15f84bb030a 0x3c401f822110e5)) (q (w 0x3444018403f8522 0xafc01f82a110e6 0x1dfc3c4801f10fe 0x104c066802310da) (w 0xb3444d83f51132 0xb8444e866d14aa 0x9f411b8774803f 0x1922018c0970366))))) (q (q (q (q (w 0x22542c185d31a2a 0xa5415f887f0062 0x4e445e819710e6 0x18444e8015003e) (w 0x226c1668a5505c2 0x644157831a802b 0x1160dd82dc807f 0xb6c38282751231)) (q (w 0xc43be832305b2 0x25c44e827d0162 0x34440ad81550b16 0x108c23b825b117e) (w 0x6ac175802f053e 0xb74009801710fe 0x14642b780bb0e46 0x21bc4458045112a))) (q (q (w 0x164030828907ea 0x4c482404d9136 0xcc0ed80bb002e 0x541448059009a) (w 0xccc1b0401390de 0x96c157802f16ae 0xce1448cb30636 0x96c25d81950565)) (q (w 0xcc05c8269005e 0x226c00a82890026 0xc004886f0016 0x2262005c011001a) (w 0x324c2c3889503b2 0x1a24213887f02de 0x48c18282f1057e 0x22640db84148027)))) (q (q (q (w 0xb42c3889503b6 0x2c200acc7304a6 0x22540d58519064a 0x22f40ca804505ba) (w 0x109c1a587710dae 0x32cc009836507ae 0x9a4447825b0286 0x5bc4458c730ad6)) (q (w 0x4e1448171002a 0xfb42d485bb0299 0x28445a080b107d6 0x146465a83250c3a) (w 0x222c2b5889502ee 0x2962017c2a30cce 0xce66882bd16be 0x58c0d6858b1169))) (q (q (w 0xc6c18a803310fe 0x34420081550642 0xfb438387d31122 0x217c42c83e907d6) (w 0x16844f6867f13f6 0x160c0ed85450036 0x199c151802f0376 0xa2405480131136)) (q (w 0x11040b7826918e6 0x223c0b880151116 0x2c2009c47710de 0x6ac28c8325053e) (w 0x1c8c16e889510fe 0x6cc0584033808a 0xaf44394045853e 0x121c24983f3009b)))))) (q (q (q (q (q (w 0x21fc54c889b005e 0x5dc28c8325008a 0x13e445856b112a 0x21cc0c482bd0251) (w 0x902028c4870926 0x155418a85f3041e 0x34447a819f02aa 0x274446588910dda)) (q (w 0x214c32a83e907da 0x27b433f89fb10ba 0x226c33382a300a2 0x2a4000887f0bc2) (w 0x1c00d85250512 0x15142d081db000a 0x2954009804f0376 0x222c220856b0066))) (q (q (w 0x5c4639801510de 0xc005888f0012 0x146006801104d2 0x40c1c4838d0bd9) (w 0xc5416581210292 0x217c38380d102aa 0x2a444d802104ee 0x11d2010c5a11132)) (q (w 0x32cc0ca81010632 0xb04342831b0286 0x5540668a1c80a7 0x175418a8123113a) (w 0xa7c0108ab500a6 0x1c002805103fa 0x76c2a288990036 0x4c02781bb0b06)))) (q (q (q (w 0x11040198a550512 0x9a42b580151116 0x34001886f18e6 0x240b8888f0022) (w 0xe407b40058016 0x2e2b7803c800f 0x2c3c0d8892f0689 0x1ee43f3827b0232)) (q (w 0x21a43bf88b91012 0x334553886d10ca 0xafc091843f0826 0x14642b681d910fe) (w 0x226444e866d0002 0x33467d8aa68027 0x313c44a40158826 0xc6a009c09b0026))) (q (q (w 0x6e157803f072a 0x16844398cb710fd 0xf5414a82a1053e 0x227400d83c3002a) (w 0x222c14088990ae2 0x4e43781c30026 0x2a8c3f3858f0aa9 0x2b8c4908b5110d2)) (q (w 0x18437f8427098a 0x19b42fc800100be 0x5bc1e18571087e 0x22745b8889106a6) (w 0x5405c842a802b 0x2dc40b783651122 0x22741fa886f06a6 0xa844cd40158036))))) (q (q (q (q (w 0xafc5d1877f10e6 0x764623887f103a 0x222c04d8c4f112a 0x6c20980cd002a) (w 0x4c16682d905b6 0x21bc0e181bf113a 0xd8c34540139132 0x8c40d0838b071a)) (q (w 0x1b5c4a7801b117a 0xfd40e1801305c2 0x85c03e87528027 0x176c57285d514aa) (w 0xdea00ac2bf1456 0xb3452a80610062 0x4e445e88730542 0xc940224021913a))) (q (q (w 0x160c44588950a32 0x222a018c56b0b0e 0x2764216842906d2 0x9c3be88910fae) (w 0x122415081b304a2 0xcc07488948067 0x1f402f8143028e 0x70c01082270636)) (q (w 0x21fc01888bd10e6 0xce04d8139002a 0x6ac27180271121 0x1d432481e5076e) (w 0x2a540ad82e500fa 0x21cc15081c30066 0x5443f8031117a 0x82013c09b0272)))) (q (q (q (w 0x21fc013801b05c2 0x21bc0098139002a 0x31245a040138386 0x222c192856f005e) (w 0x13443f4015912a 0x5402284930043 0x1464220856f064a 0xf6417e88951116)) (q (w 0xee418d8a550056 0x198404d83f3052a 0x5644484015913a 0xa8c11589f90156) (w 0xa1c52a83d902de 0x1b042438661059a 0x74c0c34027913a 0x1f4c0928aef0776))) (q (q (w 0x21643fe81ab0e9a 0x314c43980a710be 0x5540ba8a690156 0x9c18b831b052a) (w 0x5421f84870d82 0x21bc04d83f50386 0x5644e80131136 0x2bbc016816f1945)) (q (w 0x58405780a7098a 0x10fc04d83f5020a 0xd942154027890e 0x326430988f502de) (w 0x21fc65c8031112a 0x21cc0ba8315057a 0x6ac3a687d3004e 0x314c448885f10b2))))))) (q (q (q (q (q (q (w 0xfd40e1822b14d2 0x10fc35e889d0136 0x54163848710de 0x21ca013c0131136) (w 0xa5415d831502ea 0x4c44d81c3004e 0x1a7c0b78856804f 0x2ac0d5889110ca)) (q (w 0xa8c4fb822b13f2 0x9c16682df050e 0x1af4163843f090e 0x26c44e8661002a) (w 0x56009889b10de 0xe2c1d7804b0595 0x79400c8583067e 0xcd4170839f0d3e))) (q (q (w 0x1bc03e83b902ea 0x1b6c5df805f00ea 0x312411e4019952a 0x1f400c81ab039e) (w 0x17c43980a7087e 0x1b6c5df81750772 0xfd40e18015152a 0x56009889b10de)) (q (w 0x1b2c05587fd11bd 0xee4439843f090e 0xc6c262815502ea 0x6617088990d6e) (w 0x1d343e9802d15dd 0x121c507885f10b2 0x29c0b0891d1116 0x1ff444c83f510e6)))) (q (q (q (w 0x10fc04d84870156 0x2e72013c77110de 0xd941e18427098a 0x2254309888b02de) (w 0x2eac65c85b71122 0xc5415e866710fe 0x22641fa802702ea 0x121c21f86bd05c2)) (q (w 0x543b880190562 0x226c43781c30136 0x6ac13e40278026 0x10fc2438c27004e) (w 0x1dc400c86bd0562 0x226c437809b0386 0x2dba00cc0150026 0x11cc0318873052a))) (q (q (w 0x227444d8385019a 0x21fa013c8990316 0xf3c166803b006e 0x222a015c2a3062a) (w 0x6ac2aa85710c26 0x314c40a8655112a 0x124c1c38c5b06aa 0x19842fc809b0002)) (q (w 0x24441e8afc805f 0x147c07e40319676 0xcac2b8862a8067 0x22d43ce824f0aea) (w 0x124401987b51232 0x1f4c40c8ae30062 0x216442d81ad11fa 0xb6416d878b10a6))))) (q (q (q (q (w 0x26c01d81d9025e 0x21fc2db86610bf2 0x5140178873057a 0x6e4309402f8136) (w 0xb2c2498355112a 0x184a018c89b10e6 0x7643c588950356 0xc415e887f0b6e)) (q (w 0xac01784411116 0x62c01383b90546 0x5444c8019113a 0x21bc04d80131136) (w 0xe42009c1c3037e 0xc042134015987a 0xd0c18d8891070a 0x7fc2ad8023098a))) (q (q (w 0x17e444788cb11fa 0x15c444e86bf0ce6 0x6e441f40199132 0x19e409785a110fe) (w 0x222c0b7801910a6 0x19840008175189e 0xa8c00a88950d7e 0x10aa011c89d1132)) (q (w 0x6f444740278602 0x227444c8015112a 0x19e409785a110fe 0x227444c86bf0cc2) (w 0x74183838e805f 0x762c282ad066e 0x74445816f0031 0x3341dc802b0596)))) (q (q (q (w 0x1dfc1288a010356 0x25c017885310be 0x5444a802310e6 0x223c000886f0546) (w 0x226444e86bf0ce6 0x70c140801a802b 0x28f40e78ca88033 0x4c447831b0d0a)) (q (w 0x2d442628ca2803b 0x22fc34585a10047 0xf0c448833d02d6 0x1614445816f16e2) (w 0xae2fc856b039e 0x26da017c59f117d 0x400e83130056 0x1a4a00ec013111e))) (q (q (w 0x8c1b0402b805e 0x222c0b784050786 0x26dc2b585850a72 0xc5c01585a10d06) (w 0x19b40ec8895003a 0x17e400081c303ee 0x21bc04b8013111e 0x315200ec87f10e6)) (q (w 0x7c209801d0582 0x2274447886f0032 0x5444d819b1132 0x660df81c30026) (w 0x766238abb04f1 0xa8400e814b1129 0x34009888f037e 0xafc09180cd0006)))))) (q (q (q (q (q (w 0x440ba8873012e 0x2443780050386 0xafc091801f062a 0x226400a889b0032) (w 0x223c0e181bf10de 0x3400880050026 0x5644e80090006 0x13fa00cc139032d)) (q (w 0x2a454d80d106ae 0x10b446587071002 0x1314429885f10ba 0x5842af89ef1122) (w 0x25c15d8029091e 0x110c0b786c10002 0x11c08f401d9116 0x29418a82cd14aa))) (q (q (w 0x21fc00e887302ea 0x1464447888b0016 0xf7c044401f8d82 0xc5416f8a550d3e) (w 0x2d451c402382ea 0x27bc42f877f005a 0x21cc04b82bb0053 0x226c00f85870046)) (q (w 0x6fc17683f30032 0x187444e888f0386 0x25c0144019912a 0xe04605401f85da) (w 0x340c01a85350e9e 0x30407d880b011e 0x21643c589830196 0x16f40d980bf10a6)))) (q (q (q (w 0x146415e887f12ba 0x7a011c6c1052a 0x22742c382950c3a 0x295418583d8803f) (w 0x8c00f88728053 0xc6a00fc353113a 0xae16380238772 0x224200fc029003e)) (q (w 0x16f40d983010192 0xaf4167887f063a 0x7c41c180ce805f 0xfc40d88bfd01e6) (w 0x28e4148899907de 0x20543bf87890f72 0x14640008267103a 0x2242018c56f0cc2))) (q (q (w 0x21cc04b8031004e 0x295403082fd005e 0xee418d82cd050e 0x9e14a81bf058e) (w 0x1b0400e800b0041 0x7c445816f004e 0x227444781c3037e 0x2f84087400b8a32)) (q (w 0xa4c60e8205059a 0x1142d5839b01ee 0x1e0428c856f0412 0x23043be87050eea) (w 0x25c0d982510ef6 0x44c0038110803b 0xe3c345858b08ee 0x51c0a08a15076e))))) (q (q (q (q (w 0xc6c02f83d102c2 0xa405682270036 0x1c1400e888b0b0e 0x9443ba877d1306) (w 0x21fc04b81b30cda 0x4e416082bf10e6 0x6414a800b1136 0x223c0e181bf112a)) (q (w 0x21bc00a88e5113a 0x440028013111e 0x1e0048003001a 0x12432485d30595) (w 0x38c5ab400b8b06 0x1b6c17083610d6e 0x8d42ee812c802b 0x6e36d81d48033))) (q (q (w 0x6443f81b304a1 0x15541c7881d0efe 0x138c4a785f30c0a 0x222c2b780150036) (w 0x25c0158001037e 0x225428c886f10e6 0x2efc02f807d0016 0xe7c0e18a9502ea)) (q (w 0x4c44786db05c2 0xdfc21081928017 0x1a7c00b800f0036 0x1f403a800b0b0e) (w 0x2a5436d8bbf00be 0x1d9444a400b8386 0x21cc04b82cb03b2 0x1adc18d84e302ea)))) (q (q (q (w 0x3e43f82e11132 0x2dc44a866701fd 0xb2c01280a50082 0x1af436b889b002b) (w 0x1dc40e1887f001e 0x13141b5400f9132 0x251c27d842f1116 0x21741dd880109fe)) (q (w 0xaa40b0848f0fee 0x5e35e82b10626 0x313c1e0827f1129 0x2004445825109f6) (w 0x2174221877f0e9a 0x123c154890b10be 0x131417181550d96 0x199c00b86b70636))) (q (q (w 0x10c44d8873012e 0x7f415f82bd18e2 0xb8444c8771001e 0x14641e5400f80c2) (w 0xccc2b5889506ee 0x222c1b68c4f088e 0x200412889470356 0x217c42e88cb0efe)) (q (w 0x123c04b8a0f10a6 0xee403e86bd10e6 0xc5c44d815502ea 0x9400785d5062a) (w 0x226400081c3037e 0x111c0b7400f85c2 0x23d4273842d0852 0x3e0e1800f00be))))))))) (q (q (q (q (q (w 0x9dc2f988f910a5 0x5e17080010d76 0x246c2fd836713e5 0x336435e80168033) (w 0x6fc0ad86b71136 0x22542b6851905c2 0x14003800b1132 0x24001800d0022)) (q (w 0x30e41f78018802f 0x232c3b088191002 0x214c42d885d0366 0x33643338277189a) (w 0xc6c35e86d71136 0xab400b84c5028e 0x40df82ed085e 0x3c448877105c2))) (q (q (w 0x4ac4378013111e 0x226444a856d0a32 0x4400280070016 0x60048003001a) (w 0xba41a883a916ad 0xccc0008377002e 0x3c0c98c4f005a 0x34009888f0016)) (q (w 0x17c001800910de 0x1400881c3000e 0x151411886ba8003 0xb8400b81bb067a) (w 0x223c003800b0386 0x3400880050026 0x283a00cc0030012 0x226c5ab84771736)))) (q (q (q (w 0xd841e186bd0dae 0x13140a382e90636 0x4445843b0032 0x226417081c300be) (w 0x1c005800f1122 0x440028013111e 0x244378003001a 0x31340968b008003)) (q (w 0xd846278895078e 0x1dc411a8b570cce 0x1b5c44d86bd1132 0x70c1c681a1129e) (w 0x6602c80e3068e 0x21fa00dc2b10045 0x56c44d8771002a 0x222c2c2836c802b))) (q (q (w 0xaa442e8801128e 0x6e44398161091e 0xb8400d8015057a 0x79200ac15b1136) (w 0x251c0d5888b0b0a 0x21743bf880104a2 0x25c24782a910be 0x5540ba807510e6)) (q (w 0xb8400d8015062a 0x1af400b815b1136 0x400d80190d6e 0xb840058899001e) (w 0x21bc009888f000e 0x4400680030012 0x50386 0x0))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h58 h60 h89 h91 h92 h123 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u84 := (R (R (R Z3996 u20 20) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u90 := (R u121 (R u91 (R u89 Z1265 89) 91) 121)
  have u93 := (R u121 (R u91 (R u89 Z1274 89) 91) 121)
  have u81 := (R u121 (R u91 (R u89 Z1276 89) 91) 121)
  have u73 := (R u121 (R u91 (R u89 Z1277 89) 91) 121)
  have u26 := (R (R (R Z4031 u60 60) u90 90) u124 124)
  have u29 := (R (R (R Z4062 u60 60) u93 93) u124 124)
  have u66 := (R (R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81) u97 97)
  have u2 := (R u66 Z35 66)
  have good : Claims4 f s1453084 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1082,(R Z2143 u58 58),Z2824⟩,⟨⟨Z386,Z4015,Z386,Z386⟩,(R u91 (R u89 Z1378 89) 91),Z2336,(R Z3184 u58 58)⟩,⟨(R (R (R Z646 u69 69) u73 73) u93 93),Z1629,Z2465,Z3333⟩,⟨Z796,(R u37 Z1875 37),Z2685,Z3589⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u20 20),Z3805,(R (R (R Z164 u2 2) u3 3) u20 20),(R (R (R Z164 u2 2) u3 3) u20 20)⟩,(R u7 Z1132 7),Z2201,Z2863⟩,⟨Z479,(R u29 (R u26 Z1506 26) 29),Z2358,Z3232⟩,⟨Z700,Z1723,(R u57 Z2503 57),Z3388⟩,⟨(R u1 Z817 1),(R u37 Z1914 37),Z2753,Z3647⟩⟩,⟨⟨⟨(R u66 Z284 66),Z3840,(R u66 Z284 66),(R u66 Z284 66)⟩,Z1177,Z2238,Z2906⟩,⟨Z549,Z1542,Z2378,Z3267⟩,⟨(R u71 Z733 71),Z1765,(R Z2590 u113 113),Z3449⟩,⟨(R (R (R Z938 u3 3) u20 20) u27 27),Z2025,Z2773,Z3689⟩⟩,⟨⟨⟨Z334,Z3880,Z334,Z334⟩,(R u84 Z1219 84),Z2276,(R u57 Z3106 57)⟩,⟨Z579,(R u91 Z1586 91),Z2418,Z3305⟩,⟨Z771,Z1844,(R (R Z2641 u113 113) u123 123),Z3519⟩,⟨(R (R u84 Z1020 84) u92 92),Z2057,Z2797,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3776,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,Z1097,(R (R Z2166 u105 105) u122 122),Z2841⟩,⟨⟨(R u1 Z402 1),Z4106,(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R (R u91 Z1392 91) u92 92) u123 123),Z2342,Z3204⟩,⟨Z654,Z1635,Z2478,Z3341⟩,⟨Z800,(R u101 Z1891 101),(R Z2694 u124 124),Z3596⟩⟩,⟨⟨⟨(R u84 (R u66 Z181 66) 84),Z3825,(R u84 (R u66 Z181 66) 84),(R u84 (R u66 Z181 66) 84)⟩,(R u7 Z1145 7),(R (R Z2219 u105 105) u123 123),Z2880⟩,⟨Z493,(R u29 Z1510 29),Z2365,Z3236⟩,⟨Z704,(R (R Z1734 u2 2) u33 33),Z2551,Z3424⟩,⟨(R Z833 u25 25),(R u101 Z1933 101),Z2758,Z3654⟩⟩,⟨⟨⟨Z288,Z3855,Z288,Z288⟩,Z1191,Z2253,Z2911⟩,⟨Z559,(R (R Z1549 u90 90) u93 93),Z2385,Z3274⟩,⟨(R u71 Z742 71),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2594,Z3455⟩,⟨(R u91 Z961 91),Z2031,Z2781,Z3701⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3884,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1224,(R u37 Z2285 37),(R u57 Z3116 57)⟩,⟨(R Z595 u92 92),(R u91 Z1598 91),(R Z2430 u103 103),(R Z3315 u124 124)⟩,⟨Z775,Z1849,(R (R Z2646 u113 113) u123 123),Z3531⟩,⟨Z1024,(R u57 Z2067 57),Z2801,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3783,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,Z1117,Z2172,Z2850⟩,⟨⟨Z444,(R (R Z4144 u60 60) u124 124),Z444,Z444⟩,(R u29 (R Z1470 u25 25) 29),Z2346,(R Z3208 u125 125)⟩,⟨Z675,Z1647,Z2484,Z3359⟩,⟨Z804,Z1905,(R u37 Z2710 37),Z3616⟩⟩,⟨⟨⟨Z185,Z3829,Z185,Z185⟩,(R u71 Z1163 71),Z2224,Z2884⟩,⟨(R (R Z519 u3 3) u27 27),Z1514,Z2369,Z3257⟩,⟨(R u7 Z714 7),Z1752,Z2564,Z3433⟩,⟨(R u26 Z873 26),(R u101 Z1938 101),Z2765,Z3661⟩⟩,⟨⟨⟨Z293,Z3868,Z293,Z293⟩,Z1202,Z2260,(R u57 Z2923 57)⟩,⟨Z568,(R u29 Z1556 29),Z2394,Z3284⟩,⟨(R u71 Z751 71),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2611,Z3469⟩,⟨(R u84 Z1003 84),Z2049,Z2788,Z3708⟩⟩,⟨⟨⟨(R u71 Z363 71),Z3961,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1228,(R u101 Z2304 101),(R u57 (R u29 Z3124 29) 57)⟩,⟨Z599,Z1610,Z2439,Z3319⟩,⟨Z780,Z1858,Z2653,Z3550⟩,⟨(R u29 Z1038 29),(R u57 Z2080 57),Z2805,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z3789,(R u66 Z87 66),(R u66 Z87 66)⟩,Z1125,Z2192,(R Z2857 u103 103)⟩,⟨⟨Z453,(R (R Z4162 u60 60) u124 124),Z453,Z453⟩,(R u29 Z1502 29),Z2352,Z3214⟩,⟨Z690,(R Z1655 u92 92),(R u57 Z2490 57),Z3382⟩,⟨Z808,(R u37 Z1910 37),(R u101 Z2729 101),Z3620⟩⟩,⟨⟨⟨Z267,Z3833,Z267,Z267⟩,(R u71 Z1171 71),Z2230,Z2888⟩,⟨(R u91 Z538 91),(R u26 Z1518 26),Z2373,(R Z3262 u123 123)⟩,⟨(R u7 Z722 7),(R u66 Z1756 66),Z2579,Z3439⟩,⟨(R u84 Z903 84),Z1957,Z2769,Z3668⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3876,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1210,(R Z2270 u124 124),(R u57 Z3010 57)⟩,⟨Z572,(R u29 Z1568 29),Z2409,Z3298⟩,⟨Z761,Z1839,Z2618,Z3488⟩,⟨(R u84 Z1012 84),Z2053,Z2793,Z3715⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4008,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R u26 (R Z1311 u25 25) 26) u58 58),Z2330,(R Z3180 u58 58)⟩,⟨(R u29 Z615 29),Z1616,Z2458,Z3324⟩,⟨Z790,Z1867,(R u84 Z2677 84),Z3566⟩,⟨(R (R (R Z1074 u69 69) u81 81) u93 93),(R Z2138 u58 58),Z2811,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),Z3763,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33)⟩,Z1083,Z2156,(R Z2832 u39 39)⟩,⟨⟨(R u1 Z389 1),Z4075,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u91 (R u89 Z1379 89) 91),Z2339,Z3198⟩,⟨(R (R (R Z651 u69 69) u73 73) u93 93),Z1630,Z2468,Z3335⟩,⟨Z797,(R u37 Z1876 37),(R u84 Z2686 84),Z3591⟩⟩,⟨⟨⟨(R u66 Z178 66),Z3806,(R u66 Z178 66),(R u66 Z178 66)⟩,(R u7 Z1135 7),Z2203,Z2866⟩,⟨(R u66 Z481 66),(R u29 (R u26 Z1507 26) 29),Z2359,Z3233⟩,⟨Z701,Z1724,(R u57 Z2506 57),Z3390⟩,⟨(R u1 Z821 1),(R u37 Z1915 37),Z2754,Z3651⟩⟩,⟨⟨⟨(R u66 Z285 66),Z3841,(R u66 Z285 66),(R u66 Z285 66)⟩,Z1182,Z2241,Z2907⟩,⟨Z550,Z1546,Z2381,Z3268⟩,⟨(R u71 Z736 71),Z1773,(R (R Z2591 u113 113) u122 122),Z3451⟩,⟨(R u91 (R u84 Z948 84) 91),Z2028,Z2776,Z3690⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3881,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u84 Z1220 84),(R u37 Z2278 37),(R u57 Z3110 57)⟩,⟨Z581,Z1588,Z2420,Z3306⟩,⟨Z772,Z1845,(R (R Z2642 u113 113) u123 123),Z3524⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z2058 u103 103),Z2798,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3778,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,Z1098,(R (R Z2167 u105 105) u122 122),Z2843⟩,⟨⟨(R Z410 u25 25),(R (R Z4111 u60 60) u124 124),(R Z410 u25 25),(R Z410 u25 25)⟩,(R u26 Z1406 26),Z2343,(R (R Z3205 u122 122) u125 125)⟩,⟨Z656,Z1636,Z2480,Z3351⟩,⟨Z801,(R u101 Z1892 101),Z2700,Z3613⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3826,(R u66 Z182 66),(R u66 Z182 66)⟩,(R u7 Z1149 7),(R (R Z2220 u105 105) u123 123),Z2881⟩,⟨Z497,(R u26 Z1511 26),Z2366,Z3237⟩,⟨Z705,(R (R Z1735 u2 2) u33 33),Z2560,Z3425⟩,⟨Z864,(R u101 Z1934 101),Z2760,Z3656⟩⟩,⟨⟨⟨Z289,Z3857,Z289,Z289⟩,Z1196,Z2254,(R u57 Z2919 57)⟩,⟨Z562,(R (R Z1551 u90 90) u93 93),Z2388,Z3278⟩,⟨(R u71 Z745 71),Z1799,Z2595,Z3456⟩,⟨(R u84 Z997 84),(R Z2034 u39 39),Z2783,Z3703⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3885,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u84 Z1225 84),(R u37 Z2291 37),(R u57 Z3117 57)⟩,⟨(R Z596 u92 92),(R Z1603 u93 93),(R Z2432 u103 103),(R Z3316 u124 124)⟩,⟨Z776,Z1850,Z2647,Z3534⟩,⟨(R u29 Z1025 29),(R u57 Z2070 57),Z2802,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3784,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,Z1120,Z2183,(R Z2853 u103 103)⟩,⟨⟨(R u26 Z446 26),(R (R Z4150 u60 60) u124 124),(R u26 Z446 26),(R u26 Z446 26)⟩,(R u29 (R Z1472 u25 25) 29),Z2348,(R (R Z3209 u122 122) u125 125)⟩,⟨Z678,Z1648,Z2485,Z3372⟩,⟨Z805,(R u37 Z1906 37),(R u37 Z2712 37),Z3617⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3830,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u71 Z1165 71),Z2225,Z2885⟩,⟨(R u91 Z525 91),Z1515,Z2370,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u7 Z716 7),(R u66 Z1753 66),(R Z2565 u58 58),Z3434⟩,⟨(R u26 Z882 26),(R u101 Z1939 101),Z2766,Z3663⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3873,(R Z297 u69 69),(R Z297 u69 69)⟩,(R Z1203 u20 20),Z2262,(R u57 Z2924 57)⟩,⟨Z569,(R u29 Z1557 29),Z2401,Z3292⟩,⟨Z754,Z1818,Z2615,Z3470⟩,⟨(R u84 Z1006 84),Z2050,Z2790,Z3710⟩⟩,⟨⟨⟨(R u71 Z364 71),(R (R Z3977 u60 60) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1232,(R u101 Z2317 101),Z3158⟩,⟨(R u29 Z602 29),Z1611,Z2440,Z3321⟩,⟨Z785,Z1861,Z2659,Z3551⟩,⟨(R u29 Z1041 29),(R Z2086 u33 33),Z2806,Z3753⟩⟩⟩,⟨⟨⟨⟨Z141,Z3791,Z141,Z141⟩,Z1126,Z2193,(R Z2858 u103 103)⟩,⟨⟨(R u26 Z456 26),(R (R Z4165 u60 60) u124 124),(R u26 Z456 26),(R u26 Z456 26)⟩,(R u29 Z1503 29),Z2353,Z3219⟩,⟨Z694,(R Z1657 u92 92),(R u57 Z2493 57),Z3384⟩,⟨Z809,(R u37 Z1911 37),(R u101 Z2736 101),Z3632⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3835,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,(R u71 Z1172 71),Z2232,Z2890⟩,⟨(R (R Z541 u67 67) u73 73),(R u26 Z1519 26),Z2374,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u7 Z723 7),(R u66 Z1757 66),Z2580,Z3443⟩,⟨(R u84 (R u66 Z906 66) 84),Z2011,Z2770,Z3670⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3877,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1212,(R Z2273 u124 124),(R u57 Z3011 57)⟩,⟨Z573,(R u29 Z1569 29),Z2411,Z3299⟩,⟨Z764,Z1840,Z2619,Z3491⟩,⟨(R (R u84 Z1017 84) u92 92),Z2054,Z2794,Z3716⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4009,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R u26 (R Z1312 u25 25) 26) u58 58),Z2332,(R Z3181 u58 58)⟩,⟨(R u29 Z618 29),Z1617,Z2459,Z3325⟩,⟨Z791,Z1868,Z2679,Z3568⟩,⟨(R (R (R Z1075 u69 69) u81 81) u93 93),(R Z2140 u58 58),Z2813,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3764,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,Z1086,(R (R Z2164 u105 105) u122 122),Z2834⟩,⟨⟨(R u1 Z392 1),(R (R Z4076 u60 60) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u91 (R u89 Z1381 89) 91),Z2340,Z3199⟩,⟨Z652,Z1631,Z2473,Z3337⟩,⟨Z798,(R u37 Z1885 37),(R u84 Z2689 84),Z3593⟩⟩,⟨⟨⟨(R u84 (R u66 Z179 66) 84),Z3816,(R u84 (R u66 Z179 66) 84),(R u84 (R u66 Z179 66) 84)⟩,(R u7 Z1137 7),Z2205,Z2869⟩,⟨(R u66 Z484 66),(R u29 Z1508 29),Z2361,Z3234⟩,⟨Z702,Z1726,Z2541,Z3401⟩,⟨(R u1 Z823 1),Z1931,Z2755,Z3652⟩⟩,⟨⟨⟨(R u66 Z286 66),Z3853,(R u66 Z286 66),(R u66 Z286 66)⟩,Z1184,Z2250,Z2909⟩,⟨Z557,(R (R Z1547 u90 90) u93 93),Z2382,Z3272⟩,⟨(R u71 Z739 71),(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R Z2592 u113 113) u122 122),Z3452⟩,⟨(R u84 Z950 84),Z2029,Z2777,Z3691⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3882,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u84 Z1221 84),(R u37 Z2281 37),(R u57 Z3111 57)⟩,⟨Z585,Z1589,Z2424,Z3310⟩,⟨Z773,Z1846,(R (R Z2644 u113 113) u123 123),Z3525⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z2060 u103 103),Z2799,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3780,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,Z1102,(R (R Z2168 u105 105) u122 122),Z2845⟩,⟨⟨Z440,Z4132,Z440,Z440⟩,(R u29 Z1462 29),Z2344,(R (R Z3206 u122 122) u125 125)⟩,⟨Z659,Z1641,Z2482,Z3352⟩,⟨Z802,(R u101 Z1901 101),(R u37 Z2703 37),Z3614⟩⟩,⟨⟨⟨(R u84 (R u66 Z183 66) 84),Z3827,(R u84 (R u66 Z183 66) 84),(R u84 (R u66 Z183 66) 84)⟩,(R u71 Z1158 71),(R (R Z2222 u105 105) u123 123),Z2882⟩,⟨Z500,(R u26 Z1512 26),Z2367,Z3246⟩,⟨(R u7 Z707 7),Z1749,(R Z2562 u58 58),Z3427⟩,⟨(R u26 Z869 26),(R u101 Z1936 101),Z2762,Z3658⟩⟩,⟨⟨⟨(R u66 Z290 66),Z3861,(R u66 Z290 66),(R u66 Z290 66)⟩,Z1197,Z2256,(R u57 Z2920 57)⟩,⟨Z563,Z1553,Z2389,Z3279⟩,⟨(R u71 Z746 71),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2600,Z3458⟩,⟨(R u84 Z999 84),(R Z2035 u39 39),Z2784,Z3706⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3886,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z1226 84),(R u37 Z2294 37),(R u57 (R u29 Z3118 29) 57)⟩,⟨(R Z597 u92 92),Z1606,(R Z2434 u103 103),Z3317⟩,⟨Z777,Z1852,Z2648,Z3545⟩,⟨(R u29 Z1028 29),(R u57 Z2074 57),Z2803,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3786,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,Z1123,Z2189,(R Z2855 u103 103)⟩,⟨⟨(R u26 Z450 26),(R (R Z4155 u60 60) u124 124),(R u26 Z450 26),(R u26 Z450 26)⟩,Z1500,Z2349,Z3211⟩,⟨Z681,(R Z1653 u92 92),Z2486,Z3373⟩,⟨Z806,(R u37 Z1907 37),(R u37 Z2716 37),Z3618⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3831,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u71 Z1167 71),Z2227,Z2886⟩,⟨Z526,Z1516,Z2371,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u7 Z719 7),(R u66 Z1754 66),(R Z2566 u58 58),Z3436⟩,⟨(R (R Z887 u2 2) u20 20),(R u101 Z1940 101),Z2767,Z3665⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3874,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1205 u20 20),Z2264,(R u57 Z2926 57)⟩,⟨Z570,Z1562,(R Z2404 u39 39),Z3293⟩,⟨Z758,Z1819,Z2616,Z3477⟩,⟨(R u84 Z1008 84),Z2051,Z2791,Z3712⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4002,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u26 Z1302 26),(R (R Z2325 u105 105) u125 125),Z3161⟩,⟨(R u29 Z605 29),Z1614,Z2456,Z3322⟩,⟨Z787,Z1865,Z2674,Z3563⟩,⟨(R Z1046 u5 5),Z2117,Z2807,Z3754⟩⟩⟩,⟨⟨⟨⟨Z159,Z3792,Z159,Z159⟩,Z1128,Z2194,Z2859⟩,⟨⟨(R u26 Z459 26),(R (R Z4166 u60 60) u124 124),(R u26 Z459 26),(R u26 Z459 26)⟩,(R u29 Z1504 29),Z2354,Z3221⟩,⟨Z698,(R Z1658 u92 92),(R u57 Z2497 57),Z3385⟩,⟨Z810,(R u37 Z1912 37),(R u101 Z2742 101),Z3635⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3837,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,(R u71 Z1174 71),Z2234,Z2892⟩,⟨Z546,Z1540,Z2375,Z3264⟩,⟨(R u7 Z725 7),(R u66 Z1758 66),(R (R Z2588 u113 113) u122 122),Z3445⟩,⟨(R u66 Z909 66),Z2022,Z2771,Z3674⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3878,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z1213 84),(R Z2274 u124 124),(R u57 Z3013 57)⟩,⟨Z576,(R u91 Z1584 91),Z2414,Z3300⟩,⟨Z768,Z1842,Z2620,Z3500⟩,⟨(R (R u84 Z1018 84) u92 92),Z2055,Z2795,Z3718⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4013,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R u26 (R Z1313 u25 25) 26) u58 58),Z2333,Z3182⟩,⟨(R Z621 u5 5),Z1627,Z2460,Z3327⟩,⟨Z794,Z1869,(R u84 Z2680 84),Z3569⟩,⟨Z1076,(R Z2141 u58 58),Z2815,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3775,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,Z1089,(R Z2165 u105 105),Z2837⟩,⟨⟨(R u1 Z398 1),Z4105,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u91 Z1384 91),Z2341,Z3200⟩,⟨Z653,Z1632,Z2474,Z3339⟩,⟨Z799,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u84 Z2692 84),Z3594⟩⟩,⟨⟨⟨(R u66 Z180 66),Z3823,(R u66 Z180 66),(R u66 Z180 66)⟩,(R u7 Z1139 7),(R (R Z2217 u105 105) u123 123),Z2875⟩,⟨(R (R Z489 u73 73) u90 90),(R u29 Z1509 29),Z2362,Z3235⟩,⟨Z703,Z1729,Z2548,Z3410⟩,⟨(R u1 Z830 1),(R u101 Z1932 101),Z2757,Z3653⟩⟩,⟨⟨⟨Z287,Z3854,Z287,Z287⟩,Z1186,Z2251,Z2910⟩,⟨Z558,(R (R Z1548 u90 90) u93 93),Z2383,Z3273⟩,⟨(R u71 Z740 71),(R (R (R Z1788 u3 3) u33 33) u39 39),(R Z2593 u122 122),Z3454⟩,⟨(R u91 (R u84 Z952 84) 91),Z2030,Z2780,Z3696⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3883,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1222,(R u37 Z2284 37),(R u57 (R u29 Z3112 29) 57)⟩,⟨(R Z593 u92 92),(R u91 Z1597 91),Z2427,(R Z3311 u124 124)⟩,⟨Z774,Z1848,(R Z2645 u123 123),Z3530⟩,⟨Z1023,(R Z2061 u103 103),Z2800,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3782,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,Z1111,Z2170,Z2847⟩,⟨⟨(R u26 Z443 26),(R (R Z4137 u60 60) u124 124),(R u26 Z443 26),(R u26 Z443 26)⟩,(R u29 (R Z1469 u25 25) 29),Z2345,(R (R Z3207 u122 122) u125 125)⟩,⟨Z673,Z1642,Z2483,Z3353⟩,⟨Z803,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u37 Z2706 37),Z3615⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3828,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u71 Z1161 71),Z2223,Z2883⟩,⟨(R (R Z514 u3 3) u27 27),(R u26 Z1513 26),Z2368,Z3247⟩,⟨(R u7 Z713 7),(R u66 Z1751 66),(R Z2563 u58 58),Z3432⟩,⟨Z871,(R u101 Z1937 101),Z2764,Z3660⟩⟩,⟨⟨⟨(R u66 Z291 66),Z3866,(R u66 Z291 66),(R u66 Z291 66)⟩,Z1198,Z2258,(R u57 Z2921 57)⟩,⟨Z567,(R u29 Z1555 29),Z2392,Z3280⟩,⟨(R u71 Z749 71),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2604,Z3467⟩,⟨(R u84 Z1000 84),Z2048,Z2786,Z3707⟩⟩,⟨⟨⟨(R u71 Z362 71),(R (R Z3957 u60 60) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u84 Z1227 84),Z2299,(R u57 (R u29 Z3123 29) 57)⟩,⟨(R Z598 u92 92),Z1609,Z2435,Z3318⟩,⟨Z778,Z1856,Z2650,Z3547⟩,⟨(R u29 Z1032 29),(R u57 Z2076 57),Z2804,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3787,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,Z1124,Z2191,(R Z2856 u103 103)⟩,⟨⟨(R u26 Z452 26),(R (R Z4159 u60 60) u124 124),(R u26 Z452 26),(R u26 Z452 26)⟩,(R u29 (R u26 Z1501 26) 29),Z2351,Z3213⟩,⟨Z686,(R Z1654 u92 92),Z2487,Z3375⟩,⟨Z807,(R u37 Z1909 37),Z2722,Z3619⟩⟩,⟨⟨⟨Z247,Z3832,Z247,Z247⟩,(R u71 Z1169 71),Z2228,Z2887⟩,⟨(R u91 Z529 91),(R u26 Z1517 26),Z2372,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u7 Z720 7),Z1755,(R Z2567 u58 58),Z3437⟩,⟨(R u84 (R u66 Z902 66) 84),(R u101 Z1941 101),Z2768,Z3666⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3875,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u84 Z1209 84),Z2267,(R (R u57 (R Z2929 u25 25) 57) u58 58)⟩,⟨Z571,Z1563,(R Z2408 u39 39),Z3294⟩,⟨Z759,Z1825,Z2617,Z3486⟩,⟨(R u84 Z1009 84),Z2052,Z2792,Z3713⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4005,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R u26 (R Z1310 u25 25) 26) u58 58),Z2329,(R Z3179 u58 58)⟩,⟨(R u29 Z609 29),Z1615,Z2457,Z3323⟩,⟨Z788,Z1866,Z2676,Z3564⟩,⟨(R (R (R Z1070 u69 69) u81 81) u93 93),Z2126,Z2808,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u20 20),Z3801,(R (R (R Z162 u2 2) u3 3) u20 20),(R (R (R Z162 u2 2) u3 3) u20 20)⟩,Z1129,Z2195,Z2862⟩,⟨(R u66 Z477 66),(R u29 (R u26 Z1505 26) 29),Z2356,Z3225⟩,⟨Z699,Z1712,(R u57 Z2499 57),Z3386⟩,⟨(R u1 Z814 1),(R u37 Z1913 37),(R (R Z2748 u113 113) u125 125),Z3645⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3839,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R u71 Z1175 71),Z2236,Z2903⟩,⟨Z547,Z1541,Z2377,Z3266⟩,⟨Z728,(R Z1759 u97 97),(R (R Z2589 u113 113) u122 122),Z3446⟩,⟨Z917,Z2023,Z2772,Z3677⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3879,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u84 Z1215 84),(R Z2275 u124 124),(R (R Z3024 u27 27) u60 60)⟩,⟨Z577,(R u91 Z1585 91),Z2415,Z3304⟩,⟨Z770,Z1843,Z2630,Z3501⟩,⟨(R u84 Z1019 84),Z2056,Z2796,Z3719⟩⟩,⟨⟨⟨(R u71 Z370 71),(R (R Z4014 u60 60) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R u26 Z1314 26) u58 58),Z2335,(R Z3183 u58 58)⟩,⟨Z629,Z1628,Z2461,Z3328⟩,⟨Z795,Z1870,(R u84 Z2683 84),Z3570⟩,⟨Z1080,(R Z2142 u58 58),Z2817,Z3760⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
