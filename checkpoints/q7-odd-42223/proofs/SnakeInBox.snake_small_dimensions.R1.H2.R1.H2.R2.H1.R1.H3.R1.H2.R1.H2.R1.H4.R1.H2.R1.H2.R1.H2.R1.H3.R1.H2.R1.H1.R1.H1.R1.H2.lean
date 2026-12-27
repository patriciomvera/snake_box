import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2373542 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 10201464856) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11611185285) (lf 13758931077) (lf 2023635)) (node (node (lf 1140957193) (lf 139650057355316) (lf 1140957193) (lf 1140957193)) (lf 62125695688745) (lf 102762974726248130400632900) (lf 140204310257855)) (node (node (lf 30238650327059) (lf 14362001487) (lf 30238650327059) (lf 30238650327059)) (lf 9076653869361651826838) (lf 14967087323) (lf 3211559)) (node (lf 6375596059) (lf 9298023808194401632412) (lf 1013430876934635680) (lf 3252619))) (node (node (node (lf 11074084997) (lf 123155772080156) (lf 11074084997) (lf 11074084997)) (lf 10920688686960707141640) (lf 1794253) (lf 2007253)) (node (node (lf 10403094675) (lf 13087752250) (lf 10403094675) (lf 10403094675)) (lf 3959873587) (lf 9003002018649834291348) (lf 8389599345)) (node (node (lf 1253401) (lf 123159664394326) (lf 1253401) (lf 1253401)) (lf 105016045559963) (lf 51132995575837) (lf 3522869)) (node (lf 18144022470681) (lf 106115691405471) (lf 8255299691) (lf 3359103))) (node (node (node (lf 1122313) (lf 983080) (lf 1122313) (lf 1122313)) (lf 1053944579064430763) (lf 13758931085) (lf 8121147481)) (node (node (lf 46731190542357) (lf 117660629778496) (lf 46731190542357) (lf 46731190542357)) (lf 11363716799950764785700) (lf 9076798001593970114710) (lf 3326211)) (node (lf 1269787) (lf 68723570860077) (lf 121510330736797) (lf 3375433)) (node (lf 106113677893777) (lf 9371810785588483047582) (lf 15906726061) (lf 1597575))) (node (node (node (lf 9887797112474236461060) (lf 138550008840236) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8707709976289488437388) (lf 62127843385361) (lf 16846119099)) (node (node (lf 117110136316053) (lf 1597552) (lf 117110136316053) (lf 117110136316053)) (lf 9002857885867424645268) (lf 66526963769417) (lf 3358995)) (node (lf 88521223397525) (lf 103916399665325) (lf 8265145767599913156766) (lf 3539287)) (node (lf 12013887651) (lf 869298094524989600) (lf 1007733) (lf 17046757502)))) (node (node (node (node (lf 1597573) (lf 10469310492) (lf 1597573) (lf 1597573)) (lf 25841275035683) (lf 12027664488512300269574) (lf 1728691)) (node (node (lf 11879456909) (lf 13087719478) (lf 11879456909) (lf 11879456909)) (lf 62126769446957) (lf 102762974726246480931749908) (lf 1148555359906676926)) (node (node (lf 84023517546408279781031942) (lf 983119) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106115288719513) (lf 14967070931) (lf 3506473)) (node (lf 10805829787) (lf 35738356244535) (lf 1941669) (lf 3449251))) (node (node (node (lf 13221666949) (lf 139648446742556) (lf 13221666949) (lf 13221666949)) (lf 1400875) (lf 1925315) (lf 8523817079)) (node (node (lf 12013723795) (lf 116560715481146) (lf 12013723795) (lf 12013723795)) (lf 12282405043) (lf 103367511432038939215151126) (lf 8389533761)) (node (node (lf 10330573015638421438472) (lf 139652339056726) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 9224227824150620029082) (lf 139103322218715) (lf 3522871)) (node (lf 35736342732825) (lf 140200686117047) (lf 15906726059) (lf 10470088732))) (node (node (node (lf 40134925950981) (lf 100067101294636) (lf 40134925950981) (lf 40134925950981)) (lf 59926403964965) (lf 663631) (lf 8389615675)) (node (node (lf 46732801187861) (lf 138551351017536) (lf 46732801187861) (lf 46732801187861)) (lf 11363716799950764670996) (lf 66526426882133) (lf 3449251)) (node (lf 102815008792731) (lf 68723839311925) (lf 9298167940976811344028) (lf 3195211)) (node (lf 123705863905425) (lf 11806208975238779502624) (lf 15906480301) (lf 1695879))) (node (node (node (lf 95118293049477) (lf 105565196386356) (lf 95118293049477) (lf 95118293049477)) (lf 11879702699) (lf 5839167571) (lf 139104664527069)) (node (node (lf 117110136283269) (lf 16913031292) (lf 117110136283269) (lf 117110136283269)) (lf 65424633159703) (lf 123709622509781) (lf 3326231)) (node (lf 121506572181645) (lf 139100906021037) (lf 53332690051105) (lf 3318163)) (node (lf 29139809902627) (lf 680003) (lf 974931) (lf 98966247473176)))) (node (node (node (node (lf 1597587) (lf 102265050841116) (lf 1597587) (lf 1597587)) (lf 12282290339) (lf 12101460473106039095364) (lf 8121131093)) (node (node (lf 14026940553) (lf 116560447045686) (lf 14026940553) (lf 14026940553)) (lf 106114751766673) (lf 117112149942421) (lf 8523849841)) (node (node (lf 118208171548823) (lf 17046683727) (lf 118208171548823) (lf 118208171548823)) (lf 105565532897432) (lf 16846119067) (lf 3440941)) (node (lf 10671579287) (lf 69823216705591) (lf 134156257886372) (lf 3187075))) (node (node (node (lf 73735) (lf 12885426216) (lf 73735) (lf 73735)) (lf 58827831894059) (lf 6241755205) (lf 8523800631)) (node (node (lf 1220629) (lf 138550948364346) (lf 1220629) (lf 1220629)) (lf 12550856883) (lf 122609976631495) (lf 8120967233)) (node (node (lf 119307817394327) (lf 139653010145376) (lf 119307817394327) (lf 119307817394327)) (lf 1548349) (lf 139103053766813) (lf 3350935)) (node (lf 87046201075363972919820304) (lf 105015911309471) (lf 68727060930667) (lf 12080021511))) (node (node (node (lf 40134926082057) (lf 13087637548) (lf 40134926082057) (lf 40134926082057)) (lf 90673421238059478307602444) (lf 1712335) (lf 17114833147)) (node (node (lf 99516339626131) (lf 647235) (lf 99516339626131) (lf 99516339626131)) (lf 103915996995733) (lf 48934106505241) (lf 3547567)) (node (lf 837756402579759250) (lf 33538661785629) (lf 105785658228184424664121374) (lf 3342667)) (node (lf 2617548835) (lf 106115557171377) (lf 69826572574827) (lf 15033171975))) (node (node (node (lf 1187975) (lf 12080242740) (lf 1187975) (lf 1187975)) (lf 11745452199) (lf 14430150867) (lf 1139548161054572732)) (node (node (lf 7822230220957683957892) (lf 14362001480) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11437512780695877238806) (lf 123159866687700) (lf 3473689)) (node (lf 8117414157133615939732) (lf 139101174472885) (lf 123710025212065) (lf 3359083)) (node (lf 29139809902597) (lf 1728707) (lf 811091) (lf 10201096216)))) (node (node (node (node (lf 872488965) (lf 10469572636) (lf 872488965) (lf 872488965)) (lf 26940786663433) (lf 647245) (lf 7852433461)) (node (node (lf 7674638256168252833928) (lf 12214796342) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691421747) (lf 8117540287063797563540) (lf 8523817025)) (node (node (lf 6715326495144419672198) (lf 14227996756) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 94905178124558541550665754) (lf 51133398294557) (lf 3391797)) (node (lf 14966579351) (lf 69823216672799) (lf 16040648871) (lf 3416479))) (node (node (node (lf 1122439) (lf 14227767336) (lf 1122439) (lf 1122439)) (lf 129204227498147) (lf 15906513101) (lf 17114783927)) (node (node (lf 46731190509587) (lf 12885491776) (lf 46731190509587) (lf 46731190509587)) (lf 12550824083) (lf 8191327264458147414166) (lf 3195139)) (node (node (lf 7969822190145161576596) (lf 16912449656) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33539064504365) (lf 139103322218701) (lf 3547567)) (node (lf 123705863954585) (lf 140200551833775) (lf 68727060930605) (lf 12885426183))) (node (node (node (lf 83572548509830) (lf 117659287601196) (lf 83572548509830) (lf 83572548509830)) (lf 6936768500368374268044) (lf 1712209) (lf 17114816747)) (node (node (lf 99516339658901) (lf 14362894422) (lf 99516339658901) (lf 99516339658901)) (lf 9002857885867424759972) (lf 53332287332377) (lf 3211535)) (node (lf 1286173) (lf 106115557187765) (lf 140202833862815) (lf 3490133)) (node (lf 11476967587) (lf 869299194305118384) (lf 7584210993) (lf 983047))) (node (node (node (lf 1433735) (lf 123157382692916) (lf 1433735) (lf 1433735)) (lf 16040452263) (lf 14430134419) (lf 2089087)) (node (node (lf 47830433718291) (lf 16912449608) (lf 47830433718291) (lf 47830433718291)) (lf 7010591510958326464662) (lf 6376104027) (lf 3178785)) (node (lf 2214846487) (lf 139100905971885) (lf 8302034753247350751392) (lf 3482023)) (node (lf 11611185315) (lf 11953832472922519257092) (lf 2056437) (lf 13892780056))))) (node (node (node (node (node (lf 1106053) (lf 10201530392) (lf 1106053) (lf 1106053)) (lf 12148056197) (lf 14295801989) (lf 2023603)) (node (node (lf 2214731785) (lf 102266795671606) (lf 2214731785) (lf 2214731785)) (lf 35737416605737) (lf 102762089264516544363790356) (lf 1148555360443678942)) (node (node (lf 47832446984211) (lf 15033172047) (lf 47832446984211) (lf 47832446984211)) (lf 9076653868811560468630) (lf 14832853203) (lf 3375401)) (node (lf 4228112407) (lf 9298010295745849426076) (lf 1594332548849745954) (lf 3375481))) (node (node (node (lf 13221568645) (lf 10469900316) (lf 13221568645) (lf 13221568645)) (lf 1333088032240467976) (lf 1925325) (lf 2007221)) (node (node (lf 12013707411) (lf 12482838586) (lf 12013707411) (lf 12013707411)) (lf 3691405347) (lf 1761367) (lf 8389599329)) (node (node (lf 10330573015638421454868) (lf 14362214486) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 102816351084699) (lf 68725718556701) (lf 3359031)) (node (lf 53328528793629) (lf 140200686117051) (lf 7181459499) (lf 3383707))) (node (node (node (lf 40133315338245) (lf 16912449576) (lf 40133315338245) (lf 40133315338245)) (lf 1053944579064422562) (lf 15906611405) (lf 1693419988264583256)) (node (node (lf 46730922074117) (lf 123158187999296) (lf 46730922074117) (lf 46730922074117)) (lf 11363716799950764785684) (lf 1777753) (lf 3350935)) (node (lf 32437673631771) (lf 68723570860061) (lf 139103053717661) (lf 3457353)) (node (lf 123705863938193) (lf 1581121) (lf 139104127639725) (lf 1105992))) (node (node (node (lf 86321394720901) (lf 139649520484396) (lf 86321394720901) (lf 86321394720901)) (lf 1433647) (lf 123709085556881) (lf 2072701)) (node (node (lf 99516339626117) (lf 983107) (lf 99516339626117) (lf 99516339626117)) (lf 1499191) (lf 53332287234073) (lf 3490067)) (node (lf 103914654638235) (lf 103916399665309) (lf 9371954918371161129118) (lf 3359067)) (node (lf 801734203301724323) (lf 1597507) (lf 958547) (lf 85772107743256)))) (node (node (node (node (lf 1204359) (lf 94568469331996) (lf 1204359) (lf 1204359)) (lf 30239321546787) (lf 963883583311200390) (lf 1126035163149123762)) (node (node (lf 14026940557) (lf 12214403126) (lf 14026940557) (lf 14026940557)) (lf 62126769446953) (lf 102762974726248130400518164) (lf 1148553160883421374)) (node (node (lf 100615582834835) (lf 1695864) (lf 100615582834835) (lf 100615582834835)) (lf 106115288703129) (lf 16846151899) (lf 3522857)) (node (lf 10805829783) (lf 35738356244527) (lf 2007205) (lf 3473785))) (node (node (node (lf 13221798021) (lf 12080021544) (lf 13221798021) (lf 13221798021)) (lf 32438747504683) (lf 1925339) (lf 8121147479)) (node (node (lf 12013756563) (lf 123157785346106) (lf 12013756563) (lf 12013756563)) (lf 12550840499) (lf 103367511405016791359471638) (lf 8389402689)) (node (node (lf 88520954929301) (lf 15033303136) (lf 88520954929301) (lf 88520954929301)) (lf 9224227824150619963546) (lf 123709890977949) (lf 3359035)) (node (lf 53328528777241) (lf 140200686117039) (lf 16040943787) (lf 1105960))) (node (node (node (lf 22541666230281) (lf 102266124582956) (lf 22541666230281) (lf 22541666230281)) (lf 90671650296583557193433100) (lf 647239) (lf 8523833403)) (node (node (lf 86321931657363) (lf 139650862661696) (lf 86321931657363) (lf 86321931657363)) (lf 103916265447603) (lf 48934106603545) (lf 3457285)) (node (lf 120407194837147) (lf 35738221912093) (lf 9298154428528259072156) (lf 3244363)) (node (lf 123708011454617) (lf 106115691421881) (lf 139104127393965) (lf 14228185172))) (node (node (node (lf 112710479093893) (lf 12080144436) (lf 112710479093893) (lf 112710479093893)) (lf 11879702695) (lf 6107603027) (lf 139104127525053)) (node (node (lf 6641530511650192507012) (lf 17047249022) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11437260579116744491030) (lf 119311441764505) (lf 3375385)) (node (lf 121508719730837) (lf 139100906021021) (lf 106389051217826615441096736) (lf 3408225)) (node (lf 29140078338083) (lf 811075) (lf 974899) (lf 100065759117336)))) (node (node (node (node (lf 1597603) (lf 105563585773596) (lf 1597603) (lf 1597603)) (lf 12282355879) (lf 12101460469257547055112) (lf 8121131061)) (node (node (lf 11879587985) (lf 117659958689846) (lf 11879587985) (lf 11879587985)) (lf 97318457409680) (lf 119311307415701) (lf 8523849825)) (node (node (lf 118209782161559) (lf 17047347326) (lf 118209782161559) (lf 118209782161559)) (lf 105565532881048) (lf 9224371956933029675162) (lf 3457325)) (node (lf 12819095707) (lf 69823216705583) (lf 1958087) (lf 3219847))) (node (node (node (lf 188423) (lf 1597480) (lf 188423) (lf 188423)) (lf 10994736874783114616866) (lf 100344827939109294114897932) (lf 7986667575)) (node (node (lf 15944596496403) (lf 139650460008506) (lf 15944596496403) (lf 15944596496403)) (lf 12282388643) (lf 122609976631447) (lf 7584096321)) (node (node (lf 119309428007061) (lf 983152) (lf 119309428007061) (lf 119309428007061)) (lf 35738222026805) (lf 123709890928845) (lf 3375425)) (node (lf 106113677910173) (lf 140200551866551) (lf 62129722712109) (lf 12080701492))) (node (node (node (lf 84122371432581) (lf 11543314476) (lf 84122371432581) (lf 84122371432581)) (lf 130304007577771) (lf 1695943) (lf 16980599019)) (node (node (lf 117108525670547) (lf 1597519) (lf 117108525670547) (lf 117108525670547)) (lf 103916265447573) (lf 66526426882073) (lf 3178765)) (node (lf 981871590655615122) (lf 68723570810925) (lf 123710025195735) (lf 3440973)) (node (lf 6644129827) (lf 106115557171361) (lf 62129856929839) (lf 15033491552))) (node (node (node (lf 1302673) (lf 13893009460) (lf 1302673) (lf 1302673)) (lf 12819226795) (lf 14698586323) (lf 1139548160517701820)) (node (node (lf 1237015) (lf 15033172040) (lf 1237015) (lf 1237015)) (lf 11437512784544503480342) (lf 119311374647448) (lf 3490073)) (node (lf 8117414157133615939724) (lf 106115557073053) (lf 123710025179345) (lf 3539307)) (node (lf 29140078338053) (lf 1613893) (lf 811059) (lf 13087473688)))) (node (node (node (node (lf 4630618117) (lf 13892812828) (lf 4630618117) (lf 4630618117)) (lf 26940786647049) (lf 12175328519692063703106) (lf 2072821)) (node (node (lf 1204243) (lf 138550679928886) (lf 1204243) (lf 1204243)) (lf 3959857203) (lf 9003002018649834406036) (lf 8523751521)) (node (node (lf 7895918115861830975622) (lf 14228062292) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 94905178115550791936065562) (lf 68725987057749) (lf 3424565)) (node (lf 14966841503) (lf 96114251527134608856825886) (lf 135255903748262) (lf 3441021))) (node (node (node (lf 1237127) (lf 14362001448) (lf 1237127) (lf 1237127)) (lf 129205167038635) (lf 14027432077) (lf 2023639)) (node (node (lf 46732801122323) (lf 12885549120) (lf 46732801122323) (lf 46732801122323)) (lf 6863008549520194945170) (lf 9076798002144061571222) (lf 3227907)) (node (node (lf 7969822186296669536392) (lf 17046683768) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33539064504349) (lf 123709890863261) (lf 3178821)) (node (lf 123708011454623) (lf 140200551833759) (lf 62129722466349) (lf 12886007872))) (node (node (node (lf 24740957921293) (lf 123156845821996) (lf 24740957921293) (lf 24740957921293)) (lf 8707709976289488486564) (lf 62127843418185) (lf 17114816731)) (node (node (lf 117108525703317) (lf 15033172035) (lf 117108525703317) (lf 117108525703317)) (lf 9002857885867424759956) (lf 66526426865737) (lf 3244303)) (node (lf 51129505521677) (lf 106115557187757) (lf 140202699612375) (lf 3359063)) (node (lf 12013838499) (lf 869299194305118368) (lf 7584194609) (lf 1106040))) (node (node (node (lf 1433759) (lf 12080513076) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 14698569875) (lf 115457101795695841518534718)) (node (node (lf 30238650343447) (lf 17046683720) (lf 30238650343447) (lf 30238650343447)) (lf 9076653869361651925158) (lf 6241869851) (lf 3244321)) (node (lf 4228128799) (lf 139100905971869) (lf 1013431976714764448) (lf 3539313)) (node (lf 12148056227) (lf 11953868503918561476612) (lf 2007251) (lf 116558433779736))))) (node (node (node (node (node (lf 1204357) (lf 138548666662936) (lf 1204357) (lf 1204357)) (lf 810742502000967812) (lf 954875284410613892) (lf 2056403)) (node (node (lf 3288604689) (lf 105565330604086) (lf 3288604689) (lf 3288604689)) (lf 26941055115281) (lf 102762974726248130400632852) (lf 1148555360443678910)) (node (node (lf 47832447049751) (lf 917583) (lf 47832447049751) (lf 47832447049751)) (lf 106115288719541) (lf 16846135515) (lf 3408169)) (node (lf 6375596055) (lf 9298023808193998979228) (lf 2007277) (lf 3408249))) (node (node (node (lf 10000375941) (lf 10469965852) (lf 10000375941) (lf 10000375941)) (lf 1333091880732508168) (lf 1794255) (lf 16443416757)) (node (node (lf 14161191059) (lf 12482895930) (lf 14161191059) (lf 14161191059)) (lf 3691405331) (lf 65426780905495) (lf 8389599297)) (node (node (lf 10330573011789929414664) (lf 14362280022) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 7010609527555859234970) (lf 105181121531399715726917660) (lf 3408183)) (node (lf 35736342749209) (lf 106115691372719) (lf 109412288176133265261609002) (lf 10201653272))) (node (node (node (lf 22541666164741) (lf 17046683688) (lf 22541666164741) (lf 22541666164741)) (lf 1417261) (lf 14832738445) (lf 2056315)) (node (node (lf 46732801155093) (lf 12885819456) (lf 46732801155093) (lf 46732801155093)) (lf 11363716796102272647188) (lf 53332287348821) (lf 3391749)) (node (lf 32437539397651) (lf 35738221977645) (lf 139103053652125) (lf 3490121)) (node (lf 123708011454621) (lf 4362592317) (lf 16980484301) (lf 647175))) (node (node (node (lf 95118293082253) (lf 100067638165556) (lf 95118293082253) (lf 95118293082253)) (lf 4228259887) (lf 114912791199888) (lf 114852565098911132447113276)) (node (node (lf 117108525670533) (lf 1597560) (lf 117108525670533) (lf 117108525670533)) (lf 34638307581975) (lf 66526963769369) (lf 3211543)) (node (lf 103914386186389) (lf 139100906021045) (lf 9371950412022486253726) (lf 3277149)) (node (lf 1351717) (lf 565315) (lf 958515) (lf 10200875032)))) (node (node (node (node (lf 1335431) (lf 98966515908636) (lf 1335431) (lf 1335431)) (lf 30239724216359) (lf 44535120453701) (lf 2007157)) (node (node (lf 10805715081) (lf 12214460470) (lf 10805715081) (lf 10805715081)) (lf 62125695639569) (lf 119311307530389) (lf 9408965512754617893054)) (node (node (lf 118207768879251) (lf 16912449615) (lf 118207768879251) (lf 118207768879251)) (lf 105565532897460) (lf 14967070875) (lf 3309867)) (node (lf 12819112095) (lf 34638576148527) (lf 1613989) (lf 3506553))) (node (node (node (lf 7231862348606289805445) (lf 12214255656) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 32438613270563) (lf 1053962173398220994) (lf 8121147447)) (node (node (lf 14161240211) (lf 12483166266) (lf 14161240211) (lf 14161240211)) (lf 12148170915) (lf 103367511432038939215052822) (lf 8121098337)) (node (node (lf 101715094462613) (lf 15033368672) (lf 101715094462613) (lf 101715094462613)) (lf 9224218816401005428890) (lf 139103053766869) (lf 3391803)) (node (lf 35736342700049) (lf 140200686117023) (lf 1126030764565946538) (lf 11543085063))) (node (node (node (lf 40133852274697) (lf 105564659515436) (lf 40133852274697) (lf 40133852274697)) (lf 90673421238059478307651620) (lf 778319) (lf 8255266875)) (node (node (lf 99516071190675) (lf 589891) (lf 99516071190675) (lf 99516071190675)) (lf 101716973740181) (lf 66526963769431) (lf 3482023)) (node (lf 102814874558611) (lf 68723839311917) (lf 9298167940976408625308) (lf 3260747)) (node (lf 123708011454609) (lf 106115691421857) (lf 1135037413930401964) (lf 14362001415))) (node (node (node (lf 112711552966797) (lf 13087703092) (lf 112711552966797) (lf 112711552966797)) (lf 12819243183) (lf 5704933395) (lf 1139548161054703836)) (node (node (lf 7822122132367603810436) (lf 647240) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11437512784544503578662) (lf 123709622509721) (lf 3408153)) (node (lf 6936696433977169445004) (lf 106115557138605) (lf 123710025212121) (lf 3514795)) (node (lf 29140078370853) (lf 1614019) (lf 1007699) (lf 102264782405656)))) (node (node (node (node (lf 873787397950718084) (lf 10469531676) (lf 873787397950718084) (lf 873787397950718084)) (lf 819750800901554310) (lf 12101460473106039095304) (lf 8389566549)) (node (node (lf 14027071633) (lf 123157516910646) (lf 14027071633) (lf 14027071633)) (lf 105564995960976) (lf 121510330671253) (lf 8523817073)) (node (node (lf 118209782145171) (lf 117661971955796) (lf 118209782145171) (lf 118209782145171)) (lf 1531963) (lf 1810525) (lf 3522861)) (node (lf 14966579355) (lf 69823216705567) (lf 1958055) (lf 3375485))) (node (node (node (lf 319495) (lf 647208) (lf 319495) (lf 319495)) (lf 102816082665643) (lf 14027432133) (lf 2089207)) (node (node (lf 29138736029715) (lf 12885450816) (lf 29138736029715) (lf 29138736029715)) (lf 12282388627) (lf 122609976533143) (lf 3162371)) (node (node (lf 6789122479188201341064) (lf 16912449648) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35738222026781) (lf 139103322218709) (lf 3408193)) (node (lf 123705863954589) (lf 140200551866543) (lf 68726792478765) (lf 12214919222))) (node (node (node (lf 79174032212100) (lf 13892943916) (lf 79174032212100) (lf 79174032212100)) (lf 130304812884133) (lf 1827023) (lf 16980599003)) (node (node (lf 117110136283283) (lf 14228676692) (lf 117110136283283) (lf 117110136283283)) (lf 103915996881045) (lf 53332287332425) (lf 3244301)) (node (lf 981886983818403986) (lf 68723570810909) (lf 140202833862875) (lf 3391829)) (node (lf 87650737709102135901454371) (lf 106115288670369) (lf 17114718443) (lf 917511))) (node (node (node (lf 1433745) (lf 116560312827956) (lf 1433745) (lf 1433745)) (lf 16040452267) (lf 14295916691) (lf 9335178535360133824700)) (node (node (lf 17044108140563) (lf 917576) (lf 17044108140563) (lf 17044108140563)) (lf 105015777091751) (lf 123159866687640) (lf 3522841)) (node (lf 8117414155484147122316) (lf 139101174472877) (lf 123710025179297) (lf 3285391)) (node (lf 10773132750418740527108) (lf 46734412161093) (lf 679987) (lf 10201137176)))) (node (node (node (node (lf 78582687194285503361908741) (lf 116558702215196) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10920688686960707141640) (lf 1695949) (lf 16980549845)) (node (node (lf 82814444134824463330082835) (lf 139650191573046) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3557187619) (lf 9002984002601856041108) (lf 8523751489)) (node (node (lf 7896026205551489900678) (lf 138552693194836) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 105016045559987) (lf 53332555767837) (lf 3473717)) (node (lf 8191210140627843104918) (lf 106115691405495) (lf 1925227) (lf 3473789))) (node (node (node (lf 1368199) (lf 15033172008) (lf 1368199) (lf 1368199)) (lf 837765199746654370) (lf 14832738501) (lf 2023607)) (node (node (lf 15944596496389) (lf 13893107776) (lf 15944596496389) (lf 15944596496389)) (lf 1482805) (lf 9076770979996205891734) (lf 3252619)) (node (node (lf 7969822190145161576584) (lf 139654889193596) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 68723570860085) (lf 139103322218653) (lf 3342661)) (node (lf 106113677893785) (lf 7084410014100092207262) (lf 68726792233005) (lf 1597447))) (node (node (node (lf 24740957888517) (lf 11543642156) (lf 24740957888517) (lf 24740957888517)) (lf 8707709976289488486540) (lf 62128917192777) (lf 17114816699)) (node (node (lf 99516071190661) (lf 15033983072) (lf 99516071190661) (lf 99516071190661)) (lf 9002839869819446395028) (lf 48933972287513) (lf 3260687)) (node (lf 85837127663781805736280084) (lf 106115557187741) (lf 140202699612319) (lf 3408215)) (node (lf 11476983971) (lf 869299194305052832) (lf 13577312605488510795824) (lf 16912449543))) (node (node (node (lf 927837191354318982) (lf 12080578612) (lf 927837191354318982) (lf 927837191354318982)) (lf 1450033) (lf 8043744303020015894674) (lf 140204578824415)) (node (node (lf 47830836387863) (lf 14227767375) (lf 47830836387863) (lf 47830836387863)) (lf 9076653869361651925142) (lf 6376087579) (lf 3457315)) (node (lf 6375612447) (lf 139100905906333) (lf 1013431976714698912) (lf 3359091)) (node (lf 99517413499013) (lf 14295867589) (lf 2007219) (lf 117657945423896))))) (node (node (node (node (node (lf 1335429) (lf 139648178307096) (lf 1335429) (lf 1335429)) (lf 1368103) (lf 1630279) (lf 2056371)) (node (node (lf 5436088337) (lf 12214362166) (lf 5436088337) (lf 5436088337)) (lf 62125695672361) (lf 102762974708232082422267924) (lf 1148555360443547838)) (node (node (lf 84023517438318590189256710) (lf 1695856) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 101717107974297) (lf 14832853147) (lf 3457321)) (node (lf 6375858207) (lf 1564735) (lf 1941701) (lf 3424633))) (node (node (node (lf 11074183301) (lf 138548935098396) (lf 11074183301) (lf 11074183301)) (lf 1333091880732491784) (lf 1794243) (lf 2023543)) (node (node (lf 10403111059) (lf 13893058618) (lf 10403111059) (lf 10403111059)) (lf 3959840803) (lf 103367511432038939215151174) (lf 8389533793)) (node (node (lf 10330573015638421454856) (lf 138552827412566) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 9224227824150620029098) (lf 123709890978005) (lf 3506487)) (node (lf 18143888220177) (lf 106115691372703) (lf 16040960235) (lf 10469212167))) (node (node (node (lf 40133852209157) (lf 98967589650476) (lf 40133852209157) (lf 40133852209157)) (lf 59926672416811) (lf 15906480269) (lf 8523849851)) (node (node (lf 46731190509573) (lf 12885884992) (lf 46731190509573) (lf 46731190509573)) (lf 93091568025196665124454420) (lf 48934106603593) (lf 3416479)) (node (lf 50031738724379) (lf 35738221977629) (lf 8265136760400524181660) (lf 3162443)) (node (lf 106113677861009) (lf 4362592289) (lf 16980484269) (lf 1105999))) (node (node (node (lf 112710479126669) (lf 102266661453876) (lf 112710479126669) (lf 112710479126669)) (lf 4228243495) (lf 1728595) (lf 139105067049149)) (node (node (lf 117110136348821) (lf 16912449603) (lf 117110136348821) (lf 117110136348821)) (lf 65425170161703) (lf 66526426767385) (lf 3277079)) (node (lf 103914654638229) (lf 103916399599773) (lf 1843297) (lf 3211615)) (node (lf 24741763391523) (lf 581699) (lf 1007735) (lf 94568200896536)))) (node (node (node (node (lf 1335443) (lf 100066027552796) (lf 1335443) (lf 1335443)) (lf 10846892702916925472774) (lf 40136939708425) (lf 8389599349)) (node (node (lf 11879456905) (lf 13893025846) (lf 11879456905) (lf 11879456905)) (lf 106114751783085) (lf 121510330785989) (lf 8523849849)) (node (node (lf 100615985504407) (lf 16913129596) (lf 100615985504407) (lf 100615985504407)) (lf 101717040857240) (lf 14698569883) (lf 3391789)) (node (lf 14966595743) (lf 34638576148511) (lf 15906414757) (lf 3539321))) (node (node (node (lf 1105927) (lf 12482723880) (lf 1105927) (lf 1105927)) (lf 58827831877675) (lf 1679437) (lf 8523800663)) (node (node (lf 7748434236364146507923) (lf 12483231802) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170899) (lf 122610110881943) (lf 8121098305)) (node (node (lf 119307280507029) (lf 138553498501216) (lf 119307280507029) (lf 119307280507029)) (lf 9224227823600260169882) (lf 121510733455517) (lf 3277119)) (node (lf 53328528744465) (lf 105015911309487) (lf 1941613) (lf 11543830572))) (node (node (node (lf 40134926016521) (lf 11543273516) (lf 40134926016521) (lf 40134926016521)) (lf 90673421238059478307651596) (lf 909391) (lf 8255135803)) (node (node (lf 117108257235091) (lf 1597512) (lf 117108257235091) (lf 117108257235091)) (lf 103915996995749) (lf 66526426882121) (lf 3514795)) (node (lf 120409073885339) (lf 68723839311901) (lf 1826911) (lf 3293515)) (node (lf 1335331) (lf 106115691389105) (lf 1957999) (lf 14362402902))) (node (node (node (lf 9961593105864873607174) (lf 12080185396) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040468655) (lf 5839151123) (lf 1139548161054703804)) (node (node (lf 7822230218758660702340) (lf 14227767368) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11437512784544503578646) (lf 123709622493337) (lf 3424537)) (node (lf 8117288054694580748428) (lf 106115557138589) (lf 123710025212113) (lf 3342691)) (node (lf 24741763391493) (lf 1630403) (lf 1007667) (lf 105563317338136)))) (node (node (node (node (lf 1089541) (lf 13087506460) (lf 1089541) (lf 1089541)) (lf 22542605918217) (lf 12101460473106039078920) (lf 8389566517)) (node (node (lf 14027202705) (lf 12214730806) (lf 14027202705) (lf 14027202705)) (lf 1466419) (lf 9003002018649834406084) (lf 8523817057)) (node (node (lf 118209782210711) (lf 123159530176596) (lf 118209782210711) (lf 118209782210711)) (lf 94905178124558541550665770) (lf 53332555817045) (lf 3375413)) (node (lf 12819095703) (lf 69823216672815) (lf 1630375) (lf 3391869))) (node (node (node (lf 581639) (lf 1695784) (lf 581639) (lf 581639)) (lf 102815948431523) (lf 14832771277) (lf 17114783959)) (node (node (lf 46730922074131) (lf 13087801408) (lf 46730922074131) (lf 46730922074131)) (lf 12550824099) (lf 9076798002144061571270) (lf 3187075)) (node (node (lf 7969714099905612644488) (lf 17046683760) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723839311931) (lf 123709890928797) (lf 3440961)) (node (lf 106113677910169) (lf 140200551866527) (lf 68727060930637) (lf 12483354682))) (node (node (node (lf 83572078723204) (lf 116559775957036) (lf 83572078723204) (lf 83572078723204)) (lf 130303739076749) (lf 1958095) (lf 16980598971)) (node (node (lf 86321931657349) (lf 14362001475) (lf 86321931657349) (lf 86321931657349)) (lf 6936804533563976614036) (lf 66526963769429) (lf 3162383)) (node (lf 981886983952621714) (lf 68723570745373) (lf 140202833862871) (lf 3424597)) (node (lf 11208532131) (lf 7121298999747529801888) (lf 17114718383) (lf 1106032))) (node (node (node (lf 1302663) (lf 117659824472116) (lf 1302663) (lf 1302663)) (lf 12819226791) (lf 14698602707) (lf 1139544861982818492)) (node (node (lf 30238247673875) (lf 983112) (lf 30238247673875) (lf 30238247673875)) (lf 100617327796375) (lf 1794139) (lf 3522845)) (node (lf 8117414157133615890572) (lf 139101174472861) (lf 1013431976714764496) (lf 3457393)) (node (lf 99517413499043) (lf 46734143692805) (lf 111830139851395718072385586) (lf 10201194520)))) (node (node (node (node (lf 10000343173) (lf 117658213859356) (lf 10000343173) (lf 10000343173)) (lf 1333091880732508196) (lf 1679555) (lf 16980549813)) (node (node (lf 10134659219) (lf 105565599039546) (lf 10134659219) (lf 10134659219)) (lf 3557187603) (lf 9003002017000365523092) (lf 8523620417)) (node (node (lf 7896026205551422750854) (lf 139652204838996) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105016045559979) (lf 68725987057693) (lf 3506485)) (node (lf 1318945) (lf 106115691405487) (lf 7449960547) (lf 3539325))) (node (node (node (lf 1630343) (lf 917544) (lf 1630343) (lf 1630343)) (lf 1053937981860438178) (lf 15906480325) (lf 16577650871)) (node (node (lf 29139004497941) (lf 116561118134336) (lf 29139004497941) (lf 29139004497941)) (lf 11363464594523139899412) (lf 9076798002144061472918) (lf 3285391)) (node (lf 7969822190145161560200) (lf 33539064438813) (lf 139103053717709) (lf 3342663)) (node (lf 123705863938201) (lf 9371810785588751483038) (lf 16980484331) (lf 1105987))) (node (node (node (lf 42334217805837) (lf 11543707692) (lf 42334217805837) (lf 42334217805837)) (lf 8707709974640019669132) (lf 53331750363153) (lf 16846250171)) (node (node (lf 117108257235077) (lf 917571) (lf 117108257235077) (lf 117108257235077)) (lf 9002857884217955877012) (lf 66526426865689) (lf 3326223)) (node (lf 85837127663781805736230924) (lf 139101174472891) (lf 140202699579551) (lf 3490135)) (node (lf 12013854883) (lf 869299194036617376) (lf 974965) (lf 16912539772))) (node (node (node (lf 1187857) (lf 138550545711156) (lf 1187857) (lf 1187857)) (lf 26941189365801) (lf 1744981) (lf 140204578693311)) (node (node (lf 47832447000599) (lf 14228774996) (lf 47832447000599) (lf 47832447000599)) (lf 9076626847213796245654) (lf 104576584825608357357961242) (lf 3178789)) (node (lf 4228112411) (lf 7084401006900703232156) (lf 1013431976446263456) (lf 3539315)) (node (lf 12148121765) (lf 117111747289221) (lf 2056439) (lf 123155503644696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24fe26684e111e1 0x24fc49084cf11e5 0x12a42fa82ee927f 0x14c42a2842c9283) (w 0x120c2f1848a9287 0x10a621480148907 0x25161b981c507b9 0x251e32c865b0859)) (q (w 0x1e144a4c7990e31 0x1b26364871a9297 0x19ba4a6c42b0a95 0x14d4336494f86e2) (w 0x1aec3c0874a92a3 0xef23c0c0010836 0x10b24a9c07300ea 0x1d524aac5290a72))) (q (q (w 0x14fc21649578f32 0xa6416149598a5a 0x257623b84c092b7 0x1aee00086bd0d75) (w 0x1bc35c87930db1 0x5140a186bd8002 0x57e0af815d00ba 0x1ccc4afc7a30e45)) (q (w 0x258623d860a8e67 0x1e5a4b1c95f0f05 0xa6c16147978f32 0x259e367875892cb) (w 0xb0c4b4c6c90f35 0x1e3a4b5c29b0cca 0x25b639086430da2 0x25be0dd81cd00f9)))) (q (q (q (w 0x1b7a4b8c1ed0581 0x1cfc361c06f0d86 0x25ce07382de8dbf 0x1f23bec77d0bed) (w 0x11d424d49758392 0x259c38f4977819e 0x25ee3cc86ec92f3 0x25fe092897d8e32)) (q (w 0x1c824c0c471096d 0x261616189838da2 0x10b24c3c4d311e1 0x19d24c4c53b0a56) (w 0x80c00a498b8a86 0x29c08c498d83f6 0xab400a498f8322 0x18ec3054991855e))) (q (q (w 0x1e1e3c487869327 0xc623d0c7a30f41 0x1b4439449958282 0xabc06a82da8e53) (w 0x266623884bc932f 0x19ba4cdc5350935 0x150c338499d8ca2 0xbfc0cb811a933f)) (q (w 0x1e4c3a449a185f6 0x268e037841b0db2 0x1c8e39187a30dd5 0x6540a949a58246) (w 0x26a64af8702934f 0x228645087b70029 0x19d246ac8d50029 0x255c3c249ab8c0e))))) (q (q (q (q (w 0x1cd24d7c487135b 0x171c33747359292 0x1e1432149b18c36 0x26d64d686429367) (w 0xb6a388c7890e21 0x26e615789b7819a 0x1c3a388c7110e35 0x135c245470f8f32)) (q (w 0x18dc25d448b8a3a 0xb6c066898c8e37 0x11a424349bb85b2 0x4da4dfc4c9137b) (w 0x194c4ac49c18396 0x126a4e1c66f0cee 0xe8c34349c588e6 0x272615682d8938f))) (q (q (w 0x272e1ab833f1161 0x122a4e6c3a30651 0x1c4a245c4d7136a 0x1b4437b47138ef2) (w 0x26d6366871c8def 0x1f24e7c3a505f1 0x180c18049d1831a 0x273e4e783a50603)) (q (w 0x1a121d0c3a100f9 0xb124e9c3a90c72 0x275e30989d58532 0xcba4ecc5ff0651) (w 0x1b343c549db8cba 0x171c30d866c93bb 0x277e49a89370ca2 0xb624f0c6510cd9)))) (q (q (q (w 0x279630f89e386f2 0x279e31c83bb05f9 0x278e30f81f713c5 0xde44f4c1f705bd) (w 0x27b6139807c93d7 0x27be43e86191235 0x27c61a2834910c1 0x27ce30c86171239)) (q (w 0x1f24fac39d05f9 0x24aa4fbc3ab075a 0x19c24fcc6b10d5e 0x27f62a189fb86ee) (w 0x195421649ff8c3a 0xecc17e4a018ca6 0x28161b586709407 0x27b2503c61f1271))) (q (q (w 0x27b6194832d031a 0x126a1d0c39f0741 0x36c2a1861d08e2 0x282e11b832c9413) (w 0x28362ab86370d0d 0x283e1da83b700f9 0xbf2508c6510d0d 0x15643434a138c72)) (q (w 0x285e1d78326942b 0x285a3a4c7490835 0xec41944a17846a 0xec650b807d0292) (w 0x19ce33985f90ced 0x2866318839105dd 0x1e6c3abc7890ead 0x6f40df88c29437)))))) (q (q (q (q (q (w 0x287e3258316943b 0x542510c4690951 0x1e4c35c4a238326 0x1adc3a3841a944b) (w 0x24c137807c8d6f 0x207426d88188e8f 0x28461d48a10944f 0x1abc3508813104e)) (q (w 0x18b440f880f0aae 0x1a5441486270c56 0x15ec29a8a269453 0x9ec1d6807d039a) (w 0x209c32886830d0e 0x208c35786a11026 0x130c40d87a90aae 0x1ab44114a278c6e))) (q (q (w 0x289e5138a2b9042 0x289c40f84cf1031 0x1a5441148198c86 0x208a40cc8191052) (w 0x206651588191452 0x125a513c0df0939 0x43c03e4a2988e6 0x154c23b84b69457)) (q (w 0x19541fe842c945b 0x19c2517c4970ca6 0x19544098a3186e2 0x208c21689590d5e) (w 0x205c2c885bf0b8a 0x184c406860d1036 0x184440e860f104e 0x28d61b8899c9467)))) (q (q (q (w 0x1abc34a88131052 0x203430685871046 0x28cc30788270c26 0x1a5c4144a339032) (w 0x2084329860b0c6a 0x163424f853512b2 0x28cc4c6847501aa 0x206c40b87a91322)) (q (w 0x209c309880d0c1a 0x2064308881d0c1e 0x2646239849e931b 0x16fc2e2842d12b2) (w 0x100c10180e90b22 0x183440d8817131a 0x183c4138613101a 0x183640c8611103a))) (q (q (w 0x28ba40cc3fd092d 0x24c03e498d8c0a 0x1b743ba872e945f 0xd6415582d88e5f) (w 0x28de311830b1467 0x28e6050850702a5 0x28ee30b83530581 0x28f6158839d0651)) (q (w 0xb223adc7a30eb5 0x264251fc619018a 0x252c16049918a5a 0xb5c2fe82e09483) (w 0x18b4270864285af 0x19bc329895485c3 0x1ab449b49558cee 0x2554522c9311487))))) (q (q (q (q (w 0x171430d891311d6 0x292608982fe948f 0x25c24bac1b912e9 0x293619c8a4b8536) (w 0x55a527c76d0de5 0xe341764a518322 0x1b41304a53841a 0x106c35f874c94ab)) (q (w 0x1d360f782268d7f 0x19da52bc3fd0b21 0x20a443189430b96 0x23ac198833b0672) (w 0x25b41614a599226 0x1324315861914b7 0x244c5008a590536 0x194c32b88b311d6))) (q (q (w 0x5da52cc5f90ca2 0x6f43398a5d888e 0x1abc49b4a5f86ee 0x232a531c65114c3) (w 0x250c52f8a6594c2 0x3240628829100e 0x28043298a590162 0x296632888eb1226)) (q (w 0x23ea220c4410b21 0xc2417f4a6789b6 0x81c02888070226 0x218c143821f044e) (w 0x211435788cb06ea 0x291c2c881e5126e 0x121c44e83f30b8a 0x136c32185e90c5a)))) (q (q (q (w 0x1c143c2875911f6 0x1c6438f86c70d9e 0x20a419d80c90586 0x280430385ff0bf2) (w 0x22cc14d88eb1226 0x296449486190cae 0x121a523c6511102 0xddc3394a59818a)) (q (w 0x194c4a18a631196 0x194452388eb1226 0x23ac4898a010b8a 0x1440944a478ca2) (w 0x298a534c4dd14c7 0x44c17e4a6b8356 0x29460538a5094db 0x12f22b4c5690245))) (q (q (w 0x291c49d44bd8226 0x25ec3aa4a478ca2 0x1c1c3bc86f092f7 0x29c635888ca94df) (w 0x255444e8931060a 0x244c47586430c5a 0x1d2e3a5841a94e7 0xbfa53ac62d1139)) (q (w 0x17e44dd4a77822a 0x17a432149bb8c0e 0x1d543c68a79890a 0x1bb437986c70d9e) (w 0x26ec058880714d6 0x23ac30385f905b6 0x1b1e26d86110fc2 0x29c24ddc0c114d5))))))) (q (q (q (q (q (q (w 0x1bcc4dd88070616 0x1b1c539878d0d9e 0x250c4988829108a 0x17e433b89550a2a) (w 0x28042e28a470ca6 0x136c30888eb1226 0x24ea33bc6511276 0xdc446586c794c2)) (q (w 0x19de3288a470cee 0xb6a367c1ff05bd 0x1bce18282ff013e 0x250e32189ad0909) (w 0x23ea4aac62b08d2 0x90233bc6510cee 0x1e0c32149ad84d2 0x1b363668706948f))) (q (q (w 0x97a4eec9dd0e0d 0x6540ab4a7180da 0x160421a849694e7 0x190a53dc6050bf2) (w 0xb6a520c6131482 0x290a53ec37101c2 0x25f40944a438ca2 0x1b6636c806e94ff)) (q (w 0x290e3288a431275 0x1bd2540c4e711f5 0xa6c52046d18da2 0x24ec49488810c56) (w 0x13a40f2833105aa 0x16444e1849f0986 0x24c42e283fd131a 0x22cc30285f91486)))) (q (q (q (w 0x247c4ac8a010cae 0x244c32988eb0cee 0x1e2437746f58ca2 0x1e262718a6a8ddf) (w 0x1f24acc36d05b1 0xbba4c6c291051e 0x8924e1c0ff0c66 0x286c2424a01840e)) (q (w 0x1c1a50dc6150cca 0x17d42424707936a 0x1642521c2c5136b 0x2592535c3f30b5e) (w 0x3dc35e4a83867a 0x17b42424a8581f6 0xf2439989c2950f 0x1282399c3890542))) (q (q (w 0xb5a24cc4990bf6 0x182424e44a186de 0x2a2e31282dd1513 0xb7a546c5c104c1) (w 0x2a3e312849d0c12 0xbfc17e827713a1 0x117e22f841493a3 0xbc2548c52d0a25)) (q (w 0x186452c4a938532 0xa6c19982c294b3 0x4a44be82c2952b 0x2a6611f832e952f) (w 0xb7a54dc2070605 0x106a1b0c2ab06c2 0x2fc54b47518ea2 0xb0c4bc8484953b))))) (q (q (q (q (w 0x2a8631a860a953f 0x492551c0f70249 0x1ad40004aa581fe 0xcf416346b58f22) (w 0x16ac11f4aa78536 0x1e143ac8a789553 0x1c6438f87990eda 0x1d663db807c8e33)) (q (w 0xb0c2f585f51285 0x1c641a985150c2e 0x31426f85150c2e 0x17ac2f48a9e8e33) (w 0x250e350892a8f6f 0x15262a684210a91 0x250a2a6c4690955 0x108c4a64a798d46))) (q (q (w 0x251c29d8382929b 0x17fc3444aab8cba 0xe409e46898d16 0x11542ac807d0076) (w 0xeec03e468b8afe 0x1a844004aad8772 0x8fa38cc719155f 0x3c4158832f000e)) (q (w 0x27c1c1894d1472 0x23c09f813d02d6 0x15b42ac826f0d16 0x18e434386850ade) (w 0xc240e583db07be 0x1a84470426f8752 0x91433182bd1556 0x115c22a86888adf)))) (q (q (q (w 0xea41ed826f0ade 0x198c15e81cb0612 0x2312137c24508fe 0x1c64137856f8d42) (w 0xa644b8426f94f2 0x1c6635088968d17 0x23d44a6c4db1481 0x18b41a981ed0d42)) (q (w 0x1a8441f4a398532 0x9bc38c8a391557 0xe9c1d2807c84df 0x2ac60cb807c9473) (w 0x1a84559c68f126d 0x1522137c26f156b 0x121255bc1bd0396 0x1c1c10f4ab988d2))) (q (q (w 0xa3c1ee4abb858a 0x152a55ec9f700fa 0xe8c1ee4abf82b2 0x18b44494ac186b6) (w 0x141c19448938c56 0x137c3ff4ac38a0a 0x18a453a4ac589ae 0xcac303832494eb)) (q (w 0xcae3ba86dc864b 0xe6e1cd872f00dd 0x107620e84250a95 0x109625c8601097d) (w 0x197425cc6351429 0x1b762ea8684897f 0x1be636b87910df1 0x1cbe26d84d711e5)))))) (q (q (q (q (q (w 0x2af237cc6f900dd 0xe8c1ad84bf897e 0x2b1e31d84ba8eeb 0x24da564c6350d0d) (w 0x24da565c9450746 0x2b2c14887d70eea 0xe8c3444acb838a 0x2b2c22b84551226)) (q (w 0x1940f28a8c9597 0xcf44c489f7129a 0xdcc45688e1126e 0x251414c862d1596) (w 0x196425c494d8fae 0x24dc55e898913ee 0x253414887d711c2 0x225c47a8373038a))) (q (q (w 0x180c19344b9920e 0x25bc3438235129b 0xe8c32e83dd0ae2 0x10741ad87d7126e) (w 0x1dd24c4c66308fe 0xa443eb893712de 0x11fc20e8989051e 0xcf440847758cc6)) (q (w 0x32452d498986aa 0x23d441184db151b 0x18b414c87751312 0x77c30547758c2e) (w 0x12e43ba8896957b 0x29e4350868f0ade 0x1a1225cc26f10ba 0x197c2d385a9129a)))) (q (q (q (w 0x12e635084b88eeb 0x24aa4a6c6a110b9 0x16642604acb8d46 0x2b3626d88f48b33) (w 0x2ace35083a91565 0x2512567c6a1120d 0x229c3ac49459566 0x2ace34787e08eb3)) (q (w 0xea45598acf1471 0xec01e82f89567 0x2b463ac807d0562 0x24dc31c89471429) (w 0x1f5c03e88e10d1e 0x2acc567853b0d42 0x15bc4a2828f0522 0x4d24a2c4b914f2))) (q (q (w 0xec001803901e2 0x1edc4b640f18016 0x23ec06484db1506 0x262430b88b31052) (w 0x14541d4839d0d1e 0x2adc18483df128f 0xc0a50ac66308fe 0xec01e87e10c72)) (q (w 0x110c222825c959f 0x2b3c4b7854b046a 0xd6c15883dd1586 0xb0a569c41d0a92) (w 0x1c843aa89b5936a 0x1e3c3c287390f32 0x141428086868e43 0x1d5639086428a0b))))) (q (q (q (q (w 0x137c2bf85570ff9 0x1d5256ac4c30992 0x2b660628ad78f6e 0x152c21b8ad51002) (w 0x185c55a86390a0a 0x262435085490a2a 0x28544a3868f15a6 0x97250ac66308fe)) (q (w 0x9e413a82fb07a6 0x2b3c221844512de 0x1a1c28286070a96 0x15c455a86390d12) (w 0x15244a3868f142a 0x976331847f083a 0xac4222c63d05f9 0x251e30386868ae3))) (q (q (w 0x2ad431c855913ce 0xc24078807d021e 0x2adc1488ab3083a 0x198c2a4825d051e) (w 0x12fa4f3c2bd08fe 0x10743508ab50fae 0x152412e82911566 0x12fe1ad866308fe)) (q (w 0x285626484df0ff9 0x12fc0dd83d515a1 0xa44559841d062a 0x198c23f8549051e) (w 0x137c56c425d84ba 0x9744c486a11002 0x185c4a2856f13ce 0x9bc4a684b90a2a)))) (q (q (q (w 0x9be11c81e284bb 0xc9a1eac65f064d 0x1cc43b7441d846e 0x12e600085830d82) (w 0x16042be84ed0ac9 0x15263d1877c897f 0x199208ac11505f9 0x1e8c39545838f36)) (q (w 0x1dbe18c87170e57 0x212dc23904b5 0x7c435d46b98d72 0x1b923bec29f053a) (w 0x1b960838001144a 0x12a2195c32b00dd 0x15ea4a2c46901fe 0xec4c749898aae))) (q (q (w 0x9d613a8aa8931f 0x102a02bc03900ad 0x11542b0440b87de 0x159622a85648ac3) (w 0x158a23ec3f108f9 0xf410a456388aa 0x47601d811c842b 0x47a08cc03b0231)) (q (w 0xec08d411f8076 0x114622884648237 0x15202cc03900b1 0xfb420240558072) (w 0x11963128996880b 0x26424cbc2ad13c5 0x115c3a349918c3a 0x41e01981068e8f)))))))) (q (q (q (q (q (q (q (w 0x1022084c0330211 0xf941fd4409806e 0x1546226855087f7 0x83a1fcc3e507f1) (w 0xa8450c420f806a 0x279e15689ea93c7 0x285a4dfc611137d 0x185c54149eb8562)) (q (w 0x28662398a90942f 0xb82512c617154d 0x151452f42e18c26 0x29ee2998a7a94bf) (w 0x25524a2c4cb1289 0x13544dd49558992 0x1ede2ef87b69377 0x122a390c6190e41))) (q (q (w 0xac41d8448b8c22 0x2a0e0198a848763 0x20afc33f02bd 0x1b1400e40018d82) (w 0x76365801c8d83 0x1ba362c6db00dd 0x1b8c04e406f8dae 0x276370809c8d97)) (q (w 0x106a0eac6fd03a9 0x1d4c219441b8e9e 0x13fe3b184fe8867 0x169236bc7730b49) (w 0x1dfc2fb45a58ee2 0x2763d1809c8bef 0x169227fc7a309fd 0x1de43a145a58f46)))) (q (q (q (w 0x1b863bc87768db7 0x75200ec7790039 0x1db43a241d58ef2 0x1bf63b6875e8dc7) (w 0x1cb2365c76d0d95 0x1e64360472d8f32 0x1c5639c87148d83 0x1ba385c7390e15)) (q (w 0x1e4c35c406f8f22 0x1ce63c987488d73 0x1ba220dc7690835 0x1cc400046e98e62) (w 0xfb61f680148003 0x5220fc41f0029 0xf8c00a43f187e2 0xfbe1f7801487c7))) (q (q (w 0x52213c4270029 0x234c00a47318f7a 0x1d1646780148e87 0x523a4c8510029) (w 0x23ac00a474f9066 0x1d7e40b80148ea7 0x523b1c8d90029 0x22dc00a476990da)) (q (w 0x1dc644480148edb 0x523b9c8e50029 0x23a400a47778fe6 0x1dfe46e80148ef3) (w 0x10b200ac8e10029 0x2421640118022 0x4e009842c8013 0x1022216c7c10859))))) (q (q (q (q (w 0x102a204c44b07ce 0x1efc1f1440b88a6 0xfbe01f83ee87c7 0x1d0a017c02f0e61) (w 0x1f2421644538f8e 0x1cc630f89e6885b 0x1d123a1c6551431 0x1ebc3a447458f86)) (q (w 0x1d3e3d5874e8e93 0x1d7a3a9c7e10ea5 0x1f3c3b1475f8f52 0x1e463e588d48ec7) (w 0x1db23b4c7b30ed1 0x1ed43b8476d8f76 0x1dce3ed87728ee3 0x1de23bbc7a50eed))) (q (q (w 0x1f4c3bf47798fbe 0x563eb80148eff 0x25523c9c6331289 0xd9c1d847998c22) (w 0x1e8e1f6849e8763 0x1ea62fe8609056e 0xbb23d5c0110f21 0xa6417747af8532)) (q (w 0x17f4304849e8f7b 0x1f0615b832c8f7f 0x27623e1c6210b21 0x19744e647c78c06) (w 0x1f2e32e83268f93 0x127a3e7c2b10766 0x109a3f9c443087e 0x276a40bc2b9056e)))) (q (q (q (w 0x182a419c2b10766 0x13843fa48518c42 0x139c479486d89ca 0x1ff2444c86d0ffe) (w 0x1fd245bc4cf09ce 0x201a45bc8b7130e 0x198428948cf9502 0x23564a4872491a7)) (q (w 0x236614c87bd0586 0x23763bf84e50eed 0x23863bb84d30ec5 0x125c05085f90651) (w 0x239623a82b90932 0x23a611b83d50025 0xf5c4c6810f0ae1 0x15c61ce835b0612))) (q (q (w 0x1af2475c5d50b59 0x251646d89030fa2 0x25562fc86050935 0xa4a4c3c63105d9) (w 0x137447b49cd80e6 0x112c36f840893b3 0x82c0f382228dbf 0x83413f822493b7)) (q (w 0xfdc24149e79506 0x49439189e29433 0x2a161058a829503 0x1dca548c22b0d79) (w 0x1a1a553c0130022 0x270c3c983870a9e 0x2a161068a849553 0xfdc02481ef0d81)))))) (q (q (q (q (q (w 0x1eaa360c0c700ba 0x443af47ab8026 0x444504ab38026 0x443bb4ab78026) (w 0x29a447b4ad18026 0x278c54282ec95a7 0x2b561c886310542 0x194c32a85cb154d)) (q (w 0x1d2256cc6710ce6 0x2256dc0110026 0x19cc32986550b96 0x4c1f84add8ce2) (w 0x12ec01f847708f2 0x34416d4adf884a 0xab43bc4ae1855e 0xab40fb82d895c7))) (q (q (w 0x186406282c295cb 0x38c068877295cf 0x44004876c95d3 0x243b44aeb8026) (w 0x1212576c0130022 0x2456d4aef88da 0xa1402d825095b7 0x11b407b809c95e3)) (q (w 0x3de0288226813b 0x2b7456c4af391ee 0x245534ad99216 0x19c256ec5c5154f) (w 0x2455b4af58c36 0x3c00380ec956f 0x2be628e848495ef 0x1baa57dc4d90182)))) (q (q (q (w 0x443b846eb8eb6 0x223e44780130012 0xbfc05880f30249 0x8940f2820705ba) (w 0x2bb257ec2a9044e 0x17142df887390e6 0x1c2c3688afc95db 0x2bfe0f680f695fb)) (q (w 0x492580c707044d 0x2aca581c0330062 0x22f45754ab38012 0x51407a86ca917b) (w 0x1d4435d86c308da 0x8b4115822f0e96 0x263207ac0c50536 0x1b0e1f083db074e))) (q (q (w 0x18411786b70da5 0x3d235bc251049a 0x944126805f00ba 0x1c74389871f15e2) (w 0x19c207ac1ed147e 0x153c2544aeb86f6 0x1eae00487aa960b 0x2c1e32985bf0ce9)) (q (w 0x2b4e0d480c115a5 0xa5603d80730529 0x1212584c5c50ce5 0x2bca28bc46b0a2e) (w 0x2092579c71d0d9a 0xddc4044b0b86fa 0x1b0e1ba86c2961b 0x2400980110e9d))))) (q (q (q (q (w 0x2c3e0fe82d68e9f 0x6c23a7c8370e9d 0x31454a46f98df2 0x11ac27c8484906f) (w 0x171c30d867489f3 0xfa41f284869623 0x2c560ff885a9627 0x51c28c84f909fd)) (q (w 0x1ae438044f988d6 0x1afc3b2852489ff 0x121421884868a4b 0x182a35fc7390863) (w 0x171c42e470187e2 0xfe639e83f88e73 0xb7c16b82a90621 0xaa418282da8ecb))) (q (q (w 0xdc41bd8812962f 0x2c6e02882229633 0x1aec36c85d30e95 0x10c429245d38d72) (w 0x2c762e385908a4b 0x1fe4329865515a1 0x12c0d6812895a3 0x2c8607188a0963f)) (q (w 0x2c8e154830505b1 0xe5e1cc83970db1 0xe66143828b1099 0x2b9a592c62d10c9) (w 0x4400a4b278536 0x2ca648380130012 0x172c5944b2b8b8a 0x194c32a8b2a965b)))) (q (q (q (w 0x12c0d38128965f 0x194c32a88bc9663 0x1fe40048ad09667 0x1eaa3fcc6550ca6) (w 0x139c47747ab91fe 0x2b4637a8af491ff 0x4c00480110ef1 0xea417d4b35921e)) (q (w 0x2cde31c82a9060a 0xbc259cc38f05dd 0x7441124b3b84ce 0x155c2be41d1844e) (w 0xea418283da967b 0x7d637f81f4967f 0xbba37fc05111f1 0x87a5a0c2ed150a))) (q (q (w 0x1d325a1c1e70416 0x11dc305474d808a 0x28c630f8a30968b 0x28325a3c6390d0d) (w 0x2c4c4d14b498752 0xabc3b84b039606 0x344071877e9627 0xdb44054b4b9042)) (q (w 0xea45094b4d86de 0xabc15680149427 0xcf44344b4f85be 0x84417d4b51866e) (w 0x2d5610182d696a7 0x256631181ff12b1 0xb5c15782ad1641 0x7d2590c1ff05b2))))))) (q (q (q (q (q (q (w 0x2d5e11381f58d6a 0x2ce615080fb1671 0x492529c2a114a5 0x3443c84b5982f2) (w 0xa444fb4b5b81c6 0x12025aec3db07c2 0x182a5afc79b0eae 0x1b125b0c47b055e)) (q (w 0x5721c6c38f071a 0x15220aec1430342 0x132c55c459f8b3e 0xabc156877296c7) (w 0x26f626589bc96cb 0x7fc5b3c2030e91 0xb6c16b82af055a 0x20341b9884696d3))) (q (q (w 0x2db637e872696d7 0x268a5aec36d16b9 0x1354241851707ea 0x212c59088108a2f) (w 0xd241a6834f10ce 0x178c3214b218662 0x257c37e87830952 0x3fc26982f30e4e)) (q (w 0xa8c15286b896df 0x3f407c86bc8547 0xacc15a83ec81fb 0xaa418382fe96e3) (w 0xbf41098a2a96e7 0x28ae1848a3905f6 0x2fc19d86130585 0x11405e812896eb)))) (q (q (q (w 0x149c2aa857a96ef 0x2dee0c5811896f3 0x3b24fac2b113e9 0x77411f4b7d804e) (w 0x270c5b6879296ff 0xae40a6832896db 0x107615b841c9703 0x2c825bfc27116fd)) (q (w 0xd740a94b21866e 0xfb25c1c32f064e 0x163c33a4b858806 0xab45c2458f893e) (w 0x2e1616e8a8b055e 0x229c2df85c5156d 0x7e41008428970f 0x12a437581229713))) (q (q (w 0x1e3c36887888dd7 0x2e3638380f69717 0xbc25c7c0c511b1 0xa1c07b48d591aa) (w 0x2e4e4ab875c9723 0x2e5617887230249 0x2e5e32a852d0ce1 0x2d0239ec0010e79)) (q (w 0x1e225ccc5f50bd2 0x14b424d4b9b817e 0x1274011813a973b 0x11c424b4b9f81be) (w 0x2e8e23484a69743 0x1be03786d300c1 0xc0a369c9a50f79 0x2e96159863d0422))))) (q (q (q (q (w 0x126a4a3c94705f9 0x3143db4ba78162 0xb243be82c29753 0x62c0c789468efb) (w 0x2eae08d8302928f 0x2eb605b80c30d71 0x1af25d7c3f7090d 0x144a35ec20d0416)) (q (w 0x186c337414b8296 0xf644a387469763 0x251e1d4863907b6 0x2ece0e081b300f9) (w 0x1a124a8c61d12a1 0x28aa5dac5d70756 0x27743214a2b8c7a 0x2ed25dcc21f176f))) (q (q (w 0x13ac4cc4bb58c6a 0x1e624ccc1130c7e 0xaec3804bbb8192 0xaee0088009085a) (w 0x290254fc619153d 0x3aa5dec2990c5a 0x144a5dfc0110012 0xaea5e0c47b0142)) (q (w 0x13b408c42bb8026 0x155c31b84c1096e 0x4c1f883ef0ec6 0x25725e1c42d0022) (w 0x1d8c1f7803b0c6e 0xcfc18c495d884e 0xabc18589b6978b 0x188c0fd89c8936f)))) (q (q (q (w 0x110622384409393 0x2d1632d86371689 0x78a5e3c5c71339 0x28ba13bc27304ee) (w 0x16fc56e41898312 0x187c5754a2f9216 0x1ab434a893095bb 0xbe618082f895d7)) (q (w 0x29da180c81b1565 0xd1c464481b856a 0x2fc3fd4a7786aa 0x148c5b14ab38192) (w 0x4e400f813c9793 0x2f3602a813c9797 0x2f3e159821105fd 0x2f462aa865b0d0d))) (q (q (w 0x1b124cdc4e91335 0x46a118c74b0462 0x1ac0b7474b8322 0xf942444bd381ae) (w 0x115434143e587d2 0x16a411f445588ae 0x125c06a83ec88af 0xdbc58b4bd58936)) (q (w 0x2f6628a867097af 0x195c15583650651 0x2f76215854697b7 0x211a3a5c0a70e95) (w 0x21825efc33d0682 0x2f7e5ef887f0672 0x2f8623a809f093d 0x2f8e01d803d05fd)))))) (q (q (q (q (q (w 0x1a14341819b0ac1 0x2f9e295851297cb 0x15ce2ba85730131 0x2f725f4c47d0c15) (w 0xa420244238846 0xbfc0cb82fa97bb 0xddc2a2867297d7 0x102e01f840a97db)) (q (w 0x19ba4d0cbe31341 0xac417d4bef8b7e 0xad43b94bf1873a 0xafc2f282c897e7) (w 0xcbc0c88b82857f 0x246c23889248323 0x2e0e21a84508593 0x1d4a5fac6d10245))) (q (q (w 0x2fde48980130022 0x4e409d808d00a9 0x149c299801297f3 0x2ff62e1866e97f7) (w 0x2ffe199838911b1 0x17da600c7070581 0x8722fbc9c30e52 0x245fb421d94de)) (q (w 0x7e412d4a6f9226 0x2a9e4858aa684b7 0x2b6a453c8a7156d 0x1964475485590aa) (w 0x2ade2df8b2a91d7 0x2d6a56dc5c31659 0x186c5834b2d81ce 0x2d365a68b6a96b7)))) (q (q (q (w 0x217240dc63f1035 0xdc36f4b6b95b6 0x2da63118b688dbf 0x266a25ec63f0979) (w 0x170412d499b8c3a 0x1ea615c87a884b7 0x20da04ec2a50139 0x186c2c842a58c32)) (q (w 0x2dd614d8b74906f 0x23a24e8cbe313a1 0x18845c248e9856e 0x2f563128bd4970b) (w 0x163a27cc64f09f1 0xcc07e458f8c36 0x2e3e30c8b8e81fb 0x2e625b7c63316dd))) (q (q (w 0xd435e4b9987d2 0x250631989408d7b 0x174a521c6191485 0xd4407a45d3889e) (w 0xf961f2851681eb 0x197432c865b114d 0x266e238899a8a2f 0x19b204ec0b70139)) (q (w 0x2fde37a861d0a5a 0xcba469c14f11a5 0x2a7a601c65f0b52 0x14740648469098a) (w 0x12de2c984b6980b 0x301e30386090d06 0x1022391c72305dd 0x13b42bd4c0981fe))))) (q (q (q (q (w 0xc2417e4c0b8aae 0xcac3738108981b 0x15fc04889f68657 0x2ac2373c0390aae) (w 0xf841ed826d011e 0x16a41ea40398072 0x19840a7832887ab 0x28944b486649563)) (q (w 0x1f024b4c6490c2e 0x255c52147c18cbe 0x1e3c3c289831487 0x30460258126981f) (w 0xab458941af835e 0x304e0fd82de9627 0x19c260ac4030f7d 0xc9260bc53d0cee))) (q (q (w 0xe8c3e5439f873e 0x30664ee80f68f97 0x1212577c0b715dd 0x205c5054c1b818a) (w 0x282e1b3814f0cc2 0xdf42e386550ce9 0x14b429f888e983b 0x308615582da983f)) (q (w 0x20f4421851d1619 0x261e1c88986961b 0x19c24d5c9ab05bd 0x4a611c66f0886) (w 0x170c0094c258b92 0x95c2d64c278b96 0xec41e0827704f6 0x283c3e0865f0326)))) (q (q (q (w 0x1b403280130742 0x1c5058367056e 0x270a12bc237001a 0x170461243b18532) (w 0x7e42e48a568783 0x7e41e0825e8f83 0x195c30e899e94af 0x1b412b88e8984b)) (q (w 0x340038a0b06ce 0x1c505823714ae 0x200a12bc367001a 0x28740bb48e9818a) (w 0x25f64be81229417 0xbaa52bc25d117d 0x3ba175c2f30bd6 0x3be003800f025a))) (q (q (w 0x4a179c20717e1 0x1c92614c5450a62 0x18d422a4c2b8e5a 0x1cce0d4873288ab) (w 0xdc45918b7d162d 0xcc43394b7d8c3e 0x30be15f8515185b 0x2ee24c3c2a1130d)) (q (w 0x8fc1934c3183ca 0x30d61b282da9867 0xb6a536c63f14d9 0xafa61bc2a9060e) (w 0xc1c16e4c3983da 0x6ac54e4c3b8552 0x30f60ee8214953b 0x244a22ac65108a9))))))))) (q (q (q (q (q (q (q (q (w 0x115448749138d2a 0x115648589071226 0xbc2487c62512e5 0x188c36749138d7a) (w 0x242c35084548d9f 0x3fc5c74455920e 0x209461288ae920f 0xd241a383331272)) (q (w 0x14fc180490b8662 0x2cd24b9c5430a5a 0x247441385410a5e 0x30fe3148932971f) (w 0x246c41285431271 0x310e39c89349883 0x311624d802916e1 0x17ac2ef8c01044d))) (q (q (w 0x30fe34e8c3e9803 0x22bc42f86571621 0x311e1988333068a 0x24ca624c69d1265) (w 0x31363148c4b8d22 0x23da627c6931259 0x1a6c4994c518f12 0x31563298bfc98a7)) (q (w 0x2b6429c8529154e 0x31661ba861b18af 0x2bce0f6862915e5 0x2bcc62dc2871265) (w 0x17ac2ef81ed058a 0x217a579c629018a 0x30fc4638af318b2 0x2bce3148c4d1272)))) (q (q (q (w 0x2bcc626cc531259 0xb12579c6291236 0x1b341114c5992f2 0x49262ec2070e3a) (w 0x6ac54b4c5f949e 0x31862f585df06aa 0x3cc0f6897f1475 0x1dcc3e08ba510be)) (q (w 0x318441280e501a6 0x23dc058892d00a2 0x125c24f84c309d2 0x28ee1fe86210bd6) (w 0x2a9c51d85331899 0x195c32f86611272 0x189c1ce82b10c16 0x249461f88c70c42))) (q (q (w 0x11fc16486311132 0x28ee314862f15e6 0x1e22630c2871801 0x34c38f8825149e) (w 0x9c0f28773058a 0x1f0424f88370162 0x2d6c32a8aa707fa 0x177c1ba85c71622)) (q (w 0x31823c4c6210bd6 0x217c630c1ed0672 0x231c47b80510f12 0x2bcc23f82c9187e) (w 0x18a451d88af0c5e 0x194c32a8aa68f13 0xff42c3866d187f 0x1e2449684e91742))))) (q (q (q (q (w 0x249457986211266 0x31423c4c6290c5e 0xcec161871f149e 0x14d4620892d017e) (w 0x17ac2ef89390f12 0x28ec4578af308fe 0x18a449986910c52 0x28ee285860a8f13)) (q (w 0x17a42ef84dd1835 0x177c0628c5915e7 0x14fc5534c518bd6 0xa424d4c598a5a) (w 0xddc1f04c63892e 0x30961b58c2498cb 0x2102633cc5710bd 0x1c023c4c6290f12))) (q (q (w 0x2b0c0088009085a 0xd244094c6988aa 0x1262635ca77104e 0x2132636c0e507fe) (w 0x27c64f888c906a6 0x5b40bb850702ad 0x197415b8aa082db 0x1f622a807c8a0f)) (q (w 0x27b21d0c4550741 0x11544b749ed88aa 0x25d622a897492df 0x27da4e8c45513a1) (w 0x115450749f788aa 0x2ab622a8aac941f 0x28e225fc455097d 0x11542b84a3988aa)))) (q (q (q (w 0x4e22a80128ae3 0x263256fc45515bd 0x1154008498d88aa 0x2622a80088023) (w 0x28aa361c4550d85 0x11545ae4a2b88aa 0x2ece22a8bb296bb 0x2f0a15dc4550575)) (q (w 0x11545df4bc388aa 0x62622a8188977f 0x2fea12bc45504ad 0x11541e04bfb88aa) (w 0x309e22a8c268783 0xe2373c4550dcd 0x1154614403988aa 0x30a61ba89b088ab))) (q (q (w 0x267a637c48f0b21 0x22f2638c65106fa 0xd7c15d4c738a7e 0x278433885bf0b8a) (w 0x7b41418c0098eb 0x19c41e5868698ef 0x156c63a4c798ca2 0xca263ac65118f2)) (q (w 0x60c0934c798e96 0x31f629887aa98f7 0x31fe498853d1051 0x320648b853d1039) (w 0x218c628c1ed18a1 0x320e3c48845123e 0x2a72642c03d05f1 0x321254ec5eb0bbe)))))) (q (q (q (q (q (w 0x251c4e94c858076 0x1e24357893a928f 0x1e244658789126e 0x32263598932990f) (w 0x32364638c8b925a 0x1ab44624c8f8d62 0x323e6468c8f1923 0x2fca649c37d1621)) (q (w 0x4c3a24bf38566 0x1ac435188c88e8b 0x2a9c11d88ea992b 0x22bc2a285310b8e) (w 0xccc623882510be 0x230a623c347068a 0x32346478c9793f2 0x25c43b788ae991b))) (q (q (w 0x217c1c381410642 0x171c5e885550e86 0x14d44a88671145e 0x179c2f586270bbe) (w 0x22ba3b7c61b0ca2 0x56c41286b706d6 0x7b412883c90036 0x13dc5e8885f070e)) (q (w 0x16bc51785c70516 0x2c7c52c84311266 0x1edc28a867113c2 0x24242f486270bbe) (w 0x31430d865111c6 0x1c4c38f8967149e 0x2b9c36487370e3a 0x17ac623876f1236)))) (q (q (q (w 0x311c3b7891b13b2 0x323464388c71082 0x14e42948aa68037 0x1ade10889a082b7) (w 0x24e44d0c6a91265 0x6e463801b14b3 0x6a58fc61d18e1 0x59c0754c718d5e)) (q (w 0x318c338857b013e 0x13a429a899b0e36 0x59e328855708e2 0x248c49a861b1232) (w 0x59e30e81669337 0x321c09082bd1335 0x31c400d862b191a 0x19b24cdc01b0d4a))) (q (q (w 0x1edc63b85150e72 0x28341d988ad0666 0x23d4328861b00a2 0x3143168897126a) (w 0x1abc643862b1246 0x1a94646801b1336 0x15bc464499b8036 0x48415e816718e3)) (q (w 0x204a63bc62b1182 0x323e198833b182e 0x171c22c83990bb9 0x1b84336857d0b5e) (w 0x2a5c38e8515033e 0x186c6478ae70f6e 0x231444f88b900a2 0x1a0c34385cf0766))))) (q (q (q (q (w 0x17ac31385df0ca2 0x155c31688850f12 0x22fc062862b1182 0xac45014c7798ee) (w 0x266c63b8c709407 0x190400d8c8d190e 0x1abc41f46418036 0x6e00d86411062)) (q (w 0x19c4611852d154d 0x150463646418c3a 0x31b6353892c9337 0x14b45174c779266) (w 0x18743288671133a 0xddc54e8824990f 0xd4442f4c8d8662 0x190441285c3153a))) (q (q (w 0x1874646899f133a 0x267e3c4893b0ca2 0x267c646c6a71271 0x246c47b805109c6) (w 0x267e499801b125a 0x217c29883511049 0x19c44ce89b1145e 0x2092647c61b0662)) (q (w 0x145428e867106ee 0x326630d8c8f0f6e 0x22bc28d833d153d 0x17ac328865d1272) (w 0x1a9c4994c9b8bd2 0x326464fc939193b 0x267c06284d91936 0x6c3c4893b125a)))) (q (q (q (w 0x267c3c48a44933f 0x326e3568934948b 0x18844fe8ca1925e 0x32962ea89d29947) (w 0x14fc653c5c513c1 0xcec54e4ca98c42 0x208c1588051115a 0x189c30588f5112e)) (q (w 0x18ac356892308e2 0x1dfa655c6210c5a 0xad4159855b0012 0x274c30586870baa) (w 0x248444a84710752 0x32aa656cca90c42 0x6c3138cad09ca 0x32844cf862d0c56))) (q (q (w 0x29144cf801b1946 0x32ae4cf86a31947 0x10b4008801307d9 0x250a656c40307fa) (w 0x250e651899f1956 0x2462651c62b1245 0x250c48b8cab8d5a 0x25fc5264943933e)) (q (w 0x1f045d2886101e6 0x39406980510ef2 0xea424f88f90162 0x22c459a8b8f09ca) (w 0x32b40ac892f1136 0x32be004820492ff 0x6c2ef8a7912fd 0x18142fc899f0c5a))))))) (q (q (q (q (q (q (w 0x196432d865d0ca2 0x2a724bfca451286 0x209c272833b0dfe 0x267c53c892f1162) (w 0x250c4bf865d0ca2 0x1a8c48e46ff948a 0x250c32886ff122e 0x320a37fc99f148a)) (q (w 0x23ec33889b10a2a 0x1e2433b847f0c36 0x24f41bb89438dfe 0x2caa4bfc01b0f12) (w 0x19c42df85310d5a 0x326c1bb861b133a 0x29164bf899f0036 0x216c28a8c5111e5))) (q (q (w 0xddc30d89b10ce2 0x1bfc00d8a45125e 0x29143288ca0948b 0x267c53c897f133e) (w 0x2a7c198894292ff 0x24c449e88290a3a 0x3143c485e90bd6 0x25fc4cf86ff09be)) (q (w 0x2bec4bd89ba9287 0x17a42ef882311ea 0x25fc4cf86ff0d5a 0x24009877e92f7) (w 0x14543db49bb8022 0x308c2e2833113c2 0x1a1c2ea855b1376 0xea4328861b13a6)))) (q (q (q (w 0x25ec4908895125e 0x18b4315801b0c4e 0x267c37f84df018a 0xd5454f49439286) (w 0x1a8c410897b8a46 0x31426f897f1286 0x17a42f5899f0dfe 0x250e1bb8c168dff)) (q (w 0x217c457828701e9 0x19c42d785c706be 0x24cc28a851913c2 0x1f6447189090f6e) (w 0x24ec3288c8f0c36 0x20944ec80c50f12 0x323c3b7891b1286 0x24ec49c86510c36))) (q (q (w 0x31145d040f58f12 0x14d423884e90c16 0xd444d888628a33 0x24da3dbc6f50662) (w 0x218c0f68c01050e 0x23ec02887b71852 0x146448f89431052 0x24a449e86f50c36)) (q (w 0x1e2431387e114ea 0x27ea28cc0f50c56 0x4c3b147b78a7a 0x2f444bfc0090022) (w 0x32a44a883a90b7e 0x18ac31389151126 0x28341d48890933f 0x59e316899f02ce))))) (q (q (q (q (w 0x267e44d8b49124d 0x59e316862b02ce 0x32b42748533092d 0x196c48e8927166a) (w 0x17e430286510cb2 0x329a0b3c62b02ce 0x25fa4ecc61b0a72 0xea44e98bd10baa)) (q (w 0x27ee31586271126 0x2d1428980ab02a1 0x1754447852908ee 0x1a0c1d483ad0746) (w 0x27644fd8557141a 0x18b4313861b0f6e 0x18b4315899f0f6f 0x45c2ca8302933f))) (q (q (w 0x209a4fdc46300fa 0x145429d8a9f0676 0x175c4b789fb167a 0x2cd41d485570d12) (w 0x226c49387df1162 0x194432e86590cb6 0x31426f899f0c0e 0x18ac316851902ce)) (q (w 0x17a42f5862701ea 0x29ea07ac121057a 0x3d400d416789d2 0x84c03e40f58dfe) (w 0x24ec55a80f48a33 0x17ac4bd499f8f12 0x2b3c03e497b8bd2 0x160424b84630c12)))) (q (q (q (w 0xd740ab4a458a66 0x1f4033817702de 0x182423a848d159e 0x127c0728bf2891b) (w 0x714522848d0c16 0x74435a448d8a66 0xfec2b9873b04fa 0x5c00f802500fa)) (q (w 0xc0c5f987bf0006 0x129407c84130b2a 0x130c028812501e6 0x238c3138a4511ee) (w 0x18cc44c86210fb2 0x7e48d8533085e 0x25bc24b8609159d 0x1b8c366801f0aea))) (q (q (w 0xb0c38f871d149e 0x123441280bf06aa 0x15645538cad0a66 0x274c5da86870baa) (w 0x18843c485eb0bbe 0x22641d48bd11236 0x3f200fc6270c66 0x8940f881e90502)) (q (w 0x105410384610446 0x49407984a50606 0x1c7452786e30d9a 0x285c02889330e3e) (w 0x127c26180b111ee 0x2a9c6568533092e 0x181432e8659115e 0xea45e8801f0c0e)))))) (q (q (q (q (q (w 0x242431386331132 0x7e48d862111c6 0xeb408c80a910a1 0x155c38d8a0d0752) (w 0x14cc5d0402589d2 0x196432d8aa7195a 0x249416484e9004a 0x189c48d8621003e)) (q (w 0x13cc2c0401f8242 0x1f4553853b08c6 0x2ed42ea882512de 0x24942ac84cb12f6) (w 0x28345e886870d0a 0x31423f81210c4e 0x144a012c7db003e 0x2cf42318aa708ee))) (q (q (w 0x2bcc47b40a98aae 0x17540a080a90a2a 0x1cac4b386830632 0x249438b871f0aae) (w 0x25bc319833d142e 0xeac4fb8899115e 0x941c383a90746 0x3142f385eb0c4e)) (q (w 0x166a012c7db003e 0x19f4231840b0a32 0x13cc2bd85810ab2 0x25ec28a8825038a) (w 0x18cc2658b631132 0x48431385df124a 0x196c55387db08fe 0x285c38f89670cb2)))) (q (q (q (w 0x314012865d115e 0x6c37f899f003e 0xba411140a981ea 0x164444c812503ca) (w 0x10e421a89fb00a2 0x262459e84c311ee 0x1a242eb896f0c4e 0x15fa07ec7db0aae)) (q (w 0x145421b8a9f0986 0x1a242eb896f01fa 0x17a42f580a90aae 0x2a9c2fc86070fb6) (w 0x293c19e86590cb6 0x285c38e86cd0e3e 0x314012865d115e 0x6c37f899f003e))) (q (q (w 0x130c54f40a981ea 0x118c2be857f0a2a 0x19fc1d589f712de 0x22bc553833d0152) (w 0x9432e86590cb6 0x17ac00f80c50fb6 0x1bfc4cf80f50bd2 0x1a84651401f8036)) (q (w 0x267c00f8a0d004b 0x1c62054c0f50dfe 0x267c07a80a90752 0x2a600f862d0036) (w 0x7a07ec6a11245 0x52012c0f5004a 0x27ec59442818022 0x175c4b78b3d0d42))))) (q (q (q (q (w 0x1c6456785570d12 0x18b407a87890c4e 0x196c32c8607003e 0x1bfc4cf80250152) (w 0x2efc24e42e98036 0x14cc29b84e9195a 0x12963508918891b 0x94174825d091a)) (q (w 0x6c1e18121057a 0x17e400f80f50dfe 0x2a432d86590c0a 0x9742be4025933e) (w 0x25bc0b384631122 0x224c3da888f00fa 0x19fc1d483ad0756 0x2a432c865b004a))) (q (q (w 0xf0c4cf801f0c5a 0x7e07a86ff0036 0x2602012c6591949 0x2fec004801107de) (w 0x1a0a054c53309d2 0x2a432c80f58baa 0xcc45868ba88153 0x186c6548c231072)) (q (w 0x156c3a7883d09ca 0x189c1d486510d0e 0x210c012862b1076 0x2114420862d105a) (w 0x59e00f801b0f12 0x7c42086a31079 0x2aac421416782ce 0xea40b38a0d0ca2)))) (q (q (q (w 0x18ac316883b105a 0x6c00f8841108a 0x11e4305401b8f12 0x59e2968a6e803f) (w 0x25cc5c742e98a7e 0xac4181448d88fe 0x14fc4dd45198766 0x19f632c88508ae7)) (q (w 0x2a9a37fc5bf0b21 0x19ca3c4c5310a8a 0xcec409497b887a 0x1514447499f913e) (w 0xccc45849fb8a62 0x29e63288946948b 0x267c1a383331021 0x291652288c8933f))) (q (q (w 0x29145a88349113d 0x17542cd4a45857a 0x2a762ea8aa694f7 0x1a0a47fc4df11fd) (w 0x118c5534af38ca2 0x1a2432c865b13ee 0x1db257dc7db0d06 0x1a7c4964b0d8196)) (q (w 0x209259ec8c71276 0x145428f849b01b6 0x2d2632a8cac8a3f 0x2d464638c491275) (w 0xbf4109810f00f9 0x2e3e5f18aad05f6 0xf225d4c053027d 0x149c51447358e6a)))))))) (q (q (q (q (q (q (q (w 0x16442e485c1154e 0x1dbc52c4c458c42 0x2104644892d1216 0x2f4454e86848edf) (w 0x28bc4758aa69217 0x320e2e785dc98a3 0x2bcc2d78ca188b2 0x14a42aa89e10afa)) (q (w 0x1b8418b822918a2 0x17ac38b871d0e56 0x242c1c3861b0bce 0x3296313865113b2) (w 0x217c0648b0b18ad 0x25d46528a4d152a 0x242c1d983b9115e 0x186c4ec89330516))) (q (q (w 0x189c2ef8651188e 0x24b400d88030fb6 0x1dbc48d8a591912 0x1dbe4638b511082) (w 0xb2431084eb0a3d 0x146e251851b1236 0x51c0a186bb0461 0x17ac18c8317028a)) (q (w 0x19fc25d42318bce 0x147e303860505fa 0x19ba33fc0091785 0x443bb490b86d2) (w 0x28262758a089617 0x2f0e2e485c1154d 0x2092623c6b3118d 0x311c4994c578f12)))) (q (q (q (w 0x25d40ad8c0a994f 0x1f6c57985d50bae 0x24b452c815b8aae 0x200c5a88627194e) (w 0x18cc49288c70036 0x27d23b7c76f1132 0x116420b4b518226 0x71c0db807c9963)) (q (w 0x2fcc1098bcb1967 0xc243ed82fd05f2 0x32de30d8938996b 0x4d401480270b21) (w 0x11e41f88a2f00a6 0x32e630d87db08ee 0x2a9a65dc3f50461 0x96e31087c104b6))) (q (q (w 0x80620182010f85 0x1dca65ec65d1701 0xbe25a9cbf316a6 0x6dc098807d0426) (w 0x175c2cd4131838e 0x102c5c7807d05ee 0x158a0dbc10f00a6 0x12ec32a8667097e)) (q (w 0xf841088cb90c16 0x2fcc047809105fe 0x4f45e583a71472 0x44c18487db196a) (w 0x23c63242f78c36 0x2c40648135104a 0xbdc2768c4c897f 0x18bc3188899124a))))) (q (q (q (q (w 0x1dbc00d88031276 0x4c465a42f78c4e 0xc243ed81c71472 0x249408982f70263) (w 0x24ec318862f1132 0x6c401876f0c4e 0x23dc22e85dc85ef 0x32942d786e1125a)) (q (w 0x9c16385910e3a 0x4fc0f680b10052 0x2d4c03e80531082 0x177c65a810b021e) (w 0x186c5da85eb0c4e 0x274c2e78933191e 0xf7c13e86c310be 0x251c1af88af0752))) (q (q (w 0x200c18487db0ca2 0x31363b782f70036 0x3142632c59505f1 0x314665484031322) (w 0x32944b38af91259 0x246c06482c70e3e 0x2d4c42081ed18a2 0x130c632810b025e)) (q (w 0x26b44578825189a 0xd7c1bb885f04fa 0x251c36183df1266 0xea4184802513a6) (w 0x17a42f586270bbe 0x323c00d88030fb6 0x2be63b782f70ca2 0x321c62c83cb0db9)))) (q (q (q (w 0x2fbc3c44c4d8ca2 0x3264064882506ee 0x23dc626891b09aa 0x19443b782bd18ea) (w 0x24940ad892d0c36 0x200c17b88990c66 0x942626c6270036 0x8c42ddc5bb00be)) (q (w 0x1c4c10f8b4305ce 0x124027872b0d9a 0x7b460087170e3a 0x22bc42f8287149a) (w 0x209447b88411266 0x321c4fe835f06ea 0x238c48485df1236 0x1944647861b0fb2))) (q (q (w 0x8c644c876f05ee 0x1a1c047855f00f9 0x135464c42e787be 0x4e405889fd91ee) (w 0x56c496876f0ca2 0xbdc44c8633124a 0x3134313801b1006 0x3262600caf90462)) (q (w 0x189c17381350162 0x6c40187db0ede 0x226431989250ca2 0x27dc25f8c9898a3) (w 0x1f6c60084c318a2 0x24b43b78651176a 0x2264319892502b6 0x189c00d880305ee)))))) (q (q (q (q (q (w 0x12fe57c8231189a 0x24b432889fd0edd 0x2264319892502b6 0x189c00d880305ee) (w 0x4fc058815b8462 0x2be400d8803189a 0x56c064882493fb 0x8c4626803906ee)) (q (w 0xe63b78af9097e 0x20941bb87890ce1 0x1a0c2ea815b0192 0x12fc01c89fd095e) (w 0x226431989250462 0x19443b7862715f2 0x2ed4659861b05ee 0x1f6c3b782f70ca2))) (q (q (w 0x12f201cc01b1006 0x8443b984790b2e 0x4c45e58bf305fe 0xc2431789250226) (w 0x6c40186311132 0x313a098c6270ede 0x18bc492813109da 0xe449c801b1006)) (q (w 0x24b401c8c9e8263 0x189c16484bb0aae 0x18cc49281311276 0x6c40183091132) (w 0x196436e415b8ede 0x126c2828cac8463 0x4b41188621093a 0x4c449d862702b6)))) (q (q (q (w 0x226431982c91236 0x1dbc00d88030612 0xbde2ab8c7682b7 0xc2444c8633124a) (w 0x4c449d801b1006 0x11e601c89390ede 0x16bc49688eb17f5 0xc5c3328c9d0452)) (q (w 0x1c5c364872b0f36 0x14542f385eb0bbe 0x96c6038b44895f 0xfb4257897110be) (w 0x4b424e849b0806 0x188423c871b021a 0x1f6c2f586270bbe 0xb2448d89251082))) (q (q (w 0x200c18488990c66 0xf3c1e583870036 0x56c1d188af067a 0x24e43b781311276) (w 0x2834636415b8072 0xb262ab8c6c84b7 0x189c12d86050976 0x157c343425b9266)) (q (w 0x22bc42f865d131a 0xf3e3ed833d06a6 0x249401c825b1271 0x200c18488990c66) (w 0x4c449d876f0036 0x1814259868684b7 0x11e425b868888f3 0x2264319892504b6))))) (q (q (q (q (w 0x24ec00d88030612 0xbdc3b786270262 0x4c449d80391272 0xc2444c8633124a) (w 0x96e3b7801b1006 0xbde19883cf07b9 0x1c6c30285930d05 0x22643198925084a)) (q (w 0x4c449d876f0612 0xb24313801b1006 0x18cc49280391272 0x24ec3b783091132) (w 0xb2600d88030262 0x122410583f71975 0x257c395896705d6 0x32450b87170e3e))) (q (q (w 0x238c48485e90bbe 0xc2444c88410fb2 0xcf43b7801b1006 0x2094045816c879f) (w 0x14541e785570afe 0x4b4353892d1312 0x24cc16480f3021a 0x249401c893911ee)) (q (w 0x200c18488990c66 0xeb41c3815b0036 0x1fc1d188af0796 0x4c449d825b13ee) (w 0x31da096c7db0ede 0x4b401c893909da 0xc2444c8633124a 0x4b600d88030ede)))) (q (q (q (w 0x209436485230b05 0x37c06b82c71236 0x4fc0f685b90162 0x6dc42f88411266) (w 0x42c0878b53131a 0x17ac31385df196a 0x6c40187db0bce 0xcc41ef80391272)) (q (w 0x18cc44c83a907b6 0x1dbc098893b124a 0x13bc63b415b825a 0x200c01c89391236) (w 0x32320b6c15b0036 0x96e49681b78072 0xbf43038c6513a5 0x29445e942c98752))) (q (q (w 0x148c412835d079f 0x14ec1e744798a2a 0x286c064882506ba 0x263442f85b908f2) (w 0xb24085810f16a6 0x5b412d8bd1154e 0x179c313815b0986 0x9401c89390bd2)) (q (w 0xf7c49983db0662 0x249431988990752 0x200c098893b025a 0x56e3b787db0036) (w 0x4f45e5808f00a9 0x2624496416d87be 0x199428a851b0593 0x16e44b886c90f36))))))) (q (q (q (q (q (q (w 0x4444c6885f1082 0x179c2f585df02da 0xf7c00d88030fb6 0xe449c82f7025a) (w 0x4c449d815b0ede 0x13b4636416d8c4e 0x6c401816d05ef 0x24cc0ad80391272)) (q (w 0x24e43738c6c82db 0x24ec0b6815b0072 0x31121e7c76f0262 0x7e412d8989092a) (w 0x37c06d87730706 0xf3c09e813f021a 0x5b41d18039057a 0x200c098893b02b6))) (q (q (w 0x4b43b783e10036 0x152c2c98a2c84b7 0x4fc57d846302d6 0x155c4c486e70afe) (w 0xf8412d81b7125a 0x4b400d88030c4e 0x5b43ed89f702b6 0xe43b781311276)) (q (w 0x1a9c28a82c882d7 0x7b42dc80b112d2 0x23c42f8841027e 0x6c401816b131a) (w 0x27dc1d6815b025a 0xe8c457833d0fb6 0x1dbc098893b02da 0x24cc17b80391272)))) (q (q (q (w 0xe449c801b1006 0x72c63b408f82b6 0x1dbc01c8939011e 0x289a01cc01b1006) (w 0x1abc465408f8806 0x24dc01c8629025b 0x24f2098c0390c52 0x218c361815b956a)) (q (w 0x27d445987e118c2 0x44c09e80410c4e 0x29d4184862b1252 0xe4314801b100e) (w 0xe43148131126e 0x5ae01c8629108a 0x13b449b8aeb0071 0x201c315892902d6))) (q (q (w 0x5ae01c86290036 0xc246598213139d 0x44c0b5813102db 0x201c3f0862b1252) (w 0xe453a86290036 0x5ae35880388263 0x20040dbc6af0071 0x23a12dc01b0fde)) (q (w 0x1ac444a408f8c42 0x5ac0db892a8593 0x230c648803882d7 0x1abc491416b82d6) (w 0xbde01c862b036f 0x302c29c800915bd 0x109423b803f12ea 0x223a1e7c5570e36))))) (q (q (q (q (w 0x25d460585290a72 0x175c1e7803b0226 0xbdc2ab86830baa 0xe431686270ca2) (w 0xbde0b5825b0262 0x109635286af1269 0x11e62eb83b90d19 0x4a244c4250071)) (q (w 0x1222257c6590cb6 0x17541e742f785ee 0x23221e7c55715e6 0x23141e784898d42) (w 0x44c38d860508f2 0xbdc46088850aae 0x18ac313825b02d6 0x96e01c81310c5a))) (q (q (w 0xe431581b71181 0x1fbc3578800836f 0x6dc0b584ed05ef 0x5ae01c801b04b6) (w 0x6de00480131615 0x29e2033c06702ed 0x96e1d48309190a 0x21244fd8351101d)) (q (w 0x26c433786710b7e 0x2002259c3310c36 0x12fe3ff84b78d5a 0x146e44a86ad112d) (w 0x18ac65186ad1241 0x274c0898c648a97 0x5ac32883a90612 0x12fc2a5851b0262)))) (q (q (q (w 0x12fe01c862d0036 0x146e4308373104d 0x152e3ff86a31009 0x160e49086a3124d) (w 0xe0c0f680d70e91 0x157c058898d1576 0xb9c343827d026a 0x81c10983db07be)) (q (w 0xbe40b68607056a 0x44c5a88c0d174a 0x177c1d48309190a 0x4c415e85eb0c4e) (w 0x160c00d854b02d6 0xb9e01c862b097e 0xb9c44a86a31135 0xb9e01c862d097e))) (q (q (w 0xe409886510f6d 0x147a25fc16b05ce 0x147e0898a0d09da 0x9744488b790151) (w 0x155c27681cb1312 0x189c44987eb1136 0xf0c01c862d0036 0x12fc0b5813105ce)) (q (w 0x152e55788048153 0x147c07ec0fd124d 0x2a41d4854b0612 0x189c0b582e7097e) (w 0x4c401c862b0036 0x26645cf83ee8153 0x20f20b5c11309d6 0x2a401c883f0d5a)))))) (q (q (q (q (q (w 0xf3c350884285cf 0x1c6c3028479107e 0x20ec089855709da 0x18ac00d86270fca) (w 0xb9c05481310072 0xe431680a9105a 0xe600786b68037 0x18f410983af0605)) (q (w 0x4c632b866e8153 0xb9e06680dd0ee5 0x63409a802100a9 0x187c61a402180e6) (w 0x12fe31e8bce88f3 0x2cf228fc5630981 0x15343e645638d62 0x2c4201bc033006e))) (q (q (w 0x1a64498454d86d2 0x230a2b1cb3d0ac6 0x2cf42b188cb0d2e 0x14740648ab88ac7) (w 0x177e10187788b07 0x179e06680dd0e01 0x1dfa2f4c02105b9 0x189e0fb85eb83fa)) (q (w 0x18be06680dd0ed9 0x29ba35bc53102e1 0x255c4da46dd8a8a 0x242a373c6191292) (w 0xfc43d1471b8cae 0x183c309887e8edf 0x227c4cf89648f47 0x4e404689d08f6f)))) (q (q (q (w 0x18fc08987cd8276 0x187c1b282d89077 0x184430988749217 0x25d6287847c92cb) (w 0x31ca4ccc5b91265 0x1a5c46349b58a5a 0x161c33a469f8d3e 0x27ee23384a6939f)) (q (w 0x1e224fec0df0ee5 0xdac338866f07aa 0x1b6e36d878a942f 0x1dc24d5c61f1355) (w 0x1a644204a278406 0x29462e3871a945b 0x1ada53ac5890cdd 0x80c5b246b7829e))) (q (q (w 0x2b7e06b8b0c9573 0x20c257cc65715e9 0x32b424f4a2d945a 0x2c2e302865515f7) (w 0xbaa513c1fb144d 0x256a01ac033006a 0x179c23c4b0d8192 0x15ca23cc2ab0cae)) (q (w 0x7f416f45738a5a 0x7ec10187728bcf 0x1dca5bcc2df167b 0x217c1b0825703fa) (w 0xd8619b834d115e 0x2c7624183f31639 0x25825cfc46d153d 0x37458749618572))))) (q (q (w 0x2f3e0c98152961f 0x41e234846d020d 0xaf430b87a31271 0xc9c5e7832c8f47) (w 0x266c11d8008979f 0x11cc23a83f1064e 0x95c1b386090c0a 0x266e2c6849c8477)) (w 0xb5a5e9c3791361 0x20845a58ae10bd6 0x2d2e1a289708bd7 0x35bc36b0d6d)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725355524),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,89070240825456),(13,974901),(14,128450877253388956818538501),(15,9224480056517957402771),(16,57732997031599028166639764),(18,140203504705719),(23,89070240825351),(26,170428463505415),(27,12618536781614682906631),(28,74356833941526190629347480),(42,9664798852),(43,10201669764),(44,10201727113),(51,66498484090639526938181777),(55,1582216129874555527191914881269764),(62,95668115996806),(71,972894631594500229),(78,15237393441090730926099),(84,842273747579035798),(119,7822252752150899908757),(120,64079857652130375701569671),(122,1148555360443654366),(123,10920801280799883427865),(126,138552827387990),(131,10256772556582583205911),(132,10256777044239291965458),(138,74356870862036485904154771),(140,819742003801809042),(141,963857191877664914),(142,963870386419859607),(143,963870386419851410),(150,1144019866925080689),(152,1139544861982556347),(165,75566055071195379098968221),(173,139654889193593),(174,703177749821822150881258446868),(175,25942680003081725013854013281011702741382419578886),(179,76776124651994072762384510),(181,4949440321890948652714245124989074),(182,7121267459704650645638),(196,797232802361991302),(200,5071142201107727433211534411751570),(215,84628386437713650757320721),(219,1053962173263577112),(232,1333091880732483592),(234,128451984121095870547787811),(250,163423802844805316831514509316),(256,129756667682949),(263,1324083581899038754),(266,100067236438178),(270,10367286364749420593160),(280,140204243247294),(285,534854480056560543610554261638),(299,102815948365981),(301,9408978994413086105753),(302,8154023897059201384501),(311,8670771450496058425507),(314,131403183644834),(315,860285397108031651),(320,8634058123375895674992),(330,12886352031),(337,14499438109751106387972),(338,11363577191111498047513),(349,5071211541165355067697820354396340),(351,1387141674136010772),(356,1008906380209823798),(363,846777897163456660),(368,13872496532315707990069),(371,815240603264786552),(372,9372085528807870210174),(373,1396149973036613654),(377,9076667381809868628007),(379,105563317805080),(380,855785096552431766),(384,1053962173263609884),(402,855787295844155546),(405,1744480360882367976155257424183302),(432,4949356125041028204816929057677373),(454,119686534117683002794442758),(459,118479416146543790589607942),(460,864785694038827049),(461,2555776748051376657561661292544006),(463,7121289991997915218074),(464,869299743993495686),(472,11437373172956055117849),(480,130306759041187),(487,5172640920948294274554240267657366),(490,8744815141316982169778),(497,89070240825411),(498,31058203380799044118089469299689727936318880743430),(502,887298196832829572),(503,109412279795844),(504,950348591616016516),(508,1837510434241421316),(509,1459212463857246212),(514,116561924366468),(516,21878194247),(517,1753287),(525,14942340130748496445506),(526,9224227824150619988131),(527,923326993851793540),(529,1058469072567173276),(530,16912425025),(531,986377388634980484),(532,1058434982672908420),(534,128657491853447),(536,102762974708232082422341652),(537,126941195970631135958433804),(544,134154177249421),(546,855785096552530070),(552,14027423888),(553,89070240825423),(554,1139539363417579677),(555,1067448780742549666),(559,99135496273106796059697160),(562,959370087072440467),(572,5132058769974575931891700085235846),(574,981902380739747986),(577,12544200349672429617172),(580,1135012667334729792),(581,36574359911839825651802132),(582,1053963823134769180),(588,990910679573102740),(592,7121271974300132548756),(594,116556622143572),(599,140204578537635),(601,9335178501263527952437),(603,83571004678168),(604,32040186972370535933067268),(606,7969961829224420925593),(607,101167352012950),(636,8377477000597060416286307802914836),(639,10883876259756947587076),(642,1148553159742546110),(643,1148552059492458659),(651,140204578537530),(652,9408947465916823945366),(653,9298028311789867204636),(655,5152341173534742342002605238239382),(658,254429532957840411689486590722220885813176834497675284),(676,124826092412252981700476978),(677,138548666638360),(678,1139548159443689645),(680,12913288357932669026334),(688,1008928926708973726),(689,17047486656),(690,1144036915530088606),(692,693275741956238865851345977364),(695,105561505865792),(696,58337570702943275355152518),(697,9335106466769972928608),(705,841834289141892126078793064477),(711,626473225859655108036547354772),(716,74357756449884256280567958),(719,1022575349041176433238810968114),(722,124826092376219787239112746),(733,742798178566701107933872422941),(745,153826074712310752356334116195437035700228),(751,9297974255402750197884),(755,73751411787513495148462213),(756,4949380892003280824063920788652180),(757,4949462597254910172759631629910044),(763,20273120547284908965784663719762346009),(774,206718655995932),(787,8264956591673263145056),(791,7084364964907732607040),(800,9335178529861031919736),(825,139104060407996),(827,139105066270805),(830,9408947492307116638386),(831,631420150498008126055739801686),(836,140203706269886),(837,93091568025197764837482537),(847,12885942369),(858,14351864145614343290884),(859,9335038892430503157908),(860,14499438098204019703812),(861,14647012050793696116740),(862,1582191373794258791636246970105860),(863,534980375342558108005023515616144156803092),(864,126033652970105136648265733),(865,76471679362600695548346502),(866,14610172612439680614406),(867,17046683713),(868,3449141),(869,129660319644891343849947155),(870,3481897),(871,846776247694762132),(872,3547417),(873,2393542229418190921537392270819348),(875,130568490019389275818967082),(876,14462598659850004201478),(877,3088713),(878,76776124651994073097543806),(879,387348603703902224),(880,3481969),(881,3514697),(882,1744450644276205706123557501714436),(883,126033911292098154500366356),(884,3350807),(885,2393557092557860895820887300947988),(887,3449113),(889,4990076935575089786300996617814163),(890,16980598910),(891,3547421),(892,1947304459941199242945950717706246),(894,3514711),(895,1139544861915512996),(896,619044377583409274917980520580),(899,2531625),(901,3547433),(903,3416365),(904,2531629),(905,3481901),(906,3547437),(908,100063947726902),(909,1139544861982548141),(912,113944653095951862753304596),(913,10367601628269349584918),(916,3547447),(917,3383611),(918,3416379),(919,123153423212629),(920,1139510223138218132),(921,215421214094099937019488870425),(922,11400380605617169367072),(924,139104126631980),(926,11990680904179520684036),(929,1139532766214004890),(930,8634058123374821933128),(931,1076457628526428294),(932,774708206148550700),(933,117658147291287),(934,10920688689159931633669),(935,128657491853352),(936,15053020595190753755202),(937,1144003375592931454),(938,2454463750953366837139802702651412),(939,3449173),(940,837765198806908986),(941,3383639),(943,729668911339962396),(945,963859390498111574),(946,73751559392992930879963284),(948,810737003167514676),(950,864780198695960640),(951,604181237950387018668943917188),(952,819744202422255670),(953,89070240825464),(954,9408906959908926619835),(955,729666712316706840),(956,1134996176338190460),(958,8052879218775196961843489800355846),(959,1008895386771816544),(960,2150158270771006118228631549427716),(963,3449209),(964,1139539363417530488),(968,954852191243370580),(969,12617996332616766644249),(971,3416445),(972,544986138285875220),(976,3383679),(977,16912392245),(980,66498779234051551420006532),(981,1053962173800874068),(983,11437512784544503603238),(987,762629099502027172276039229460),(990,11437512784544503603222),(991,990909029164671124),(992,1098995420825493667),(993,129756667871396),(995,1112493574183149722),(996,9408708775686597656730),(997,9408708775686597656746),(998,609131788111892360949530804372),(999,1148521271623344298),(1017,9003078578194030895252),(1020,1139548708125474840),(1035,986391134744920196),(1036,9003002018649834406093),(1037,968375087236694163),(1049,1148520721598988442),(1051,139104060211364),(1053,65289927187904619238072468),(1064,1126035161068748978),(1066,1053962173263740972),(1078,83571004678233),(1081,1053962173263806516),(1092,123155503849561),(1095,1053962173263822902),(1097,117659958976631),(1104,837758600931737658),(1107,1053962173263855674),(1115,117657945710681),(1118,1053962173263904832),(1127,1143997876692525145),(1129,8191345281055680061597),(1130,11400619292548458135574),(1132,292188910407785080480013139988),(1134,67705823328126532246773849),(1136,64683508779089959310008409),(1138,544758907139022296324505034899),(1140,684613119762669589),(1141,140203572158634),(1151,116556353445913),(1155,292180146544152111757304176665),(1157,9334894775594569318564),(1159,7859159751647963676829),(1161,3456776132010745004018079223040450416768843780),(1183,123159664599129),(1184,846844682090604492249562013718),(1185,76473561115149295128920149),(1186,554626153516774707917492453380),(1187,77078245241767559188373638),(1188,3416373),(1189,3088693),(1190,94566389588012),(1191,9335178535360133603509),(1192,1139548160517742805),(1193,864796144299327633),(1194,1130524467246309524),(1195,3416405),(1196,869295895300423853),(1197,11363716799950899027988),(1198,77077212341178725563400278),(1199,3383607),(1200,9224480056518225911955),(1201,3088695),(1202,116560313131125),(1203,3514709),(1204,309517654212945821691847933972),(1205,2535603292888878115688804153466900),(1206,1391678813230760024),(1207,1013416030708703366),(1208,93091568025196665124528169),(1209,1139539363417989148),(1210,963886882651070610),(1211,9003002018649833939091),(1212,2793781),(1213,1139540461855744188),(1214,11400484171913575448596),(1215,1053962173935091798),(1216,9076798002144061595846),(1217,3547445),(1218,15975402818378152689684),(1219,1396185707433091110),(1220,9408852908468806017184),(1221,76473782561670215822180509),(1222,869292046472691846),(1223,100065961246871),(1224,1139531116543770772),(1225,1126034061691338930),(1226,94906395879884483602112562),(1227,1139511872942612643),(1228,68727530692653),(1229,9002984002601855787156),(1230,1148557009576886460),(1231,864793393506000949),(1232,8389591105),(1233,2150158270771006118235229424582662),(1234,11474271148208413655060),(1235,1004422574141300882),(1236,2548009),(1237,76473265944723370471096468),(1238,1053944579265757355),(1239,113945538539667402288300052),(1240,139104999669933),(1241,1873563973359403096),(1242,9335106465120168443968),(1243,9002880406064584663187),(1244,9002857885867424555155),(1245,1053965472738410592),(1246,102762974703728481855021076),(1247,12544330953511867547668),(1248,68010047216041584393093256),(1249,11437373172956055093273),(1250,9003002020299303198868),(1251,9408965512753543913659),(1252,103366442524835),(1253,1135009364772757533),(1254,97318457409695),(1255,9335178535359059894460),(1256,74355727132375418508853392),(1257,1148555359906439351),(1258,11363716797201985601556),(1259,11363739315200122454036),(1260,140204712927437),(1261,10920720214357323309064),(1262,3088681),(1263,990887034234044528),(1264,1148557009576886492),(1265,1396185707433091094),(1266,9334881263146218397860),(1267,3300616468448258166928639950385675899053867012),(1268,73751411787513495148585108),(1269,9224218816401341014189),(1270,619026846056096037842839535750),(1271,116560313122933),(1272,1135012670756855861),(1273,138552693137461),(1274,9076667381809868628118),(1275,1148524020670529670),(1276,15033376833),(1277,103370942634526338850676806),(1278,7859042642662542950520),(1279,1139548158973976733),(1280,1333157302144147464),(1281,9408947465916891193494),(1282,9335178535359059812509),(1283,134702322122872),(1284,1139528917520195737),(1285,544750442592055979787869225024),(1286,1148555359034204350),(1287,1148522920890466438),(1288,9408979023552426025143),(1289,9408708773487305965718),(1290,963853891261898837),(1291,626473226744995228138121437304),(1292,102762089264516543759417349),(1293,2535603290470436162648534027829268),(1294,725165861937872960),(1295,94905362591999278646181930),(1296,103367511432038939215175702),(1297,860289793879400594),(1298,11363757331797655191572),(1299,819754649057902646),(1300,9003002020299303198916),(1301,7121267469050499432582),(1302,12885942312),(1303,139104127500408),(1304,1139548159443738805),(1305,9002880405515030405284),(1306,9408979022453853921461),(1307,869297544567750809),(1308,869299743725060230),(1309,9076897085184422854834),(1310,9224241334949502181530),(1311,11363577188362316185625),(1312,36574359871293684103659556),(1313,1032535083446714748774889324564),(1314,1135012671696379957),(1315,1855549574849921112),(1316,74356870835014338048475289),(1317,93091568025199963860738089),(1318,11363716799401008930857),(1319,3514649),(1320,139104597008557),(1321,11437512782895236112425),(1322,71334187369106840803901597),(1323,66800973817955370804969525),(1324,16912416833),(1325,299617157098781632942972485652),(1326,71636972302900499246719124),(1327,9334975845334053494932),(1328,139646433435713),(1329,84628054328766330044620820),(1330,139650862661753),(1331,1143983582705557589),(1332,84627943648301887787311124),(1333,134151425335365),(1334,7932955736791659724953),(1335,1144042962843959422),(1336,71334187369105191335133341),(1337,1004422576154566802),(1338,1139548161054310565),(1339,1135012663307706397),(1340,77078355922232001445683334),(1341,1148553160681898150),(1342,626471412212581182774183346329),(1343,11400484171913575432200),(1344,314463368523481624088825462792),(1345,1582191373794443236556237485244420),(1346,1582191373794258791633498526580740),(1347,102763233088753752615854100),(1348,9002984002600916377748),(1349,65289853454972069885542548),(1350,2454463750953219249662669778993181),(1351,65289853454974268908798100),(1352,106179065807071620372715647736749119029252),(1353,11437512780696078565398),(1354,11363716802699946532884),(1355,2352977409606350870395089460559880),(1356,5071181814282179479670321510105242),(1357,9076653868811560337447),(1358,1148549311250399352),(1359,227807566732857313112256561172),(1360,1148555360309231794),(1361,84628054247692739853574152),(1362,84628054391824420939399176),(1363,128657491853432),(1364,56830784998207272559928974162472091673),(1365,8389599272),(1366,1148522920622030982),(1367,83571273310232),(1368,8080529691580627828893),(1369,954846687443263509),(1370,17046675577),(1371,139104127500400),(1372,99517816152184),(1373,287218109226208720308769423380),(1374,9224480056517621768355),(1375,9298154428528259072029),(1376,9408708775136103604384),(1377,8154447273364238590130),(1378,1008889887535603797),(1379,999917878962176150),(1380,140204511576254),(1381,123153691910256),(1382,66527970402389),(1383,855784546460819582),(1384,139102986403966),(1385,84629234974443437727916057),(1386,51510160895823749418672850371321397252),(1387,299616551750428123834691788820),(1388,9335151500565008457848),(1389,1139541012483776624),(1390,1139548159443640477),(1391,7084279393766033498176),(1392,9002857885867424587923),(1393,9297974263098257735804),(1394,9002857885867424719011),(1395,11363577188362316300313),(1396,815240603533222008),(1397,139653010104433),(1398,1139541012483833908),(1399,102762974726248130400165907),(1400,742796666782169733297973993489),(1401,1148557009711120606),(1402,139104999932092),(1403,954852741670437013),(1404,139102986404027),(1405,73753109063630654812078228),(1406,589409938217299365422155580590344194170888),(1407,89463204114834492072730649),(1408,1391638675888308232),(1409,254443782598804386995916655380211666936254822057410576),(1410,103371385356380809277882390),(1411,1139544861915709628),(1412,139102986543292),(1413,76473819455157264199622804),(1414,93091568137790504435097629),(1415,6936804533563640979589),(1416,1139548159443697837),(1417,819754649997312054),(1418,1008905833407053868),(1419,9002880406064719110292),(1420,1139514621720789020),(1421,10920801276951391404057),(1422,6896645736652304655143969885954068),(1423,1148557007495995549),(1424,9002848878664410996797),(1425,9002880406064719110308),(1426,819754096349077556),(1427,11363577188362718978073),(1428,128657491853424),(1429,1139541013557887088),(1430,815240603533221972),(1431,139105067180144),(1432,84628054184644544429195281),(1433,1139548708125802560),(1434,1135035763589218428),(1435,1148524020133961894),(1436,11437512782895235981337),(1437,93696104735492172943843350),(1438,99516876472440),(1439,9408708775686329245856),(1440,421969742677092898114105378711087295365124),(1441,10920720216006859235363),(1442,1148552060096667826),(1443,1148555358832672951),(1444,1139548710139240645),(1445,93091568047714663261380649),(1446,869298635421351964),(1447,73751411787505796889215088),(1448,74356870875548934120857753),(1449,74355948497810650423132280),(1450,846777897163325573),(1451,402905289620160521229942052066356835172356),(1452,84628054148616846921859080),(1453,139103993299132),(1454,77076142272406910624071814),(1455,115154464377298079441371204),(1456,9224480056518225862803),(1457,102762974726247580644352020),(1458,99517815881848),(1459,6678496064539347533868),(1460,846777897163325484),(1461,1139541012483276844),(1462,28412966877252667945926681),(1463,36573474423075646063558681),(1464,887309743919513732),(1465,9076622342513851834518),(1466,11363739317399145652249),(1467,84628054184646193965113349),(1468,73751411787513493470724216),(1469,819743653069250706),(1470,626461740068109465145184551058),(1471,128654404575399),(1472,9224227824150619857043),(1473,14027366544),(1474,65289853400927223948673158),(1475,1139541012483883066),(1476,1058441031262027910),(1477,113944837495814414101848084),(1478,11400416626716331769881),(1479,77078097627279823683657872),(1480,89464679944430731848351769),(1481,2810197),(1482,2393542227302386202213211216969736),(1483,1139544860841910460),(1484,6287752498754880331020211216056324),(1485,84628386370166254490329113),(1486,76473561088140345507201172),(1487,227807566732758230071962140691),(1488,9003002018649968648388),(1489,103367511432038939215175750),(1490,104465886896278),(1491,9003002018649834405909),(1492,65288783381669163501232261),(1493,4990002658265853808806547877462162),(1494,118780098020886115820675078),(1495,841834288809837219203554377733),(1496,139105000063164),(1497,869290396399935622),(1498,140204511338671),(1499,1337635617702314072),(1500,299617157098781626345097314340),(1501,4464526444837890072605),(1502,4464508415593960349732),(1503,70730204146705234585125013),(1504,9224371956933029175443),(1505,130306759041144),(1506,777463219196379063835288641562),(1507,1148557009576493229),(1508,841837009925958029092501790740),(1509,7969822190145161576581),(1510,65288783381669163635441796),(1511,619035913036677177452637946002),(1512,1148553160010981566),(1513,139104999612589),(1514,544758907139085341769740632196),(1515,9002880403315805626516),(1516,1139548161054310493),(1517,1139515171880214682),(1518,116561924366485),(1519,1135006073687089211),(1520,9003002016999425630355),(1521,1107986675685277831),(1522,77078245480485829914345686),(1523,75566165760667020611002522),(1524,619044377583589447494807208082),(1525,9076626847213796245663),(1526,1139540461855711389),(1527,1139548161054695612),(1528,9076667381809868628134),(1529,100617327509624),(1530,15975276702193544249364),(1531,1139540462795399294),(1532,7969822186296669536388),(1534,9335178535360066453677),(1535,292188910518461041322643079188),(1537,8744815141316914987162),(1538,29319661241962540181110813),(1540,1468212514876760087),(1542,74356059205296692592320662),(1543,113944653095951862283403284),(1544,84628054184646193696653329),(1545,9002857884217955868820),(1546,990909028023566469),(1547,76473561115146546349850709),(1548,13909173820740830789657),(1549,841834288957424684241984593945),(1550,9335151500567088832669),(1551,9335106465120168362038),(1552,9002857887516893552788),(1553,1139548161054449852),(1554,139102516633757),(1555,1139541012483776675),(1556,139104999710893),(1557,2580791),(1558,139104060407869),(1559,93096623225728386392686612),(1560,408556787324172900583208198182),(1561,5071181814282216413693064733098146),(1563,9002857885317668741268),(1564,11363464594522804396052),(1565,9002835366218879410324),(1566,100067236470951),(1567,139105066909816),(1568,995363695423553564),(1569,130300450308140),(1571,105561170255969),(1572,8523808833),(1573,8523849848),(1577,8523808865),(1578,1139544861915447469),(1579,1139539363417227292),(1580,1139539363417989240),(1581,65973986369577),(1582,1391704096830160904),(1583,15827702745755375796232),(1585,9003002018649834406021),(1587,9335151503313787093036),(1588,340323245631296215656538201988285179773090),(1589,1135012669683114037),(1591,9003074078992651411620),(1592,138551350992960),(1596,619034704184649047666267979927),(1597,84628054283725385901481992),(1598,76473192162263870943240276),(1599,9372085521654668328988),(1600,9335047913369357680668),(1601,13577880060690826919984),(1602,104465954168967),(1604,8053858369),(1605,15033368641),(1608,105561237233728),(1609,1139548159443574941),(1610,138551350992993),(1611,123158188204128),(1613,138546787590241),(1614,8389591137),(1615,16912416865),(1616,13577880113467720826928),(1619,12885885025),(1620,140204712829133),(1621,116556353511508),(1622,128657491927237),(1623,70730204146705235658973346),(1624,12102005413058997420040),(1625,869290396399902854),(1627,16442687608),(1630,9408695264887715373203)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2373542,get4 s2373542 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2373542 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c825cfc0bb173d 0x2e72590c3311842 0x1dfa5cec61d08e6 0x33416e4bfb9372) (w 0x13c35e4c01855e 0x302e06e8b54980f 0x1814330865f15f5 0x139456287fa95f7)) (q (w 0x27be4b289ee9843 0x290a5cfc29f173d 0x2b0c2a34a439292 0x281261ac6711846) (w 0x171433a4a058cae 0x232435188c6988b 0x2b6462a8788989b 0x2a1e2f08a86989f))) (q (q (w 0x1ba145c28b1081 0x38c00a40198032 0x265c2f5406f81a2 0x149454345eb8c3e) (w 0x314610182de8a4b 0xc0a622c5451889 0x38c3bc4c558c7a 0x319612b8ae898c3)) (q (w 0x2092195c0330655 0x2092632c85f18ca 0xaac4854ae995d2 0x318663088269217) (w 0x1154613823904bd 0x12120b4c1690a62 0x5211cc4690992 0xb6a22ac1fb0406)))) (q (q (q (w 0xde44cb8c2785ce 0x1a646244c6d8c3e 0x209c0688c6098e7 0x281629e8a0498c3) (w 0x14a4180834b10a9 0x19bc3388c230b7e 0x44004874498eb 0x195c5028c748e8b)) (q (w 0x171442a4c758662 0x321e14c8ae698ef 0x23e2524c63f1491 0x17b42924c8d89b6) (w 0x323e31e82fa8a4b 0x326606e80cd0ef1 0x328e0d480c10245 0x1f2151c2a305dd))) (q (q (w 0xb0a652c03b022e 0x186c622429f853e 0x32d631e860a988b 0x30f2589c2a91625) (w 0x18d453d4c3d84e2 0x8c631a823094f7 0x1462501c6391405 0xac405445198c72)) (q (w 0x1bfe30d86fe8153 0x30822b9c5350ae5 0x186c5284c218ace 0x1ebe00d87ae94a3) (w 0x2f1a3dec01b0f79 0x14c460e4bc786ea 0x31be2fd8c6e983b 0x8e25a8c30916a1))))) (q (q (q (q (w 0xcf44b442398c22 0x306e30c8c1a92d3 0x1cca5ffc01b17fd 0x18cc4834733866a) (w 0x2e3e31e8b8e920f 0x160a01cc2b30071 0xde42f545838c32 0x313e1be8c4e8bd7)) (q (w 0x29020b4c37d02d1 0x6c46c4a418036 0x1b4e00d86d291b3 0x2d4a0b5c47102d5) (w 0x65c0104b538c7a 0x11e630f84788043 0x31d200cc0810031 0x13b41e7408194a2))) (q (q (w 0x285e32b8a16879f 0x17da0cbc1970bd1 0x178429245e98c66 0x10dc21c86728a4b) (w 0x17de30d8bc68bc3 0x30723e0c6210f81 0x19444ff4bc78c36 0x2d4631f8b50983b)) (q (w 0x160a01cc63d0071 0xc400c44c5898a 0xc630d80808033 0x202a040c63b079d) (w 0x214a1e7c36b06d2 0xd1c4ad458389b6 0x32e6064861918eb 0x1c0263ac0c918e9)))) (q (q (q (w 0x25d265dc0090026 0x102c2cd4975815a 0x1c8e3918ca2997f 0x2012569cad31081) (w 0xb72660c9270226 0x1dda661c0dd0406 0x2ea2662c0e901aa 0x1246034ba981be)) (q (w 0x331e6568496980f 0x1262664c02b07d9 0x1532665c40301be 0x33c4fe454d8cae) (w 0x3a406a801493fb 0x318c06983ec999b 0x318c5ea4ccf892e 0x334e072817699a3))) (q (q (w 0x2362667cccf0935 0x19846564cd5817e 0x3366330860a99af 0x336e07480d50ee5) (w 0x3376260898f0a25 0x29fe05f8a7f057d 0x18143298655198d 0x263e4c78ac6998f)) (q (w 0x337e154830714d9 0x22b2670c3f70825 0x22b2199c87b0666 0x8b450f4ce3854a) (w 0x16ac5bf42a7854e 0x339e13a868499cb 0x269a071c0e30bcd 0x1a9449945e78a1a)))))) (q (q (q (q (q (w 0x2402674c6a9134f 0x217a675c44b1746 0x12bc1404bc39786 0xa0632c865b0012) (w 0x25f2257c34910f9 0x321c2658ced81fe 0x10bc4d14cef818a 0x238c3ec8909154e)) (q (w 0x280e1898a0299e3 0x1582675c44d19d5 0x31a20cac1950a1a 0x27e44994c698026) (w 0x156c2d58c6899e7 0x1a1c3428c230ce2 0x1abc49c4c69864e 0x1abc4924cf599d2))) (q (q (w 0x33e635788ae99ef 0x24d267dc6af10f9 0x109452c4cfd99d2 0x209c29d892e99ff) (w 0x340e21289389a03 0x2834682c6b31259 0x341e4998c730cee 0x151a684c0111975)) (q (w 0x283431b8c230a0a 0x19dc50689f88a8f 0x341e1c38d0718e6 0x33fa67dccfb10f5) (w 0x33dc4914d079a0e 0x3c5f44cf79a0e 0x187c1bd8c1697d3 0x308c2d580109a0f)))) (q (q (q (w 0x2f6c1b283270bce 0x2f6c50b850d0c3e 0x22641c488af0556 0x342250bc61f070e) (w 0x308c2d58d09885a 0x2f6c1b283270a1a 0x1a125edc61f0556 0x19dc1c38687142e)) (q (w 0x16a45534a1798e6 0x308c338866f1586 0xe244578365064e 0xe1c50b86031132) (w 0x16a630f8c730cee 0x308c33785a7154d 0x27641188aa6942f 0x1acc496863917a2))) (q (q (w 0x16a649985a9070e 0x20443b086d11945 0x132c1c480ff0f26 0x342c35788969a17) (w 0x1a1c342854f17b6 0x341c2d48677070e 0x2adc3374d0b98e6 0x342e31a8d0a9a1b)) (q (w 0xb241c486b11155 0xe1c343868517b6 0x30d2164cc730cee 0xb2261ac61f06ca) (w 0xb262d48d0b0c6a 0x27e2685c5a71a11 0x187c1bd8d0f982e 0x19ba688cc730b52))))) (q (q (q (q (w 0x2ee2685cc231a16 0x872689c20703ce 0x1ae45bb804503de 0x20fc1c586d91a26) (w 0x241441188ad10ba 0x6a4141820711be 0x1fc411885d107e 0x3e4181827900fa)) (q (w 0x18ac01980f30306 0xde43438bdb0ab2 0xe1c5e886851a16 0xce30f86390552) (w 0x1bac3c180c10c19 0xcc51083c70eb6 0x132c23486870a9e 0x18e431586110cee))) (q (q (w 0xaa41c38c73159e 0x19c42828d0a8067 0xcc4fc40458d0a 0x16a41648d110d5e) (w 0xce67b8cff19f6 0x319a10ec5470ce1 0xcc4412892d0696 0xb264fc892c84f3)) (q (w 0x23da1a5c1211405 0x259c5d189bd081e 0x1c5c38f8a970eb6 0xd2c45782a50536) (w 0x1a1c2a786eb01e6 0xe1c1e188990c72 0x33fc33b8619057a 0x132c00d846918e6)))) (q (q (q (w 0xcc67b8cef018a 0x22b44b682a48697 0x153c37580f31406 0x1abc44b86390d0e) (w 0xf0c0908cef0696 0x31400d82bd070e 0x33fc33b80330c32 0x33dc265846918e6)) (q (w 0x1b1a019c3c7078a 0x2a7a019c03318e6 0x1a943b9434b8536 0xf1623b8be68717) (w 0x1afa1e3c65d1591 0x74c2a88767175a 0xdc27e81810b46 0x255c37e83170632))) (q (q (w 0x1c9c22683eb0e5a 0xbbc5b685e90e4a 0x11a425180ff0542 0xbea01bc6490996) (w 0x185401b41818766 0x241c44c40378c66 0x321c44c41d390fa 0x137c32144fd90fa)) (q (w 0x154635788228a8f 0x20946398cff1a0e 0x168e6398cff1a0e 0x322a2d4c18d0779) (w 0x1abc55b45e98b46 0x19dc56e866f0a62 0x17a467f837b18e6 0x208435888248bd3))))))) (q (q (q (q (q (q (w 0x11422d1c5a30bd2 0x168c67d45e98872 0x11dc2ad8cdc8b47 0x254c2f4857c8d7f) (w 0x24922f4ca0d0aae 0xa6c44141d383a6 0x9ec1de46eb8532 0x17a40c68af3077b)) (q (w 0x63631b8a0d0aae 0x17a644b89071245 0x14f450289e1031a 0x252c30646fd8cee) (w 0x1c9e4078825190e 0xf0c39386fd19e5 0x168c6398cff0066 0x27642df82ba8dfb))) (q (q (w 0x63435781d28ecf 0xf0c29e8a0513c2 0xaf463986770066 0x241e3578d049107) (w 0x33fc37e87271106 0x151c49946fd8b46 0x193432785248e4f 0x186400d87268a4b)) (q (w 0x168c67189490f0a 0xf12326ccff140a 0x118c5538525132a 0x15ec2be85a70986) (w 0x28342ab8aad15e6 0x14f42b386390cc6 0xf1647189090fb6 0x8bc11584fb1605)))) (q (q (q (w 0x10c429283170632 0x249423484cb16c6 0x67c0d281ad078a 0x242447182890792) (w 0x19dc331803310be 0x1cdc357856718e6 0x1b243958a4f12ce 0xa9414d87170e3e)) (q (w 0xdf44f0864d19f2 0x33fc60b853d140a 0x168c30c80c518e6 0x6b641181a58dfa) (w 0x6b4152c6af1049 0x241c67981a5834a 0xc8433841a5834a 0x6b629484770a26))) (q (q (w 0x21ec2338299153d 0xc741b285150c16 0xf162d3866f0cda 0xf140d689d90cfd) (w 0x18dc57984a3076e 0xede44b8a0d0aae 0x2ca20c6c18d13c1 0x17540c685390a52)) (q (w 0x33f433b8af3076e 0x31cc1e186370aae 0x24cc26f81a50182 0xd945ec8238876f) (w 0xa8437688ad12ae 0x21ec07f87231946 0x19dc44b85e91246 0x137c1db8893084a))))) (q (q (q (q (w 0x3040198c731266 0xa2439a43b7834a 0xda41b2885f09fa 0x19dc01981ad142e) (w 0x14a454e41ad98e6 0xf0c0d6818d0a72 0x18dc2ab8af30352 0xedc67a8677141a)) (q (w 0xedc3578c73034a 0xd945ec8b62831b 0xa8437688af12ae 0x18cc3918ca30bca) (w 0x74c49284cb01fe 0x19dc06080331132 0x33d40c686af18e6 0x2d120c6c1a5076e))) (q (q (w 0x11dc2898151056a 0x17544ec8b290a52 0x283434183bb0766 0x18e40d281590aae) (w 0x190a0d6cc730cee 0xa0c1e487370f0e 0x6a4019885d107e 0x18ac30884df034a)) (q (w 0x31cc35289df1246 0x6344998cfd035a 0x74c28a879883a7 0x24cc67e81ad1246) (w 0x6360c681a50182 0xf2439b86ef15a5 0x6940d4818d0516 0xce0c686af0066)))) (q (q (q (w 0xce01989f91916 0x63606086151791 0x6966748cb70065 0x694019861b0849) (w 0x696503887c8067 0x24ea0d6c50b0ac9 0xcc5308c730066 0xecc188403398e6)) (q (w 0x31941b08b211702 0xd3c19883c3104a 0xcdc457865d069a 0x74e49c80330242) (w 0xa2e23b855b0975 0x24e401981d3095d 0x24e401984af0c46 0xcde07f86d283a7))) (q (q (w 0xcc40d28c171915 0x31cc0e986630066 0x217c62781d2869b 0x32dc019834d068a) (w 0x9e21a6c1d30cc6 0x20941a381a51912 0x74c3318033069a 0x74e1e08590834b)) (q (w 0x9e632189631385 0x6921a6c6af1159 0x187c687434f884a 0xd3c0d280330662) (w 0xc41a7436198e6 0x27e40d240318066 0xccc01940318062 0x69435783610062)))))) (q (q (q (q (q (w 0x52e2ae814a8667 0xcc1a683350aa1 0xc60188333034a 0xc45308c731276) (w 0x33b44ad403198e6 0x69622185cc8067 0x2622199c0bf12b5 0x25f44ad433589d2)) (q (w 0xd3e2ad8742869b 0x2b6a08ac2b50229 0xda438d86710a5a 0x1974673883286c3) (w 0xe244e143b78c72 0xfa425543898542 0x5ec63d43bb87ce 0xaa418282fa82f7))) (q (q (w 0x72465985628783 0x6160c287bc878b 0x75e0eb81db05f5 0xf2623a847302ad) (w 0x144a1f3c65b0c15 0x196430543e98cb6 0x11cc29783e88957 0x13ee0fd83f0895f)) (q (w 0x127c33e83e71959 0x13ee10184fa87cf 0x13f632b865502ad 0x125a285c4e71481) (w 0x13a45d045258a6a 0x158e32b86708abb 0x9c06a81fb0ed9 0x19c429a88c28b47)))) (q (q (q (w 0x22f429f8b088bd3 0x231a326c6530caa 0x1936326864f8912 0x193446386ad0bd1) (w 0x7e41cc45e98c9e 0x34c3f7876d01ee 0x193601381e501b6 0x17a631085e91189)) (q (w 0x230c327c4e50c85 0x95463886f512a2 0x9c075800f040a 0x25243c286130036) (w 0x21a40f288c7057e 0x2c42f483310b46 0x193445c42558fde 0x20c415f871d0d9a))) (q (q (w 0xcc42d1886903ca 0x95446285e90162 0x16fc23988bc84ab 0x32a446189511542) (w 0xe1437a88c50d5a 0x36c3b681f903b6 0x9c4658255019e 0x17a42d188c70c42)) (q (w 0x95634a88c483b7 0x8f20edc8c703b6 0x76418fc31f04e6 0x2bfa1c2c8eb0462) (w 0x16422d1c84d0732 0x26d42e2849f03b6 0x186c30286531666 0x32b42df866c83b7))))) (q (q (q (q (w 0x2ecc11a839e8bd3 0xd7c098439f86ce 0x136c66387fa8263 0x2902326c61b0986) (w 0x19fe14d867d83da 0x323a0c0c6390301 0xab466846d38562 0x1bbe31d84710c16)) (q (w 0x27a232fc65f19ad 0x30c50c46fd855a 0xa8459c89128e47 0x257c59d839a8e4f) (w 0x1cde528884c8e6b 0x87a2a4c6490a91 0xa34112478783da 0x224e3008d089107))) (q (q (w 0x441f683f1092d 0x241e21680130012 0x3352489c0ff17fd 0x1bac160495181fe) (w 0x4ac04f8b7a92c7 0x3f4019880092fb 0x3fc5fa40338d42 0x1f8c306881f0f1e)) (q (w 0x2f32019c03306aa 0x51454849899796 0x192c18c8a1f0286 0x100c10187c2932b) (w 0xea40858c0c937b 0x27a61d48cde93b3 0xa1c163871104a1 0x1434539471183da)))) (q (q (q (w 0x79c0f787809407 0x1a40a6876c83df 0xd9c12b817702e2 0x29144f8825715be) (w 0x2d605a829e940b 0x12aa14fc62115f5 0x74c1f844ab8c6a 0x279a503c62108ea)) (q (w 0xe7c0b949e793b6 0x1a4669439f86ce 0x11cc2488a06942f 0x8e629182388923) (w 0x2832021c0430039 0x48a503c3a30cba 0x3042091c0fb0342 0x51404e4a19834e))) (q (q (w 0x294c36286bb013b 0xa1c3a64a2192be 0x2a461c382ee94e7 0x29fa4c5c61d1315) (w 0x126a53fc4e300a2 0xb0254bc47109d6 0xe8254ec29b067a 0x2b4e1f083db0522)) (q (w 0x2c4256fc35f15f1 0xdd45fe4af986ea 0xe74158832695f7 0x2c0e189830f15ff) (w 0x15c2590c0830829 0x27ac6594b339966 0x2cee1ba86570ae2 0x1b9a508c6391421)))))))) (q (q (q (q (q (q (q (w 0xca2373c3550a46 0x2d8e00782b70bce 0xc9c19282b90bcd 0x1a143438b6304ea) (w 0x136c3214b6d8cba 0x2e0626d8bbc96f7 0x1ed25d6c0a11405 0x31cc3b64bc98c7a)) (q (w 0x1f845e48303073a 0x2c3ac82b10a32 0xf400680030076 0x1ed403c807700e2) (w 0x1e635087d680e3 0xc589830517c5 0x1e43ed47598f6a 0x1fcc2164bc98fbe))) (q (q (w 0x2f442d380eb0c12 0x278460e89d3159e 0x2c3a986f50752 0x14d430e800d0006) (w 0x2b3e34a87d693a7 0x2f243da830913a6 0x2b3c3f049d38eb2 0x274c17c83a90fc3)) (q (w 0x274e3da803d0076 0x2f363b686af0fad 0x34001800b13a6 0x2f6635687d693a7) (w 0x2c4e98bdb8efe 0x274e3ed800d0006 0xc24470833b1519 0x28343af801b0536)))) (q (q (q (w 0xea44a187b3190a 0x184435787bb0eb2 0x2f2403887b50fb6 0x2c3a989d30f22) (w 0x1db2038c00d0006 0xc0c3ed83a90d5e 0x2c3a980710bfa 0xf400680030076)) (q (w 0x1a543ed403b8f6a 0x1f6a01dc7d70076 0x2f2401d86f5159e 0x1dfc5ec87da8077) (w 0x34001800b0076 0x1c62668a408077 0xee3da863d0075 0x15a63c980ff0ad1))) (q (q (w 0x271a3acc58d05bd 0x179a3dac6570c6e 0x1d4a470c7c9183a 0x10ec228494394f6) (w 0x271e18783da8877 0x2f3203cc0790fbd 0x34001800b06ee 0x1a5456847df80f2)) (q (w 0x1f7e03c87d70fbe 0x2f6c3ef853d00f1 0x1f7e00680030016 0xb8c31a8bd10ecd) (w 0xec33889e106be 0x1eec51886ad0fa6 0x274e32887d70d5e 0x1ab43e982e30ecd))))) (q (q (q (q (w 0x27841af803b1462 0x1abc3dd86510ce2 0x3c43d247678fae 0x15544ae874312a2) (w 0x343ef875f0076 0x1ecc30980030016 0x10e4340857c8077 0xf3401d842d0ece)) (q (w 0x5444e983870796 0x19c44f0833106be 0x1f4c3ef80770016 0x1abc3dd8a310d5a) (w 0x1f8430d86510fae 0x1de30f8a348077 0x2f6c29485390859 0x34001800b0076))) (q (q (w 0x3c630f894e8077 0xf43eb86951285 0x2c001803b007e 0xd643e44003801a) (w 0xc03c400b8556 0x17d450d40038fb6 0x2a1c332400d8bde 0x1b244b3879b0077)) (q (w 0xd5400682c70e3e 0x3629186150192 0x23743c8861d0a49 0xfb41f884c309be) (w 0x19ea01ec0030eee 0x1d8c26085cf0a9e 0x270c10380f30b36 0x257c3d0898713c6)))) (q (q (q (w 0xe4415083f107de 0x256a01fc0030c96 0x147a03cc0bf06aa 0x18fc25e811309da) (w 0x2fc246876e879b 0x10b600184290162 0xc43c88c250ebd 0x1ac42b9448d8eda)) (q (w 0x564075876f097b 0x1e440908429091a 0x1236001876d0062 0x1234450896d1529) (w 0x1db40188791085a 0x6c090803d0cc6 0x2dd2216c7690c26 0x19c41bb875f12da))) (q (q (w 0x194401e842d0c26 0x1da400d81211142 0x3fc4d2442d8ee6 0x18dc3b887630712) (w 0xb44338448d8c72 0x1d7c0d4848d1976 0x1dbc26180b1165a 0x1db4018879117aa)) (q (w 0x109c214842d1462 0x228432883f1083e 0x1a943bc41a98006 0x107c21388a7184a) (w 0xc43c880030852 0xd942b1442d8eee 0x1a943bc8573091b 0x2a9c21680eb0c4a)))))) (q (q (q (q (q (w 0x107c2138429114e 0x1ddc01887910ace 0x12f43c8442d8006 0x12f600184290062) (w 0xc43c8861d0ede 0x1ac43bf451f8006 0x12f40d4442d885a 0x4843a9842d062a)) (q (w 0x147c01887910c3a 0xe2c3bc8aa70d32 0xc20f84270852 0xe2e34e80148353) (w 0x1dc458986390e01 0xfc523442d8006 0x1dc41858777007a 0xdc43148b2305b2))) (q (q (w 0x17fc303838b0eda 0xa6c0f6850a807b 0x2cbc339403f8672 0x12f61bb854313fe) (w 0x20fa285c61d1615 0x279c092451f949a 0x1c2c3688b3100a2 0x17be1a88c388a4b)) (q (w 0x15722a3c6110a8d 0x26522aec61d0a6a 0x9c45994681867e 0x6041ea87cf16fe) (w 0x60600182b10612 0x2ecc59480ef14b9 0x156c5da866904ea 0x31a43428b6d11c2)))) (q (q (q (w 0x18e41e08bf10f6a 0x146405381810e96 0x1f3c15883d516fe 0x29e001865d147a) (w 0x29c077c6a31269 0x1d2c4998a071256 0xac41ea8b7f0a32 0x60432e8a3d0f9e)) (q (w 0xc4b78ac0814f 0x19744f58acb0303 0x1f3c05382531266 0x14345b54271918a) (w 0x91413889351422 0x19744628a3d014e 0x246450a800c814f 0x182c4958621140e))) (q (q (w 0x20fc49981ed0d46 0x19742d780ad13b2 0x21ec42e86390562 0xd6c1af893506b2) (w 0x1a1a006c35d1046 0x18e432e800d0bce 0x281c08d400d86ba 0x1a8c0cc800f1256)) (q (w 0xc244998687076e 0x20cc5bf8bf10a32 0xd6c31c865d001a 0x300a0ccc35f126a) (w 0xac40538199001a 0x68439a400d918a 0x256c0198717034e 0x2fc4a880ff09a6))))) (q (q (q (q (w 0x185c14c801b0242 0x13242348a9e8067 0x1602053c0c90a46 0x13bc0d285cd0872) (w 0x1a1449585a70396 0x248c01986a31002 0x197433c89050faa 0xd74411835b0662)) (q (w 0x225c31a835f126a 0xd6443d83a3001a 0x2b2a019c8c5115a 0x24d40198199940e) (w 0x24cc46288ad06be 0x29c0cc89228067 0xcc48c8933014f 0x21ec49a88230532))) (q (q (w 0xcc41ac835f06ba 0x23141d1800d112e 0x156c56d4033915a 0xe8c31b87b516da) (w 0x9c626486428333 0x29c49a81991246 0x18b458689490f0a 0x29e0ac82990c22)) (q (w 0x29c1aa83511885 0x23141d1800d112e 0x110c2988b28814f 0x6661d1877515be) (w 0x5dc2c08133061d 0xf6c2e684470872 0x1a8c49581c50eea 0xede49a82bd0746)))) (q (q (q (w 0x263456581c51581 0x54034839f0292 0x24d412e83b7083a 0x29c4118cbd0332) (w 0x23141d1800d0cba 0x24d2053c0031232 0x8d40c041499596 0x188c550418184a6)) (q (w 0x19740a48a0712ea 0x2ca2005c2ab0016 0x2c51884431586 0x29c43d82ab07aa) (w 0x2e46283a30cba 0x29e22185051651 0x2b2a005c00b1265 0x158c13a89350302))) (q (q (w 0x1a1405385fd056e 0x1dd432e87c70652 0x188455040a78746 0xc8c32e819508e2) (w 0x23140058933014e 0x7644878b628293 0xf74134823f061e 0x604277857507b6)) (q (w 0xc8c3ba865d0292 0x340058933014e 0x271a0a4c8c50746 0x179c073816101b6) (w 0x10fc0a488e50932 0x1dd42868b290886 0x340058933014e 0x197456488c50746))))))) (q (q (q (q (q (q (w 0x2ca2006c8c50746 0x179c28680e50fe6 0xadc15c8687002a 0xc942fe86030c12) (w 0x19743ba800d0f96 0x2e00588c50746 0xe82006c00300f9 0xc4f6407d8006)) (q (w 0x5260018746814f 0x283a0b0c00313ed 0xc55641818006 0x6660018a38832b) (w 0x107a0ecc0030ae1 0xc1f842538006 0xe7e00184288647 0xfb21d0c003084d))) (q (q (w 0xc3d443b78006 0xfc6001898c87db 0x1b0a20ec003102d 0xc5c2441f8006) (w 0x10a60018a2a884f 0x2e2221fc00316b9 0xc5b845058006 0x62600181888a1b)) (q (w 0x5b228cc003128d 0xc659416d8006 0x15d60018a788ae3 0x8ea23cc00308f1) (w 0xc667423b8006 0x19a60018cc88bcf 0x13ea34ec0030ddd 0xc1e244fb8006)))) (q (q (q (w 0x12460018490878b 0x2cea361c00315a5 0xcc00540038006 0x2ad4499400b915a) (w 0x14b45944033926a 0xcc30e85630a7e 0x1c0655a89348ddf 0x1bbe377842b156d)) (q (w 0x1cd615b82b90029 0x29f23a3c4711325 0x1bbc456475f8616 0x95c5e746ef8016) (w 0xca3b3c00f046e 0x52005c00b0dde 0x32019c0dd136e 0xf6c135818b0126))) (q (q (w 0x117e026845e8ddf 0x26ea07cc0f90249 0x26c45f68bc70ca6 0xcec42d88210b8e) (w 0xb1a3b4c3310672 0x43c17c476f8676 0x1dc6143878685f3 0x26ea3c3c6951259)) (q (w 0x287452f86b70462 0x275c05880c91042 0xe8c1af825b112a 0x1da4160425b8786) (w 0x260c12d88ab0536 0x186c5f7425b8c26 0x186c2df89e08d6f 0x1e3c39786428ed3))))) (q (q (q (q (w 0x24bc3c3893104b6 0x1ffc48b86130036 0x17dc575425b925a 0x96c2fbc1ed10b6) (w 0x20f4495892d125e 0x626134818884b7 0x2084198839d1561 0x29342f782bf1156)) (q (w 0x171442d89bb03da 0x1cbe30985c70b7e 0x260c3c28c2f1485 0x17dc49747878f1e) (w 0x1cba2fbc83d125a 0x17dc1628787052e 0x24ac2a3878f1306 0x314309801b125e))) (q (q (w 0x24b412d891709be 0x252c4ea472f907a 0x184c00d85f70a8e 0x24b412d8917018a) (w 0x96e495872f112a 0x96e12d8c971259 0xb022fbcc251041 0x2baa397c29b0676)) (q (w 0x187449585c7133a 0x182a3c3c92d06ea 0x2a0a3d2c63d0566 0x1ea60948125034e) (w 0x171c41b8b4915f1 0x24bc3c3825a8f67 0x282a3c3c2c91186 0x19d4410844701b6)))) (q (q (q (w 0x1ed630e833106a2 0x2baa3ddc2a70d01 0xd442fb47c98462 0x17de52689711156) (w 0x1f2e2df8ca91375 0x2f9434184b50279 0x1f242ea8a7b0796 0x1f2c337866d0ae6)) (q (w 0x10431a8bb50ae2 0x81c49886f50986 0x1dc434a8643044e 0x1b340f6861d050e) (w 0x20f44a487850e3a 0x216c00d892d0c26 0x1e1c461892b027b 0x12d6497825b0592))) (q (q (w 0x262c3da85bf1375 0xd4432b88210a86 0x29344b888ab0662 0x184c44a8299096a) (w 0x96c164883d125a 0x12d63c3885b125e 0x15ca3dac39d0da5 0xe74098856307aa)) (q (w 0x17dc455829706be 0x184c09e861d149a 0x230c496883d10b6 0x24bc12d84b51256) (w 0x190a09ec7870592 0x222414383d59832 0x6c3ff892b11e6 0x20f40f6892d0c26)))))) (q (q (q (q (q (w 0x4f63c3885b027a 0x1ffc479888907a9 0x7b4309801b07ab 0x1a1a25ac85b050e) (w 0x156c1a786371446 0x2904261893f12ee 0x27fc19888ab0536 0x12d4575867115be)) (q (w 0x14b432a88c30c3a 0xd3e495885b03da 0x20f225ac50d0c15 0x1e1c09e892d069e) (w 0x4f6497825b0592 0x2fea12dc3870439 0x4f443c861f01ba 0x26bc32140dd925e))) (q (q (w 0xaa466142c98c22 0x16fc2b9434f860e 0x187c2fbc6710cde 0x27e4461878786e2) (w 0x1f2609e8879125e 0x19544dd85731611 0x27e446183710ca6 0x1f2409e8879125e)) (q (w 0x230c1b886728ae7 0x24bc09e887913f2 0x28c23e4c92f0b8a 0x3745aa47cb8caa) (w 0xc2c4db89c90efe 0x4f443c83710c3e 0x1f2c4dd40dd925e 0x27e4461837116b6)))) (q (q (q (w 0x1f24497813d10f2 0x27e406e88c28f93 0x2d0412d893081bb 0x257c3688b3115aa) (w 0x18b42a387830f1e 0x248414b86071156 0x1e644f2890b112a 0x30400b81fd16fa)) (q (w 0x265c2f5877f02b2 0xdc430f88db1206 0x4f443c89f91186 0x2b143e48515125e) (w 0x3743ff8573122e 0x19dc10e425b907a 0x230c1b8861f1262 0x24bc09e887913f2))) (q (q (w 0x30d210ec573122e 0x2b5445582ab0cae 0x24845cc8387043a 0x3043cc8b31090a) (w 0x24bc46d89031042 0x2b143e485150c22 0x1e3c368878312be 0x18b42a3878512ae)) (q (w 0x4f443c8305112a 0x15cc48b89f91186 0x5c41e80dd0ffe 0x26ec3038afa8bd7) (w 0x17ac2a2853101c6 0x27e446183710c3e 0x1f24497813d10f2 0x5a407640e390b6))))) (q (q (q (q (w 0x187c071877f0dfa 0x21e44fc88c306e2 0x1f242b9892f027a 0x189c42d825b01ba) (w 0x38e42d813d10f2 0x5a609e8b1510f1 0x151c3c289571639 0xb7c44a80b10c5a)) (q (w 0x38c15781691646 0x230c1b8861f10b6 0x24bc09e887913f2 0x245c56287c90a2a) (w 0x38e06e87ff0ae6 0x98c1c386571865 0x28844a28b991156 0x48c5a1874d090a))) (q (q (w 0x1b4438589571662 0x1e0c3c7878512be 0x236c481862d0a8e 0x30412286110fa2) (w 0x81c3148bb882d3 0x15d440d81e51262 0x5a444a83051646 0x108c06087991242)) (q (w 0x230c1b8861f1042 0x1454308892f13f2 0x15cc48b8ac50f92 0x38c14380dd0ffe) (w 0xabc04d800f107a 0xf520b4c13d10f2 0xb7c44a81e50c5a 0x5a457080d1060a)))) (q (q (q (w 0x230c1b8861f055e 0x24bc09e887913f2 0x3742b989170c22 0x5a641e80e3050e) (w 0x230c2df807715d5 0x26ec09e887913f2 0x1f2449785450a62 0xe1c1cb821c84b7)) (q (w 0x2bbc2428b990d72 0x255c5988b430e9a 0x1e144af86d10e16 0x24842a387830f1e) (w 0x30444a87990c5a 0x5a412d882116fa 0x1ffc56280e3050e 0x240c3e4851501ba))) (q (q (w 0x21e449787d111b6 0x27e4461883d027a 0x24ac2b989170c22 0x38e4d489e281bb) (w 0x127206ec0dd1259 0x43c4c4413d8cd2 0x3242918a9e82d3 0x96e5a28cac843b)) (q (w 0x10a2131c0cf0939 0xa842a44397838e 0x108e10881e287ab 0x1526154830505b9) (w 0x255c1ab85230075 0x1a8449645738f2e 0x189e1858b0e8bd7 0x3aa06ec5eb01b9))))))))) (q (q (q (q (q (q (q (q (w 0x29022f5c00f000e 0x37449546698536 0x142e329850a81bb 0x13f4006809302e5) (w 0x194c65681da8127 0x170c0b341db8caa 0x179a0b3cc230ce2 0x243211dc2570476)) (q (w 0x14d419a44fd8d1e 0x1ae63838770866b 0x1c1e38e86e10bb9 0x190a39ec73d07f5) (w 0x139c02884150db6 0x1dfe34a89048e9b 0x44c56385571222 0x1dfc48447c988e2))) (q (q (w 0x1944350890c8f9f 0x1ef41c38a0d120a 0x24442ab8ac701e6 0x11c43e4888d0f9e) (w 0x136c06e890111fa 0x190c26184e1099e 0x1d04371895f0f1a 0x2424309874d0fee)) (q (w 0x1d0600d84490896 0x22ec48681cb0669 0x240448286af0d42 0x242419ac77f1222) (w 0x37419a88fc8eff 0x1fdc27084cf09b6 0x112c48486130e9a 0x125a19ac01b0892)))) (q (q (q (w 0x157429a890113f6 0x1874226844b09de 0x1f2635689048abb 0x270445d47d19212) (w 0x290416283490162 0x6c321878f1306 0x1cf2162c9090c26 0x11bc07982c503d2)) (q (w 0x129c256890d0bea 0x374277877f0aba 0x1134225847f0fa2 0xfcc46884190f8a) (w 0x6c32187830eb6 0x2412162c9090c26 0x17ec2c885af0bba 0x22321a4c44f0892))) (q (q (w 0x2b1c07981131526 0x79410d82170692 0x85e2ab84ed0036 0x229450384251175) (w 0x13f44888217153a 0x85e4848613121a 0x3cc08987bd1119 0x2bcc1c3827b0102)) (q (w 0x244433b8557141a 0x85c48286950c76 0x1f2406e40819212 0xb1447e8ceb0102) (w 0x257c3ad89830dc2 0x1e0c3c7878b07e6 0x190c20880410092 0x1fdc3a08335082a))))) (q (q (q (q (w 0x112c224801b0e9a 0x1042040c9090c26 0x20441a42178db6 0x4400484528103) (w 0x71406e421b8026 0xb1629a80dc838b 0x37219ac4ef01b9 0x14f406e43498ada)) (q (w 0x70e0e180dc8823 0x3720dfc1bf01b9 0x14e406e44198a6e 0x112e29d80dc8893) (w 0x372226c53301b9 0x155406e444f8aae 0x129e2ac80dc88a7 0x372231c46301b9))) (q (q (w 0x13a406e44ad89da 0x72e0e580dc89d3 0x372276c52701b9 0x14ac06e44ef8a52) (w 0x149e2a980dc89fb 0x3720ddc1bb01b9 0x6d406e41b98372 0x7360e680dc836b)) (q (w 0x3720e4c1c901b9 0x15dc06e45298b02 0x14ce2bd80dc8a57 0x37229ac57d01b9) (w 0x15fc06e45378af2 0x14e62b3856081bb 0x13c227ac56709e9 0xb1464044f18ace)))) (q (q (q (w 0xf1603a83c48a77 0x117a29ec6171539 0xd5410e445f89c6 0x138e19f87ba843b) (w 0x19c461184ef0435 0x19bc2df89050d5a 0x187c3e789110ca2 0x2424476808110e2)) (q (w 0x242435789048437 0x21c410d83711176 0x19ca040c8ed0102 0x254295421b8892) (w 0x1a8448440958a66 0x2064828081121a 0x96a2a9c1cb0271 0x208a12dc4710956))) (q (q (w 0x128605880c10942 0x255c2b98a6b0905 0xc442644ab8a46 0x144430545558fce) (w 0x142451d450f8a1e 0x21450082fe8a13 0x12c092812901e6 0xfc2042c70b0da2)) (q (w 0x4a61ed83e1074e 0x83436f8ce110a5 0x3045c585468a23 0x15660098cae8aaf) (w 0xa1c0f68b8d0bdd 0x23dc34a88f48abb 0x1a5451745618dea 0x1a5c49945679656)))))) (q (q (q (q (q (w 0x15de34d86f48adb 0x19cc01383750409 0x2efc2f585c50f86 0x181430d82c5093e) (w 0x15e63298655195a 0x331a2b6c5770ad9 0x186c1628579066a 0x1bd40ac856d0aef)) (q (w 0x12f4411456d857a 0x1bd434d8576897b 0xafa25ec2bd097a 0x19ca2bcc287171a) (w 0xddc32989730b12 0xfc3fc457b897a 0x2e1c517874f10aa 0x15ec2c887b30b8a))) (q (q (w 0x127c2b084bd01b6 0x195c302861b12e6 0x15b43298655195a 0x2429f849e897b) (w 0x19543298605004e 0xb1434b8c588adb 0x12f443983710ce6 0x44009838b0eda)) (q (w 0x32b42b685890dea 0xe2e30d86530caa 0x21f462484bd118d 0x1a5c2bb44bd8dea) (w 0xb5425e86f506ee 0x18141c5853f093e 0x186c3298655195a 0x15b434c81da8adb)))) (q (q (q (w 0x127c37a82d5097a 0x32b4302838b0a7e 0x19cc30d86530caa 0x76e2c4838b0a7e) (w 0x32b40ed85670b21 0x1bd432a86530c36 0x229c308803c83b7 0x1eac00880130012)) (q (w 0x195432986570c36 0x221201ec1db0dea 0xf14095839113a2 0x12b41178529062e) (w 0x1cac36088c10f02 0x17d4234846b08da 0x190c16487830f0a 0x22d444f848b09b6))) (q (q (w 0x2c6445c884d0f72 0x2c4314861118e6 0x4ae04083710662 0x4ac1c5c699117d) (w 0x27941b8837b01da 0x19142ff860705b2 0x19ca095c6510cae 0x73c09583c585a6)) (q (w 0xa41f9842f076e 0x17142c88435087a 0x186c37a81db007a 0x138c1c9832a8257) (w 0x2cc4092852502f2 0x1cac36886c114c6 0x1e3c3c285f508d2 0x1442a382c90f06))))) (q (q (q (q (w 0x22d444f87ef09b6 0x31cc58c88b90f72 0x27941b8838b0aaa 0x26c06683c505b2) (w 0x76c32b86070256 0x10f41f986f50c52 0x186c01e85c50b22 0x1bd2066c0810162)) (q (w 0xb641b880cd145a 0x10f41e286070c36 0xf430d85c50b22 0x1bd434c8254819b) (w 0x164421e89ab06e2 0x186c066803d0b8a 0x33663986f4807b 0x9a4121800f0125))) (q (q (w 0x267c130825f052a 0x24e32986570662 0x29c40ba818902ed 0x324409837d14aa) (w 0x213404982c30162 0x190c3c78983149a 0x164421e88b909b6 0x227c2e284410536)) (q (w 0x22f44188869117e 0x194c32b861b019a 0x259437a86290caa 0x19ca049c1db007a) (w 0x164421e809306ea 0x2732095c61b0b8a 0x165c1e6417580f6 0x2b9c3f141899492)))) (q (q (q (w 0x32440841cf903a 0x25ec2c842439152 0x186c130c5c504bf 0x78c057825284d3) (w 0xc5c10381410452 0xe444c380f30632 0xa56395895f13c6 0xf340d684f10a69)) (q (w 0xbfc09c83a70b2e 0x17fc302860705fa 0x1d412041398612 0x4fc108805503c6) (w 0x6b41db853509e2 0x4e408781130216 0x224202ac6070612 0x14a209cc80f0192))) (q (q (w 0x1e0c32186970986 0x181c02a8139052a 0x10d431486450c0a 0x15612180b1087a) (w 0x15602a86970395 0x2acc306894b039d 0x195c134837700aa 0x1bd432886550ca6)) (q (w 0x24c0ed803d12ca 0x186c2e285910802 0x2fb412140558256 0x76c32b80550536) (w 0xb2202ac5c50126 0xa6c45488a309b6 0x19343fa412b8bea 0x130c47f85290396))))))) (q (q (q (q (q (q (w 0x252434b87850c86 0x195c02a812b0586 0xf44b286f50c52 0x10d41f9809303b6) (w 0x186c2e28591087a 0x164434a8b2a80ab 0x440098009076e 0x1954329861b00aa)) (q (w 0x171c42a40558dea 0x229c1db83390b22 0x186c00880130012 0x98432a86530cae) (w 0x15630d80550662 0x154049c69510f5 0x2c8a01ec6f5007a 0x3124463405586e2))) (q (q (w 0x4e601e86f50257 0xdc4517825f187d 0xf432a861b0272 0x7209cc03d10fa) (w 0x8bc3c0805d0092 0xc5c1538147028a 0x1c5c38e872b178a 0x217c06481ed058e)) (q (w 0xa6c1bb8375104a 0x312446387d911c6 0x22bc32286730102 0x210437a891b0cae) (w 0x4e415e81db13de 0x23dc21e83f3085e 0x186c32a8a2f0b22 0x10f4616803d187e)))) (q (q (q (w 0x186c32a8a2f0b22 0x2d4a00ec03d187e 0x73e60681ad8216 0x217c2ae88030612) (w 0x19cc41283750192 0x17fc303893317da 0x231c0ed891b0272 0x100421e88411892)) (q (w 0x1954517859111ee 0x22641c38c3f0c36 0x195c457801d0722 0x3da00ec03d0dea) (w 0x4e6143803d8e0a 0x246212fc5890039 0x76c37a82618d2a 0x1b5a134c1db1236))) (q (q (w 0x1e0411785d10b66 0x138c2f285f309f2 0x1cac4ab86c1054e 0x88438187050e16) (w 0x81c499807f050e 0xbfc19f83870332 0x2c404f8ae905fa 0x17fc3038305162e)) (q (w 0x26c3ec88e30c8a 0x26dc401805109ba 0x138a14ac0811082 0x2c45748b310d82) (w 0x1c1426e87d911c6 0x1c2452787030e56 0x2fb441242ff8102 0x2bc0a08bc50657))))) (q (q (q (q (w 0x1cac17780f305fe 0x1814303870312be 0xa843188c3f0c8a 0x200c32b88af0722) (w 0x89a057c371136e 0xa5444c80af18b6 0x26dc217880300a2 0x2cf461f884110be)) (q (w 0x1bd432b861b115e 0x7fc0fd825f03ca 0x15841348371003a 0x2a1436f8ce0815f) (w 0xbbc40080ff01f6 0x237c4af86e3136e 0x88c3c1878d08aa 0x79415083910c86))) (q (q (w 0x20426d86110c52 0x17fc30386f281f7 0x11541b88897052b 0x79430d8223040e) (w 0x1bd430d80fb003a 0x9fc1438371003a 0x26dc51340fb850a 0xcc400427f8fd6)) (q (w 0x257c4c3827f162e 0x14410c86430f06 0xdc400e81fb0c36 0x3ea10cc6f50c52) (w 0x18a41438219176e 0x3ee26d86110dea 0x94c10cc6951651 0x151a13fc1fb0406)))) (q (q (q (w 0x1a5440080f713ba 0x186c07d827f136e 0x740f286550ca6 0x2bc37a862906e2) (w 0x1af207dc2690ac2 0x270c42e828d0a22 0x212415083911672 0x3dc1118207052a)) (q (w 0x1e344af870b0dc6 0x1442a387830f1e 0x1d2404d89b70fce 0x79430d80fb109e) (w 0x740ff81fb0406 0x136c37a862906e2 0x2041348561015e 0x3ec34a88ac81f7))) (q (q (w 0x3ee37a80af0cae 0x3ec111c695107d 0x10a057c6f5015e 0x33c43c0805b07ee) (w 0x50c0a3822b045e 0x238c18c8317054e 0x812021c0810fb2 0x1bd207dc005001e)) (q (w 0x90a134c8410446 0x90e16082bf0536 0x1a5448c8b7b11e9 0x195c12189490f0a) (w 0xcc400e81e503b6 0x90e37a862906ee 0x90e12180930de9 0x9fe53683a70799)))))) (q (q (q (q (q (w 0x2bc0ed89ef0485 0x14a425685648487 0xa1603984630a6a 0xa1426281891249) (w 0xc242148073038e 0x200c2ae89328313 0x181430388f70312 0x9a42ac86670ca2)) (q (w 0xdd442f86530caa 0x324163871f12ce 0xcc41bb88251236 0x22bc14d801d03ca) (w 0x27bc121887d0cae 0x10a0c4c1db015e 0xe4418c88f7028a 0x1c7439581891132))) (q (q (w 0xa6c06482c70e2e 0x246c42f887d104a 0x15642178243115e 0x1914198837706ea) (w 0x1bd432a86530cae 0x2bc4f7801d03ca 0xfdc372404383b6 0x2e6c241820b0286)) (q (w 0x293c4b389870632 0x23645cf895f0e56 0x147460287170e3e 0x135419d872f0192) (w 0x226447b832b0722 0x22bc48d88e30fb2 0x191434b86eb0436 0x740f286f50cae)))) (q (q (q (w 0x9a40ed80af13de 0x62612f80430436 0x624121c69710f9 0x2bc12f86f50436) (w 0x86461f41898086 0x195432981890433 0x194c10c41898dea 0x86a10cc6f50caa)) (q (w 0x1e2403342858d2e 0x200c4128429037a 0x181c05880c50192 0x165c13f40678ca6) (w 0x200c49283091492 0x293c4b38b9b098a 0x209419d82c70e3e 0x23dc14d806717da))) (q (q (w 0x181c14288af1236 0x194432a86570c0a 0x27bc00e81e50dea 0x62413481db015e) (w 0x97c10c80430436 0x1bd410c821b0486 0x7602180af04be 0x57a021c8e91235)) (q (w 0x20436240678102 0x57e0408a84815f 0x1d420c4c0810db1 0x20420d41db8102) (w 0x86e04089a28433 0x1be2121c0811681 0x2041c6425f8102 0x9fe04083e484d3))))) (q (q (q (q (w 0x1af2142c0810735 0x20400c42958102 0xb1e0408c068033 0x7ba17fc0810f01) (w 0x20434041ef8102 0xe2e04087268657 0x1ea21c6c0810a49 0x20427143938102)) (q (w 0xe6e0858b728103 0x7437a8255118d 0x1cdc3db401d819a 0x1212066c8130bde) (w 0x1bf212ac469098e 0x194451843c581c2 0x2f3c03d8456879b 0xaa465a43e582a6))) (q (q (w 0x106e1b78ae08803 0x5a222bc0bf0ab9 0x13bc3d5416980e6 0xf640e6807c8917) (w 0x1a1a03ec35b0d86 0x25aa25ec637089e 0x18f41cd44c58c92 0x19c4611848a8737)) (q (w 0x1bd45e9448b8ca2 0x6ec0e6800c89c7 0x14462fc82de8377 0x149648c86a11235) (w 0xbfa2aac01d0cdd 0x19b20a2c145028e 0x10dc06e455d8892 0x11243d545618a66)))) (q (q (q (w 0xd94337456589de 0x1e422b3c623003a 0x272431189b91816 0x15de655891a8adb) (w 0x15ee48c86951235 0x122a2aec5c50ab9 0x22fc1b880770b7e 0x247c292891d0d5e)) (q (w 0x246c48c86230af6 0xc2c2b6448b8aee 0x15de0e1800c8a4b 0x15ee34385a90a69) (w 0x19b22bec6af1231 0x1522bfc61d058a 0x1c842a340558c3e 0xd5400d852309be))) (q (q (w 0x14c436e4581817e 0x12e02588828ba3 0x19ba2f2c01b1525 0x320b3c6f502ce) (w 0x68414a40998132 0xe4c0af80b3024e 0xabc00f415f8416 0xd340418284803f)) (q (w 0x1c7c5278123024a 0xb9413380bf12b6 0x35407482528107 0x8bc115821a8247) (w 0xaac3af85248457 0x4c1f242e586be 0x40c25443938022 0xb144bb43e588de)))))))) (q (q (q (q (q (q (q (w 0x16fc180446f866a 0x308c337867109de 0x17ae30e86708a4b 0x5422f9c6570a76) (w 0xcd423785330372 0xe2422987431002 0xd8433688ad16d6 0x217458f861d058a)) (q (w 0xe2413889188713 0x1a6421286f5126e 0x257c309862d0d62 0x9c64a487850e2e) (w 0x112427785d51651 0x18dc227868313be 0x1a9421286f5126e 0x248c42e86990d62))) (q (q (w 0xd1c199427184e2 0x1bd45648936868f 0x2c7c41143898d32 0xd1e01883471232) (w 0x2a5455b80b11389 0xd8416288ad0cda 0x1a0a1b0c3350c3a 0xf0c31a8389077a)) (q (w 0x1a6449b84250dea 0x114c0a588d3077b 0x19c433985fb156e 0x31d4411837d0822) (w 0xd1c40083611232 0x1ac421286f5126e 0x217430982e30d32 0x114c299427184e2)))) (q (q (q (w 0x9c4309851e868f 0x130c321878f1306 0xc541bf81bf0a66 0x184c15e83c30c5a) (w 0x24dc2298271048a 0x1bd435884ef0ce2 0x9c6212861b0d32 0x25449181810979)) (q (w 0x1e1432184c30992 0xdac4118c751292 0x184c3168271115a 0x24dc22980311002) (w 0x1bd435884ef0ce2 0x9c6212861b0d32 0x1ac422983890849 0x225a1b0c699126e))) (q (q (w 0x24dc1b083b304e2 0x114429542718d32 0xc841b04389866a 0x114c13889190e86) (w 0x1ac42778671126e 0x109430d86990dea 0x26445c1853484e3 0x114c257816502c6)) (q (w 0x114429a436189de 0xc440081bf095f 0x114c21083611232 0x19f441f436189de) (w 0xa6c1b080950986 0xcc413888ad06fe 0x13bc4ef867110ba 0x1ac41e182bd08a6))))) (q (q (q (q (w 0x1a6449b86f50d4a 0x1d52138c4250c36 0x184c00d88f509b6 0x184c56b43619232) (w 0x208c06483608a3f 0xb1420883311232 0x2adc336866f0a2a 0x1bd4358861b04e2)) (q (w 0x2ca2138c699084a 0x16a21b0c44909de 0x1a1c0ca818104f6 0x18742fb41818d06) (w 0x9ee122837e832b 0xc8a1bfc7390cdd 0x6e400645a988ea 0xc2408f41c98392))) (q (q (w 0x4fc09b8977152e 0x2e0c03980910c42 0x1a5c49b41378932 0x1a6c49d45f79266) (w 0x56a2fbc5f70d5a 0x1a4449c45f98d2a 0x14e22fcc5f91276 0xa9c19546178a02)) (q (w 0xcae14d876e854f 0x19160e58335027d 0x1f3217cc3a705f1 0x20ea1d3c3070552) (w 0x193618382a9095a 0x199e22984ef0a69 0x1a062e285bf0021 0xe1400884f10891)))) (q (q (q (w 0x11d423d868113c2 0x42c1d38401003e 0xb8c1a781fb085a 0xde4154830705ba) (w 0x194431c861f186e 0x19bc2778a2e870b 0x10b665b86510ce2 0x1a7223dc50f0a25)) (q (w 0xa84153468189d2 0x1a6602e805b054f 0x11f22a9c3350aa5 0x29ec2588617058a) (w 0x7840078aa103ba 0x23ac341819b063e 0x10ac31a82310baa 0x28a20cdc66b0ca6))) (q (q (w 0x16fc63b41dd8a5a 0x19bc33885310463 0x182a258c01d06ee 0x7ec5b346178c36) (w 0x1af622982308d3b 0x46c3a5807b1531 0x1b162748ba08d87 0x213436bc6af10b9)) (q (w 0x296a36dc85f0db3 0x127c24b80b10986 0x218236ec6130036 0x217442f86a11952) (w 0x18741af8c228dcb 0x1b9637288568de7 0x217c37cc6a110c1 0x1b7420184b48e07)))))) (q (q (q (q (q (w 0x187429686710662 0x2154239865b0e06 0xa6c42e885f0c72 0x12d401286da896b) (w 0x18741af8044804b 0x212c28b82b10df2 0xea442f8857004a 0x1b9442e86390db6)) (q (w 0x11634a885e804b 0x1f9c1618335174d 0x212c5ba84730536 0x2b7c40583310462) (w 0xb144ff86710cda 0x12d630e885f0c26 0x218a28bc2b50c15 0x9642e8025008a))) (q (q (w 0x218c022c04510b9 0x1c9e34a885c8dcb 0x1be239bc3a90dc9 0x9442386db00aa) (w 0xdc437c473d90be 0xc1439e869d08ca 0x1b6c42b8025108e 0x4f2012c85d10be)) (q (w 0x4f6238863f022a 0x217a232c79910b1 0x1cf6430863f929a 0x218a3a0c6db00aa) (w 0x217c28c87278e4e 0x1bbc1ec45198db6 0xbec3a8c2fd0ddf 0x1b6c28c86070bfe)))) (q (q (q (w 0x17fe4a688608a33 0x1d5636d885f06be 0x1d54425829b14b5 0x9430885190662) (w 0x1d04423801b10be 0x217c1bb85fe8ebf 0x3243af476f8db6 0x211c28c876f1016)) (q (w 0x1b6c39b80250e82 0x1cde34b885e8a33 0x160e012858310bd 0x19a62c1866910bd) (w 0x2c5a3a0c01d0c2d 0x1d223afc3710c3e 0x21723b7c027013e 0x1e0642f877f8d5a))) (q (q (w 0x1b6c15489d90d39 0x19a442547898c72 0x21842ba835f0662 0x14640f2885f0d46) (w 0x1b6c39b88630b06 0x2184353885c8f17 0xaa4509876f0ebe 0x218c31c83a903ae)) (q (w 0x211c2c185190e6e 0x11920ebc6db0f16 0x217c060869d022a 0x218429185830a32) (w 0x1bbc5a6802506e2 0xaa450986390782 0x45636d82bd0752 0x146408a87890fcd))))) (q (q (q (q (w 0x1d5442541158b06 0xf6c232c3310cd2 0x160c28c81e50396 0x211c0eb86db0752) (w 0x7942324669822a 0x45442385830a32 0x7142c0880a88cb 0x11942ba83db10c2)) (q (w 0x45442386690fce 0x9436d885f0752 0x45642f872703ae 0xd7443085231015) (w 0x260c593884b06be 0x3142c1878f0e42 0xc1442383090fce 0xcc401286db022a))) (q (q (w 0x1f9c012885f0a8e 0xc14423801b0612 0x19ba08ac6db022a 0x19dc508861b0d7a) (w 0x217435686a110c2 0x45401286db10be 0x745d840258cf2 0x1a5434788611886)) (q (w 0x217c08a802510c6 0x45600e8af4804b 0x83a0ebc27d0449 0x3fc4e185e504ce) (w 0x2152107c95f0532 0x217a133c44d09da 0xb1439e44658d1e 0xe2228cc85f09c2)))) (q (q (q (w 0x15fc1188527012a 0x18745d0801d07fa 0x1f9c28c863f10c2 0x133c27384e110b2) (w 0xcd21c4c85f0986 0x217c42e849b0d5a 0x8c44f043fd8c3a 0x256a28cc61d08e6)) (q (w 0x384423861312da 0x94424862d0162 0x14641fe457590be 0xff61c483310aea) (w 0x21741fe869510c5 0x7430e89cf10be 0x1a745de884687fb 0x8c423a87c303ca))) (q (q (w 0xcc42ba8991093e 0x212430e83fd022a 0xff642f8389004a 0x1be228cc4fb05bd) (w 0x15d642f885d07fa 0x217422e82170c9d 0x1d2415688470c26 0x1afc203825b0156)) (q (w 0x13d42ad86370a26 0x15d43f383890c5a 0x1884012884910be 0x196c239840307e6) (w 0x270c1c38686842f 0x291a12dc0251092 0x211c309825b12be 0x18b41f38297055a))))))) (w 0x217c2ba87e70712 0x96e31080251092 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725355524),(1,9334921798841735159961),(4,128657491853445),(5,8744716061020567109690),(6,11678236816),(8,128657491853459),(9,128657491853475),(10,89070240825456),(12,2804112281281264459785),(13,974901),(14,2072827),(15,9224480056517957427347),(16,7047484989208865742996),(18,12282331180),(23,89070240825351),(24,5704785945),(25,604173076778852992326508388464),(26,170428463505415),(27,20937876472523666272633334267837341721),(28,963871487609299096),(29,63145226128568818185899969870798749716),(30,15348019858490175815705),(31,36572699533718812222627865),(33,954846691939754005),(34,11543765036),(37,10920981420936486133777),(42,1139516820879220900),(43,10201669764),(44,10201727113),(51,3166831053069703132748883200831401373210902534),(55,815240603533222000),(56,36573585103538988675121188),(59,1148557009039663285),(60,93091900318792670742028313),(62,7121285486749087539296),(64,427415755685924351888863206407067406483460),(65,11510618956992403515073220961614881971340952412166),(66,71949455200238319312547388158585765905),(71,972894631594500229),(73,98964570316852),(74,999920078052008032),(76,62870636657588969543925896),(78,124824727087445609443172371),(83,75564800543957035869487248),(84,102816619552918),(87,1783450743219552262),(90,11363716799950764580883),(102,6247608613618788141100794823122964),(110,999917878492004448),(113,1337638912277274646),(119,138546586189921),(120,1139548160517480629),(122,1148555360443654366),(123,10920801280799883427865),(124,84628054391807927929430024),(125,98967590576275),(126,138552827387990),(131,10256772556582583205911),(132,10256777044239291965458),(138,16980345020),(140,819742003801809042),(141,963857191877664914),(142,963870386419859607),(143,963870386419851410),(145,959379432719794325),(148,7121289990349184671904),(149,12885942392),(150,1144019866925080689),(152,1139544861982597307),(155,544758907139080844767048966292),(156,125732454532869607089537049),(158,40545835404292922087577196112458825876),(162,2150123604822501335320604474130436),(164,131403519107230),(165,77078245363381793302241437),(173,139654889193593),(174,703177749821822150881258446868),(175,3122224118154690021810773002245003062649356292),(176,140200686117008),(179,76776124697025669311602814),(180,7969822202790015131801),(181,604179726793211598816805068946),(182,869295344202227862),(186,11879678111),(189,10330573032681254363144),(192,77078245480477031673372816),(194,11437409201753074081823),(196,1765436344710070278),(198,12544348967910376710169),(200,5071142201107727433211534411751570),(202,1139548158973935712),(203,604172472168369241218740330644),(204,106115691372688),(205,77078356151941423447908524),(210,1135037413930541228),(212,729663412841750553),(214,57430765657756865496383608),(215,84628386437713650757320721),(218,88521357631584),(219,1053962173263577112),(220,88521357598816),(221,106114550341728),(223,88521223381088),(225,88521223315552),(226,106113677893728),(228,95668317397088),(229,106113677860960),(230,106113677795424),(231,4989950664784240738847744404258936),(232,1333091880732483592),(233,9002993000452778655907),(234,128451984121095870547787811),(235,1333162799232499720),(236,7121285486199130292377),(237,1837526928123854914),(238,9335151500017132019908),(247,2150158270166174178968100162125830),(250,163423802844805316831514509316),(256,129756667682949),(263,1022627331707446978255727640601),(266,100067236438178),(267,42373605038040326108213051571634249772),(268,1824016129241743426),(269,262470491963644309505084358662),(270,37782178872765186451062813),(273,8523817000),(277,1825605051164074658084741137432582),(280,1139541012483768364),(284,102763306898245296610058260),(285,604181238061297189784693088413),(289,51509978324425546537373823031492870148),(297,112710814679172),(298,102762974726247580644745236),(299,102815948365981),(301,23295470272985821176507937184688545192736400678956),(302,8154023897059201384501),(303,237703832053155936910962720774),(304,116556756361300),(305,73752444949314404688797843),(307,8634071639123250905132),(308,14610105065593773359110),(311,8670771450496058425507),(312,66527970205749),(314,131403183644834),(315,860285397108031651),(316,2454463750953219258670968679579673),(317,7084401006900703100973),(319,3791284592382695815196468235783234518427762694),(320,140204578537584),(322,311980235037580650697946431494),(325,9408947483511224983702),(330,163424709428498568361369796612),(335,1130524467044769940),(337,7971754532725210340484412470247428),(338,85769490800668),(339,3501389870579092293152167917558535875079487492),(349,5071211541165355067697820354396340),(351,1387141674136010772),(354,139103053717600),(355,180759195041015678651917811721),(356,36574359871307429945311252),(363,846777897163456660),(368,13872496532315707990069),(370,76473560971030810129014868),(371,815240603264786552),(372,9372085528807870210174),(373,1396149973036613654),(377,9076667381809868628007),(379,105563317805080),(380,7121271975399778410649),(383,262470491963644302907209203716),(384,1053962173263609884),(399,860291444220715170),(401,116009349562500),(402,855787295844155546),(405,93091568020693064557502484),(409,93091568025197764837351449),(410,119311307055200),(411,217903743338447538825491324948),(419,9408830389920912900192),(420,122610379333728),(421,227807566732857313112659238932),(422,2352977409606424670882183180894228),(423,1098978926540300421),(432,1139539363417161824),(447,9335178535356911714348),(450,9408978988915057959060),(452,959361284603191340),(453,421969742433686649593598532539770254524420),(454,589383682495798378569314784425235984842756),(457,340321750046937242369882306108242934333595),(459,869295345343144089),(460,864785694038827049),(461,824258248752439443),(463,129203489095812),(464,120407396073604),(467,74356907723997784650727572),(472,11437373172956055117849),(475,108312768168068),(477,12618104419557713666070),(478,67102245997149340870508609),(480,9076667383459068944550),(482,73752334156244027285201049),(483,140202632265915),(484,959382731590189211),(486,1148557007965921461),(487,1139514622123278364),(490,1022576255735541137062188507191),(497,89070240825411),(498,103367511432038939214929939),(499,631423777976452256893163159700),(500,9408839397670125191322),(502,8117526761969183522948),(503,109412279795844),(504,106114751766686),(508,1837510434241421316),(509,1459212463857246212),(510,76472675617379016401035308),(512,1126034061355573429),(514,116561924366468),(516,21878194247),(517,1753287),(520,139103053258848),(524,121510330343520),(525,9002880403865561440403),(526,120409074065540),(527,9334921797192467718304),(529,824256599753523363),(530,16912425025),(531,7969952807730374017172),(532,869295345343078544),(534,9408978991660011552864),(536,102762974708232082422341652),(537,126941195970631135958433804),(541,14026932365),(543,9408708773487171707040),(544,134154177249421),(546,855785096552530070),(548,139103053652064),(549,121509793472608),(550,121510330736736),(551,140202699579488),(552,14027423888),(553,140202699612256),(554,99516876472432),(555,34154847867463557793947673),(559,12101501001654193037329),(561,114912723607648),(562,94566523838508),(567,9335151496714368737376),(572,76473634730983857935630489),(573,619044377583607465192321597618),(574,981902380739747986),(577,12544200349672429617172),(580,1135012667334729792),(581,14228562004),(582,1139544860908806325),(584,7859263330040407040132),(588,990910679573102740),(592,477900472430319065653200494613),(594,116556622143572),(595,140202699120736),(597,69290958594314146980203062075137957908),(598,119311441272928),(599,8191345272805987057760),(600,9335151485720527609900),(601,9335178501263527952437),(602,6247608631150315801173868566454316),(603,83571004678168),(604,32040186972370535933067268),(606,1148555358362910816),(607,101167352012950),(610,309520072655024977047137460244),(625,139100369035390),(628,119311441764448),(630,121510733455456),(631,139103053766752),(632,119311374647393),(636,8377477000597060416286307802914836),(637,116010624786578),(638,121510732996704),(639,10883876259756947587076),(642,129204227448978),(643,1148552059492458659),(644,1108019663718801586),(645,1139548709199716500),(646,108314177724548),(647,1108019663450030235),(648,9261112301249889599636),(651,9224480056517621899411),(652,73752260369267732782416018),(653,9298028311789867204636),(655,36573400640615595572109332),(658,76473782561643823717154844),(659,122610245099616),(660,990910679237263456),(661,999920078052524128),(665,999920078052130912),(666,999920077515260000),(667,8191345279406278180960),(668,1004422578033639521),(669,1139532208202743836),(670,1387177408666705956),(675,1693419988264329241),(676,9002880403315805683860),(677,138548666638360),(678,139102986395821),(680,85770027671580),(681,64382421166437909583265888),(682,139104597409980),(683,299617156397791854489147514905),(684,8634058123377103962277),(686,1139548161054449760),(688,999917878290677856),(689,1139544860908814523),(690,9335106465120100548692),(691,139104060137653),(692,56830176134682654428045087389484523540),(694,7822266265150013251668),(695,105561505865792),(696,106114550341785),(697,8458074324795401573762395369873428),(698,8117526753721100869676),(699,783714856452989024),(700,2292093042594217275201951136686100),(701,347129557624247985728018765816779398037600),(702,116556353404993),(703,1139548160517644384),(704,4612231000715100921881),(711,626473225859655108036547354772),(716,74357756449884256280567958),(719,1022575349041176433238810968114),(721,6004068663643959567901621242634265),(722,124826092376219787239112746),(724,117112149655684),(733,742798178566701107933872422941),(744,9372085528807869751422),(745,153826074712310752356334116195437035700228),(751,9297974255402750197884),(752,139102248345788),(755,73752592536779443454361757),(756,76473782561661420064907461),(757,1139548159443902652),(759,11363433064927097757716),(761,76472417250380236295143452),(763,2080865),(764,17047715953),(767,138550008815660),(774,206718655995932),(779,1139548161188708530),(787,7121289988699245977733),(791,7084364964907732607040),(799,11543748652),(800,9335178529861031919736),(802,64382421166437909448949856),(806,7932924209942987178080),(815,138003005087931),(819,9408979008708079255648),(825,139104060407996),(827,139105066270805),(830,36573252940544623472123945),(831,36573252940547922208333865),(832,75566866727932423497490528),(836,140203706269886),(837,93091568025197764837482537),(844,427415755685924352191426747748844711288838),(847,12885942369),(858,14351864145614343290884),(859,139105000054972),(860,11400596773450474135590),(861,14647012050793696116740),(864,126033652970105136648265733),(865,340321251180721301172892841599815923196050),(866,9003002018100078477408),(867,17046683713),(868,3449141),(869,129660319644891343849947155),(870,3481897),(871,846776247694762132),(872,3547417),(873,855786745887121574),(875,94566120693804),(876,105564659982380),(878,4949452701291341560526097938292786),(879,387348603703902224),(880,3481969),(881,3514697),(882,17047060524),(883,126035128777207018860814356),(884,3350807),(885,102266795630643),(889,9335178518315622998203),(890,16980598910),(891,3547421),(892,1135001672218452012),(894,9002857884217620324500),(895,139103993102500),(896,139654889152624),(897,138550008750124),(899,11400596804790783705136),(901,3547433),(903,3416365),(904,19276098118579677124379543765635989516),(905,3481901),(906,3547437),(908,100063947726902),(909,1139544861982548141),(913,102762089264516543759458309),(916,3547447),(917,3383611),(918,3416379),(919,11363716799401008857117),(920,1139510223138218132),(921,26296534919090384597655577),(922,102816350765168),(924,139104126631980),(926,16912842796),(928,139104731414706),(929,1139532766214004890),(930,128657491853384),(931,1126034061691363506),(932,774708206148550700),(933,117658147291287),(934,299617157098745611293919879193),(935,128657491853352),(936,609124837009813027014976094375),(937,1144003375592931454),(939,3449173),(940,9002898420463094349972),(941,3383639),(943,1139516820879220884),(945,963859390498111574),(946,73751559392992930879963284),(947,75565907353110007013286051),(948,140204713009372),(950,864780198695960640),(952,10920981427534025793574),(953,89070240825464),(954,9408906959908926619835),(955,729666712316706840),(956,1134996176338190460),(958,8052879218775196961843489800355846),(959,94566120955948),(960,11543519276),(963,9335178518314817593440),(969,12617996332616766644249),(971,3416445),(972,544986138285875220),(976,3383679),(977,16912392245),(978,1126034061355573411),(981,1053962173800874068),(983,1396149973036736550),(986,869297544769233062),(991,990909029164671124),(992,117111747092643),(993,129756667871396),(995,1112493574183149722),(997,1139531666702213301),(1017,9003078578194030895252),(1020,1139548708125474840),(1036,9003002018649834406093),(1064,1126035161068748978),(1066,1053962173263740972),(1078,83571004678233),(1081,1053962173263806516),(1095,1053962173263822902),(1097,75566866790984467414089906),(1107,1053962173263855674),(1115,117657945710681),(1118,1053962173263904832),(1127,1143997876692525145),(1130,11400619292548458135574),(1132,35061136435335603819823124),(1151,116556353445913),(1155,73753109063630655013429452),(1157,1139513522411446436),(1161,287228385649127314161529987092),(1184,846844682090604492249562013718),(1188,3416373),(1189,3088693),(1193,864796144299327633),(1194,1130524467246309524),(1195,3416405),(1196,869295895300423853),(1197,11363716799950899027988),(1199,3383607),(1200,9224480056518225911955),(1201,93094151118840774288384036),(1203,3514709),(1204,37782916774040687840886804),(1206,1391678813230760024),(1208,93091568025196665124528169),(1210,117661972979867),(1211,9003002018649833939091),(1212,2793781),(1214,100066363891861),(1215,1053962173935091798),(1216,9076798002144061595846),(1217,3547445),(1218,15975402818378152689684),(1219,1396185707433091110),(1223,67103352950441142543147160),(1224,1139531116543770772),(1227,1139511872942612643),(1228,68727530692653),(1229,9002984002601855787156),(1230,1148557009576886460),(1232,8389591105),(1235,8389525569),(1238,1053944579265757355),(1240,139104999669933),(1241,1873563973359403096),(1242,9335106465120168443968),(1243,9002880406064584663187),(1244,9002857885867424555155),(1246,129756667748485),(1247,12544330953511867547668),(1250,9003002020299303198868),(1251,58337681405930664893874328),(1252,103366442524835),(1253,1135009364772757533),(1259,11363739315200122454036),(1260,77078097667812220329992339),(1261,10920720214357323309064),(1262,3088681),(1264,1148557009576886492),(1265,1396185707433091094),(1268,9408807857626910466201),(1271,14228553845),(1272,1135012670756855861),(1273,138552693137461),(1274,9076667381809868628118),(1278,959355791340642424),(1281,122608030015634),(1282,5111711971771849520910708813307957),(1284,1139528917520195737),(1288,1148557008100139191),(1289,9408708773487305965718),(1291,66498779238551853317988485),(1292,84628054184644544429211665),(1293,2535603290470436162648534027829268),(1295,94905362591999278646181930),(1297,860289793879400594),(1298,11363757331797655191572),(1303,139104127500408),(1304,1139548159443738805),(1305,9002880405515030405284),(1307,869297544567750809),(1310,9224241334949502181530),(1311,11363577188362316185625),(1312,4464508415593826107428),(1313,126033911292098154030465044),(1314,1135012671696379957),(1316,7932928714643804045465),(1317,93091568025199963860738089),(1318,11363716799401008930857),(1320,16980074669),(1321,11437512782895236112425),(1323,66800973817955370804969525),(1324,16912416833),(1328,139646433435713),(1329,84628054328766330044620820),(1330,139650862661753),(1331,1143983582705557589),(1332,84627943648301887787311124),(1335,1144042962843959422),(1337,10920981423135710715909),(1338,1139548161054310565),(1339,1135012663307706397),(1343,1967574488935790530401647559155737),(1344,314463368523481624088825462792),(1347,12544339963460102823956),(1348,9002984002600916377748),(1349,65289853454972069885542548),(1351,65289853454974268908798100),(1352,11437841578103627202582),(1354,11363716802699946532884),(1355,9003002018100078125204),(1357,9076653868811560337447),(1361,84628054247692739853574152),(1362,84628054391824420939399176),(1363,128657491853432),(1364,56830784998207272559928974162472091673),(1365,8389599272),(1367,83571273310232),(1369,954846687443263509),(1370,17046675577),(1371,139104127500400),(1372,99517816152184),(1373,287218109226208720308769423380),(1374,9224480056517621768355),(1375,9298154428528259072029),(1379,999917878962176150),(1380,140204511576254),(1382,66527970402389),(1387,299616551750428123834691788820),(1388,9335151500565008457848),(1390,1139548159443640477),(1391,139102986444987),(1393,9297974263098257735804),(1394,9002857885867424719011),(1395,11363577188362316300313),(1398,1139541012483833908),(1399,102762974726248130400165907),(1400,742796666782169733297973993489),(1403,954852741670437013),(1404,1139548159443738797),(1405,9335178535360066494637),(1406,589409938217299365422155580590344194170888),(1407,9224241334949502181546),(1408,1391638675888308232),(1409,75564800543960885435383960),(1410,103371385356380809277882390),(1411,1139544861915709628),(1414,93091568137790504435097629),(1415,6936804533563640979589),(1416,1139548159443697837),(1417,99517815881782),(1419,9002880406064719110292),(1420,1139514621720789020),(1421,10920801276951391404057),(1424,99135164195684672268935185),(1425,9002880406064719110308),(1426,819754096349077556),(1427,11363577188362718978073),(1428,128657491853424),(1432,84628054184644544429195281),(1434,1135035763589218428),(1435,1148524020133961894),(1436,11437512782895235981337),(1438,99516876472440),(1439,9408708775686329245856),(1441,10920720216006859235363),(1443,1148555358832672951),(1445,93091568047714663261380649),(1447,73751411787505796889215088),(1448,968380035307593881),(1449,7010591510956178702456),(1451,402905289620160521229942052066356835172356),(1452,84628054148616846921859080),(1453,139103993299132),(1455,115154464377298079441371204),(1456,9224480056518225862803),(1458,99517815881848),(1460,846777897163325484),(1462,77078097654304170831085724),(1463,36573474423075646063558681),(1466,11363739317399145652249),(1467,84628054184646193965113349),(1468,73751411787513493470724216),(1469,13872496543863466008649),(1471,128654404575399),(1472,36573142318630824996937764),(1479,9408668240540568068240),(1480,89464679944430731848351769),(1481,2810197),(1482,2393542227302386202213211216969736),(1483,1139544860841910460),(1486,1139531116745236628),(1487,3394597273063037247507),(1488,9003002018649968648388),(1489,103367511432038939215175750),(1490,104465886896278),(1492,65289853400915678338359429),(1493,4990002658265853808806547877462162),(1494,122608030015637),(1495,841834288809837219203554377733),(1500,299617157098781626345097314340),(1501,4464526444837890072605),(1502,4464508415593960349732),(1504,9224371956933029175443),(1505,130306758606892),(1506,777463219196379063835288641562),(1509,7969822190145161576581),(1515,9002880403315805626516),(1518,116561924366485),(1519,1135006073687089211),(1520,9003002016999425630355),(1524,619044377583589447494807208099),(1525,9076626847213796245663),(1529,100617327509624),(1531,1139540462795399294),(1532,7969822186296669536388),(1536,9002839869818506780819),(1537,8744815141316914987162),(1540,1468212514876760087),(1541,846777897163366533),(1542,74356059205296692592320662),(1543,113944653095951862283403284),(1545,9002857884217955868820),(1546,990909028023566469),(1549,102762089264516544363667481),(1550,1148557007496159389),(1551,9335106465120168362038),(1552,954846692007223385),(1553,1139548161054449852),(1555,604171565474004530247060627576),(1556,139104999710893),(1557,2580791),(1560,408556787324172900583208198182),(1563,9002857885317668741268),(1565,9002835366218879410324),(1566,12215214247),(1567,139105066909816),(1568,995363695423553564),(1570,1139548158437064861),(1571,105561170255969),(1572,8523808833),(1573,8523849848),(1574,138551350796352),(1576,9002857884217955745925),(1577,8523808865),(1578,855784546461073558),(1579,1139539363417227292),(1580,1139539363417989240),(1582,1391704096830160904),(1583,15827702745755375796232),(1584,9297974253752610160668),(1585,9003002018649834406021),(1589,1135012669683114037),(1590,76471347307693821115179128),(1591,1062971022390223012),(1592,138551350992960),(1593,1040449),(1596,619034704184649047666267979927),(1598,76473192162263870943240276),(1599,9372085521654668328988),(1601,13577880060690826919984),(1603,11363577188362450542617),(1604,8053858369),(1606,1134975283939188821),(1608,105561237233728),(1609,1139548159443574941),(1610,138551350992993),(1612,9297974253752878801020),(1613,138546787590241),(1614,8389591137),(1615,16912416865),(1616,13577880113467720826928),(1618,968374536876777616),(1619,12885885025),(1620,140204712829133),(1622,128657491927237),(1624,12102005413058997420040),(1627,16442687608),(1628,11363577191111229612061),(1631,135255903879334),(1632,9297983254902872915992),(1634,7859128216003466666008),(1637,990910679572750469),(1638,959366237305086064),(1644,9076897082984795431090),(1645,959366237305086072),(1650,131403183644839),(1652,1024065),(1661,12080128052),(1664,9298154421375527026716),(1665,16912449601),(1668,75566940623005555088785586),(1670,9335178535358925602928)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2373542 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x96c3a480ab07cd 0x196c23984530a26 0x18844e284e910b2 0x18844e282170c6a) (w 0x1a8c1a342178806 0x21845ef834d033e 0x3fc489884d183a 0x52c08c828b10b2)) (q (w 0xab442380eb0c26 0x28c20e87491096 0x2c424986350c16 0x1f9c1c4865b042e) (w 0x94424885f0aea 0x1b9423984030c42 0x17342c8414b995a 0x21841e78c44842f))) (q (q (w 0x197423988550c7e 0x1d2212dc15910c6 0x394069828b8a0e 0x52c310825b093e) (w 0x182a12dc04510c6 0x3a41454347856e 0x1b72145c62101aa 0x212414c885f06aa)) (q (w 0xcc436e434d804a 0xa641a688610ac6 0x217c24f828b108e 0x202c31080251092) (w 0x236404188d48517 0x2184352835512b6 0x184c14c80bf1952 0x217c31687ad108e)))) (q (q (q (w 0x202c43180251092 0x164411885fe8107 0x216407f808309f6 0x11d4239847110aa) (w 0x114431825b0516 0x15d43f38389062a 0x1884012884910be 0x1abc42640458296)) (q (w 0x1cf41e686d88107 0x3074041414b90be 0x1e3c4c18b751016 0xe24316885d0c86) (w 0x9442485750fce 0x211c2ff885f0c26 0x114425885f0296 0x2f40af40458dca))) (q (q (w 0x2ce452982f104be 0x4943c1895f0542 0x20e3c786d1024e 0x166a0a5c61b0961) (w 0x11d427d415f8b56 0x97e36b885e84b7 0x452145c41115b9 0x167a118c23109de)) (q (w 0x13a424d43158b42 0x1a5c25a434d88e2 0x218412f884d003a 0x1e3c4c1885f08ca) (w 0x18b442983890c86 0x94424885f0c26 0xff43c082c4879f 0x260c4ad80bf0fce))))) (q (q (q (q (w 0x307440586430f1e 0x184c12f884d0c5a 0x218c012884910be 0x1c0c4298389079e) (w 0x99c022438990ba 0xdc41628b06808b 0x217402286f90c4a 0x211c12f884d10be)) (q (w 0x217c3bf88530712 0x8c61188554808b 0x187c12f884d06e2 0x97c0a5884c84cf) (w 0x1dc34b88628297 0x99c42f825f109a 0xe26356873880ef 0x1cf4133885f00ee))) (q (q (w 0x12c4586880a80ef 0x190c3c789830c36 0x184412f884d0c5a 0x944248077108e) (w 0x217c022885709b6 0x9631f886110a6 0x8c2022c62d0c85 0x1de01283310c36)) (q (w 0x2182118c65f10a1 0x19ba03bc63f00ee 0x195c42f83310712 0xcec42580770c36) (w 0x18fc430880b004a 0x1ab400e837e80ef 0x1dc423861f04ce 0xcc442f863f10c2)))) (q (q (q (w 0x9639e814b004a 0x20c203bc5430229 0xfc418414b8cfa 0x21a41b5889f118e) (w 0x9403b837706f6 0x231c267814a84bf 0x1fbc50488c10536 0xddc44f886904be)) (q (w 0x1dc198836b06f6 0x194c35b414b804a 0x4546228c7d04bf 0x52c45f8377003a) (w 0x1de03b88ef0297 0x52c03b83771171 0x8440af81e280ef 0x32b4201839f0816))) (q (q (w 0x11d423984fb0b22 0x57e154860108e2 0x99e00e8c910afd 0x11cc3108587093d) (w 0xdfe2df85c5117a 0x182c31a86951195 0xdfc462801d05a2 0x16fc2e288bd08e6)) (q (w 0x1b721bfc6210cd6 0x161c1bf88690532 0x11cc33586210662 0x99c2df85c5117a) (w 0xdfe310866c84cf 0xe2600d861116f5 0x324a1cfc1b50aed 0xbfa1e7c01d0822)))))) (q (q (q (q (q (w 0xf9e240846d08d6 0x2ba1fec4e91301 0x49a082c6bb020a 0x1b440268415010e) (w 0x1363c686e30f1e 0xf6a20ac3750049 0x10761b8830b0396 0x92232c71b0049)) (q (w 0x116429a435b86b6 0x107e20f80248927 0x12c61508391143d 0xf7a043c0871641) (w 0x104418044b58396 0x112468044f5966a 0x260c2f744f589ea 0x155600e89b08a0f))) (q (q (w 0x15d63fe80311229 0xb9c2bbcb3d05ad 0xc2c1b889c91372 0x7e60fc80248b07) (w 0x2a9a051c0a301d5 0xc62075c4ef0892 0xe441a089e31856 0x4922cfc6470542)) (q (w 0x1152265c0ff0996 0x30441184a10836 0x128627e84f48837 0x272422a803305ad) (w 0xdc4019c30b136e 0x17f419345a18c36 0x194c2d385ab0cde 0x18d432886168b57)))) (q (q (q (w 0x2b4050849e8bcb 0x1f1c29683928bff 0x2db43ba85630c06 0x195c30e83a30de6) (w 0xe4e1af861d133a 0x9231fcb110049 0x18943a34647932e 0x197e0ff80248c9f)) (q (w 0x16bc2dc86230b22 0x13bc22481b68cd3 0x77630e81dc8d3b 0x1ade08a825f0d39) (w 0x3d22e3c5c70049 0x200a07ac637089e 0x2dec3fa42f785ee 0x6c16189490f0a))) (q (q (w 0x1af614d88030c26 0x1fb235fc44f1421 0x2acc3fd81310d7a 0x2bec0128351058a) (w 0x11243fc82f70d3a 0x1a742df84110fc6 0x260c52587e48d3b 0x1a5440046bd8f1e)) (q (w 0x25422846d79006 0x190c261852b8a56 0x17142df81b708a6 0x201c40186130036) (w 0x9435e869d0dae 0xcc41af83750fda 0xbdc40186130d6e 0x6dc00e866c836f))))) (q (q (q (q (w 0x118c29441b78d3a 0x1a762298a1085ef 0x6da35ec5270a65 0xf620dbc7e90c36) (w 0x1abc40141998332 0x6dc35b83710fde 0x2be401241b79002 0x145e2d485168d6f)) (q (w 0x9225bc4b7036d 0x12dc40146d786f2 0x1b661568c12896f 0x9236dc44d1669) (w 0x1b96198837512e2 0x1272377cc0b0ef1 0xc2c0708a8b09f6 0x74c01246f38c42))) (q (q (w 0x1be6245887483a7 0x2ca2381c25f06c1 0x8ea38dc5c10b92 0xc2c21f423b8832) (w 0x1b9435c8024887f 0x1ba40ed437586ea 0x41e235810703b7 0x247c372861d02cd)) (q (w 0x26dc3bc4167927a 0xdb458783c50d73 0x100c1db43c58616 0x15b44db89c90de6) (w 0x8ec012456d8616 0x1b961db849c8477 0x61212cc2590049 0x8d40124185830e)))) (q (q (q (w 0x8d600e8c28830f 0x11422aac5550049 0x10de06e8533086e 0x1ba643d82711189) (w 0x2dd4379c94b0a8d 0x194c1b047218036 0x14ca329c66f0ce6 0xe8c1e34727895a)) (q (w 0x1cde1a183c7915a 0x9447a86c10719 0xec2d7859103fe 0x248c1f9844f0e6e) (w 0x255c3cb82390906 0x184446f878f0f0a 0xc4462883f09be 0x2ad435185230182))) (q (q (w 0x246431685470c46 0x8e6316854683ff 0x75a1e3c2a1078d 0xe1c0bd83dd052a) (w 0x9140fa417b8486 0x9f414980f703a2 0x58434483dd0bae 0x237c3ea817b00fe)) (q (w 0x20fc028862d09be 0xc4462844f078e 0x2de05b8aa282f7 0x1c8c20b85150925) (w 0x714227817b07ee 0x23141b782bd0d46 0x1c2c3c1895f0062 0x1e34371878512ae))))))) (q (q (q (q (q (q (w 0x208c47a8051016e 0x7fc11c878f0da2 0x5ee48c84df107e 0x14cc554844b0501) (w 0x153c01888c5078e 0x99414241d18f26 0xa541c5822505d6 0x67c0be81d1035e)) (q (w 0x1e4c26581270186 0x5ec49184f301fe 0x1c2c47a8051016e 0x1e3c4af875b0da2) (w 0x19e431a82390f06 0x137c09088df0faa 0x7fc411862d107e 0x198c38089190062))) (q (q (w 0x27c50987008187 0x198c16c82db08aa 0xaa401888c5060a 0xc4462836f0c46) (w 0x2cdc2ca868882f7 0x1a8c55a83a9089e 0x5ec411818d1246 0x5ee4ab8031118a)) (q (w 0x1bb4092805111e9 0x2ad450980f302f6 0x2314182883f09be 0x2f5a0bdc2a90062) (w 0x2c406088230c46 0x5ee01888c502f6 0x225a0bec9590049 0x30e48c80c302f6)))) (q (q (q (w 0x9c00a80a50e81 0x1d7c31e81fb004f 0xc446282a900aa 0x1a5c3818a3082f7) (w 0x741b88635126e 0xabc01382da83a3 0x9e4e4861f08aa 0x1ce4321838d0f1d)) (q (w 0x5c014859111ea 0xabc41180ed0053 0x9c16b82d900de 0x237c4e4841b03a2) (w 0x20fc26f81210c22 0xc446283710c3e 0x24d40bd88970c5a 0x52013c9190186))) (q (q (w 0x182c41180a50052 0x237c05882cd00de 0x74316861f107e 0x298c20480868053) (w 0x1e3c36880510996 0x137c321878d0dc6 0x117a037c6110c5a 0x208c14581af1812)) (q (w 0x2bc39f806f0182 0x237c3ea86bb0002 0x1b4405b878d0dc6 0x184431686430f1e) (w 0x20fc0bd889700a2 0x138c012406f89be 0x82c4ed8987010f 0x1c2c5298b3900de))))) (q (q (q (q (w 0x190c3c1878f12be 0x5c45688f500a2 0x184416f8b4f0556 0xdc430f883f09be) (w 0x225c3168031118a 0x248a037c01d02f6 0x121455b856908ee 0x1d6c36889570b22)) (q (w 0x1e0c3c7878507e6 0x137c30885470592 0x2bdc14584670c5a 0x2c416680290c16) (w 0x187c26f812100de 0x225c0e8801d004e 0x2314061893502f6 0x9e48c86110062))) (q (q (w 0x9c22a8b611a19 0xdc430f801d03a2 0x30c49a8031118a 0x16fc1b040279232) (w 0x7430f86530ce2 0x1cc228857a8053 0x171422983bd00f6 0x231400e8635156e)) (q (w 0x5416a842280df 0x2adc1a7838516c2 0x90415486350c3e 0xaa41838b8f00ea) (w 0x74335876900de 0x1684014837906ca 0x27840cd836080df 0x187c014837900de)))) (q (q (q (w 0xa463989368053 0x9c40085a1118a 0x2312037c6b10053 0x9c400806f0b42) (w 0x189c572801480df 0x231200ac30b136e 0xdb400a40758d62 0xce3118032802b)) (q (w 0x12ac06e875d1609 0x11542a480b1025e 0xa4c04b88230c46 0x3cc1b7862b08d2) (w 0x276449184b504d6 0xea459b8a13167e 0x1844154863913d2 0xc2c0e5843f004a))) (q (q (w 0x1ec022889680f7 0x184455a8425118a 0x26c1634045926a 0x9241238455044e) (w 0x2f1418d8591071e 0x82c1f3814507e6 0x188c41f88df0faa 0x1642057c2a10b5e)) (q (w 0x12d41f9827d1862 0x60c08383870902 0x1b0405782f105da 0x257c30888df11ea) (w 0xcc418589570e56 0x208c3118015004a 0x18b441f85af06de 0xcc1ac88ad0542)))))) (q (q (q (q (q (w 0x16f403d88971002 0x19243328ab50b6a 0x9441188ad0a46 0x54198836f06b2) (w 0x1e5c30886230066 0x1c2c3c189351002 0x3bc02287850f1e 0x109446240159002)) (q (w 0x9c0378acd002a 0x9e49980159232 0x92019c36d0049 0xdcc012404586ce) (w 0x1ee148802480df 0x92057c1fd0049 0xda401240c383ee 0x3be122838281db))) (q (q (w 0x92083c2450701 0x1724012417b8b96 0x1b603680248307 0x8f20cdc2450481) (w 0x91411f41af848a 0x75e122829283a3 0x920fac2450409 0x8dc01241f786fa)) (q (w 0x1a6034802483fb 0x920ffc5c10049 0x9142e642058b86 0x8e61478024846f) (w 0x92032c0650049 0x9144d6423d8e62 0x9061228274847f 0x920ecc1d90049)))) (q (q (q (w 0xfc4012424795b2 0x99612283988493 0x2dfa135c5050049 0x1f040124275848a) (w 0xa2e36780248503 0x27c212bc2570049 0x31b4012428f848a 0xa4e52880248523)) (q (w 0x3392164c54d0049 0x1bf401242eb848a 0x9be137802486c3 0xc7a1b3c2450b45) (w 0x9140d2431f848a 0xda61228b6c834b 0x921b6ca170049 0x2b9401240038006))) (q (q (w 0xde6248802486e7 0x156207dc24501f5 0x4a4012437d848a 0xe063b380248253) (w 0x921c1c6270049 0x9140ba4385961e 0x806100802482eb 0x2f7a03ec07d0049)) (q (w 0xf3c0124399848a 0x85e1228216877b 0x1da0a5c2450295 0x9143614077848a) (w 0x9161228392878f 0x921c9c71b0049 0xf14012416782ce 0x9611a8024878b))))) (q (q (q (q (w 0x96211ac5a90939 0x16a212cc27304da 0x6a43bb40af815e 0xf3e008800904db) (w 0x127c1b080af05bd 0x171c2c840af8f7e 0x2e424243e78cbe 0x13bc45e40b988da)) (q (w 0xfc63388c2304be 0x1e3c4c180cd1061 0x1a8446484c90c86 0x33635786130036) (w 0x11dc25e832107d1 0xc845a3440988a6 0x19441338743110a 0x22fc06480cc8643))) (q (q (w 0x204c20488c10642 0x22f422983f106d6 0x194430d866d0b8a 0x1ab435088c90ed2) (w 0x33634a86af1196 0x194435684531591 0x1a8446486951196 0x18b413c43218d5e)) (q (w 0x2b405585e484f3 0xfc41bd83211446 0x1a5446586510c36 0x1ab435786a11192) (w 0x60422886668813 0x194420483e90c02 0x1a8446484ef0842 0x1abc46586ad08a6)))) (q (q (q (w 0xc8417189530d2a 0xc8600983ce8303 0xf3e3fa803111dd 0xfa640280311239) (w 0x6ae0d5835114fd 0x6aa204cb930f25 0x25e464341ab83da 0x31429183550906)) (q (w 0xabc06a828a8837 0x117e1f98cb0887f 0x3e20e9c1f903a5 0xac41cb40f98166) (w 0x8e41ec41d983b2 0x105420f8571074a 0x292c40443978612 0x1844306878f1306))) (q (q (w 0x29021d2c339104a 0x13d214ec1e9053a 0x123420fc4ef04be 0x1ac4413861f06ca) (w 0xa944114481904a 0x107c3568824854b 0x194433888230cc6 0x209434a8828883f)) (q (w 0x100405284fa8923 0x15600e8055162e 0x1492052c41f0921 0x294411441f803a) (w 0xe9420a40a58c36 0x204a1d2c811014a 0xe9641283a50aa2 0x29441285511631)))))))) (q (q (q (q (q (q (q (w 0xda2052c3a5101a 0xcc440983698746 0xe9614c868b1696 0xd941b484811025) (w 0x198c30883a5101a 0x18343c78983014a 0xa4c31a8809104a 0xda64118491014a)) (q (w 0x11e21d2c61f0919 0xc43f183071392 0x187c1b280551026 0xda4407863d014a) (w 0xc24179877088f3 0x9d462a40038006 0x145408b86b716b6 0x25d40568c1b02a6))) (q (q (w 0x186c30b850f08ce 0x11fc00187e309be 0x1e144ab878f0e16 0xac431e88250c1a) (w 0x2bfc1ce8479101a 0x202432b835f147a 0x203c05282a51026 0x208a001c82306d2)) (q (w 0x209c41280a58d42 0x29441340038006 0x3a40d48cc4814b 0x204a056c0e101aa) (w 0x14ec1a64117854a 0x117427084168353 0x152412d849c84eb 0xab430542a58c42)))) (q (q (q (w 0xda63098a4c85e7 0x83a18fc1e1063d 0xcd43f180b509fe 0x2c40d48b9d103e) (w 0x258c16181f303d6 0x184c1b4829b101e 0xc0440688110d3a 0xf3412287690662)) (q (w 0x20a429d841f1952 0x20543d386950d5a 0x18343c789830f06 0xc40e8621104a) (w 0x2944118117004a 0x746114003904a 0x45e0e28002814b 0x97c53786ad09dd))) (q (q (w 0x188c1b88a31014a 0x4b449d8937003a 0xa052c93b126e 0x2940ad412d877a) (w 0x188c36c40a59276 0x56e0ad893a8353 0x71614381ed0b75 0x74338825f05d1)) (q (w 0x742a1863e83d7 0x115c47d41f383ee 0x83e0528881126e 0x1d4c00984730f49) (w 0x11bc66585c50b7e 0x186c37a82c50afe 0x299c4b685ee848b 0x2204309801b0192))))) (q (q (q (q (w 0xcd412242e9814a 0x17dc49d82e9123e 0x24dc10788070bf2 0xddc63f8114841f) (w 0x1b1c465815b0006 0x2eb429a415b841e 0x56e2fb815a841f 0x56c49b80250bf1)) (q (w 0x227449d8a611196 0x91620c800282b7 0x2112174c25f0ba1 0x1dc001415b82b6) (w 0xa640b3430186a2 0x56c05288810c26 0x211453088cb08fe 0x1e141704167956a))) (q (q (w 0x22040b3857f1292 0x171c00e815b014a 0x59e47d8ab5127a 0x16fc0e586bd1959) (w 0x24a42bf88cb0d8a 0x130c2678a61058a 0x1e1447d867d05c2 0xa640b3868b1292)) (q (w 0x56c05288810c26 0x24f400e861d108a 0xd141804167956a 0x59c19881ea85c3) (w 0x59e55a893d0c3a 0x25243c2838911f5 0x7b40ad82990582 0x29444088450c26)))) (q (q (q (w 0x4520b3c167123e 0xcc41a8800305d2 0x24f4052888102ce 0x945324167956a) (w 0x59e0b38ab5127a 0x147a0f5c01d0c7d 0x17dc28a8c7f06a2 0x17e453088cb004a)) (q (w 0x29444080c5126e 0xb060b3880709be 0x22cc1bb87210005 0x232c1608adf022a) (w 0x17e4052888114c2 0xb060b38807126e 0x256c4a488cf1365 0xb8403b8003017e))) (q (q (w 0x298446580250582 0x2204309801b0bf2 0x201c49b815b014a 0x1bc00140a582ce) (w 0x9620adcb0d00df 0xdb424c839f0056 0x179c2d480e500d2 0x106412b80450476)) (q (w 0x36e06d80028057 0x31aa052c0a51275 0xa015ca450056 0x8643864167837e) (w 0x8665558840837f 0x29211dc10b17f1 0x7453a42578c6a 0x39e073800284b3)))))) (q (q (q (q (q (w 0x22160c01b1649 0x99446242e98306 0x1a8c64d42658506 0xd16356887a8603) (w 0x12821b6c301193d 0x295c46443bd82b2 0x11244bf43cd90d2 0x15d4460441989de)) (q (w 0x246c2be88be883f 0xf3e1e788b888f3 0x120627784491179 0x10645538bbb10e5) (w 0x145427784f50aca 0x187448344198cc6 0x1d12246c2c5066a 0x19f2248c7ab09b6))) (q (q (w 0x20b4375849389b6 0x128643288911116 0x62c4be834d0239 0x8b411782fe823b) (w 0x12ae3798a3e8317 0x6fa25ac5270e4d 0xc5c18c8233028e 0x3c08d8ba4828f)) (q (w 0xc2c1ac83da801f 0x8ce1f488c8837f 0xc5e0c381bb138d 0x3d218cc121116d) (w 0x175c34440f58cb2 0x25429981610376 0x13b4226874482c3 0x113c47f80f502c2)))) (q (q (q (w 0x139c27284c30632 0x586312868081eb 0xd3463180a30e8d 0x2062051c16108e2) (w 0x1da0b0c621089a 0x23fc26f81f30d5e 0x187409080a280ef 0x130c03b801d058a)) (q (w 0x23fc47a8121116e 0x1434428407789ca 0x3d435288b88147 0x144a07ac07711f2) (w 0x2ad20f9c527131e 0x1de03b88f901ea 0x2a2207ac3530d15 0x4fc21480230bfa))) (q (q (w 0x8e06f83091752 0x15fc2e285bf0919 0xfa629780028633 0xa25ec2b119b1) (w 0x5437443bd877a 0x11cc32a84008997 0x14c400144e38c4a 0x13d60868bf889cb)) (q (w 0x38419a830b084d 0x141655b893489ff 0x944126805f0455 0xd061a088ae8457) (w 0x802286cc3d0b59 0x26dc59e451f83fe 0x14963118a3706b2 0x30ea293c9c9184d))))) (q (q (q (q (w 0x5dc001452f8cbe 0x14c667488c682ef 0x24e431182d90066 0x30e15686470186) (w 0xb9c298803316d1 0xe145b240c38186 0x24e2148c6d70522 0x24e2061c2910186)) (q (w 0x24cc09586a9010e 0x21e061830b118e 0x126a061c6070a21 0xa46239833509da) (w 0x56a288c6230a4d 0x29043c781ed1306 0xcc414c862d0c86 0x149e05f85ee82b7))) (q (q (w 0x2fc062814b0005 0x1386270867c8297 0x1da227c44f0149 0xf0c23c407789ce) (w 0x153635784ca8a77 0x132a1b1c3630005 0x11400145518d42 0x7d60fa86fe808b)) (q (w 0x24e4291899912d1 0x32442081ed115e 0x1454517866c8ab3 0x1a744928255196e) (w 0x156433186770d7e 0xcac38f8967014a 0x21040f68619115e 0x198c21645598192)))) (q (q (q (w 0x1564463827b14b2 0x10b60528159057a 0xc1415487510781 0x6dc35888028ab3) (w 0x15fa2b2c53b0062 0x15fa2b4c2050d62 0x15a610285691912 0xc840bd853f0cd9)) (q (w 0xdfa2b4c61d0ad2 0xdfe2b4852d0b8e 0x15a60c181ff0641 0xdfa2bac4ed1669) (w 0xc429d81210ca2 0x15ee22980a486ff 0x24e4138c6af04e1 0x4842b482008afb))) (q (q (w 0xa2b4c0310a76 0x33a42be439f873e 0x16861388c888afb 0x199c24f84c308bd) (w 0x58c0b286e30a66 0x115c07b80030e12 0x187449988f700a2 0x19440ca82c503da)) (q (w 0xc84229874308e6 0x16842bf8ca90b7e 0x15f41bf86510506 0x9c462480a51082) (w 0x3de09080310a76 0x8ea0b1c5a904c5 0xa443d4165819e 0x98e16284188477))))))) (q (q (q (q (q (q (w 0x19b423284490575 0xa0e09187f284e3 0x146a1bfc08b0875 0x188c1a74419882a) (w 0xe0e0198382869f 0xbe221dc61d08dd 0x13bc3e542f98612 0x114e26e87228893)) (q (w 0xe021f2c63307c9 0x186c1f34381856e 0xbce31182f287cf 0x258212cc58b04b1) (w 0x1894141445f8cc2 0x11be00e84b28507 0x1b9a259c6191619 0x184c4b8451b8192))) (q (q (w 0x139e2738a628afb 0xb922c5c47f0be5 0x182428c42e58c36 0xf1631283c48a33) (w 0x15b22c1c61b0b05 0x1894057456d8c46 0x7161a881c4815f 0xc6202ac37100a9)) (q (w 0x142c2c74319803a 0x77e0ef8be88a17 0xd9a2c7ca0518d5 0x18542b9436781ee) (w 0x131619e84c48ae7 0x12e2015c28f0055 0x741f843eb87d6 0x9e6269827887e3)))) (q (q (q (w 0xa8a0b2c00502c9 0x185401d4035806a 0x57e2fd815e8077 0xa9a151c33f0d31) (w 0xcfc11542a7867e 0x12e632e80a48457 0x2922d0c6390149 0x196405245a38c6e)) (q (w 0x16ee32d80a48b6b 0x2921d9c3b30149 0xe8c05243a98752 0x16f62eb80a48747) (w 0x2922afc55f0149 0xee4052455b8ab6 0xeae1d580a48773 0x2921d6c3ad0149))) (q (q (w 0x175405243b5876a 0x129e25380a48b83 0x2922e1c6890149 0x1a1c05245c98d0a) (w 0x173634180a48b97 0xefa052c68d0149 0x53400143bf8cf2 0x53e0a78002829b)) (q (w 0xa2a2c5450005 0x1ac00145418a82 0x1b6036800280d7 0xa06cc0d90005) (w 0x34c00140d181a2 0x32e065800281a7 0xa1b7c36f0005 0xdec001437786ee))))) (q (q (q (q (w 0xd761ae800286f7 0xa1b5c36b0005 0x6f400145438a86 0x7060e08002837b) (w 0xa072c0e50005 0x18c00140d781ae 0x1a6034800280c7 0xa032c0650005)) (q (w 0x13f400141b38366 0x112e225800289fb 0xa208c4110005 0x6d400141c38386) (w 0x7de0fb8002836b 0xa0b8c1710005 0x5cc001416f82de 0x5560ac81548007))) (q (q (w 0x54a0a8c15902a1 0x564077415382b2 0x41e0ac810681df 0x29a0acc15904f5) (w 0xdfc0bb40a78386 0x2540da800c82e7 0x139445e40958a66 0x166c227840a836b)) (q (w 0xca20e1c5c10b9a 0x29a213dc60b12ea 0x174626e805116b2 0x6d22eac5cf0b85) (w 0x5343b641b58a8a 0x12e41d980a48baf 0x179e2688aa48bcb 0x7f41c0814f0659)))) (q (q (q (w 0x91424c414f808a 0xecc2e441fd81b6 0x34c072876c865b 0x39627689c481a7) (w 0x1e1432184cf1171 0x184c00d82bf1292 0x14540664381918e 0xb0c14d889f0f32)) (q (w 0x6c321878f1306 0x1d022f9c8c70c26 0x122416485c718de 0x227c14b85f308f2) (w 0x1e3c4c182c30536 0x7b445c84cf0c86 0x184c00d838103ca 0x11e21c0c63d118e))) (q (q (w 0x1e142bf85f38712 0xa6c16189490d5a 0x171c45c8293113e 0x7b44638613003a) (w 0x17e606d8a968bef 0x17de46385f70911 0x12ec23885f31171 0x190c356844f0986)) (q (w 0xafc4a487850d2a 0xe0446081130bee 0x231c309801b0c7a 0x1e141c488b88703) (w 0x231c309895b1292 0x11e413381948be7 0x1ab446486f50be6 0xe0444286a10d2a)))))) (q (q (q (q (q (w 0x2e7418c4381918e 0x12241c080b1066a 0x1ab44634489918e 0x7de0fb81ea8be7) (w 0x99c44245f783da 0x231c356848884cf 0x14cc22788c08913 0x17ee46384c30992)) (q (w 0x290414d80cd113d 0x10442fb86950bf6 0x17cc0b386a11192 0xe0424484790192) (w 0x91424d40cd918e 0x23121c0c33501b6 0x324446340cd819a 0x1fbc03b88c68913))) (q (q (w 0x121c21883f88937 0x2b9c0f885f50002 0x605a80c5147e 0x3343f783671189) (w 0x171c63840b59172 0x190c3c7870b016a 0x231c30980cd0936 0x146c46441f18036)) (q (w 0x18f404282930362 0x227c37d8a690ba2 0x40f68297110a 0x2b9c6438b270efa) (w 0x260c3688957147e 0xa74321878f0f0a 0x22d43dc8479018a 0x1fbc46386130036)))) (q (q (q (w 0x126c24482bd0626 0x16a41184001819a 0xa5c25f87c30c7a 0xb0c07981e5110a) (w 0x184c09282bf12b6 0x29c0b84085918e 0xfb40a7876d029a 0x2fc1228045053e)) (q (w 0x11610080850162 0x2322042c56f118d 0x227c5ba8085025a 0x1b4438580b5008a) (w 0x144321878f1306 0x6c24d80011172 0xc4c3f788c70c26 0x7c424482bd019a))) (q (q (w 0x11603280028003 0x2b1a042c61d0ac5 0x29e23884e9089e 0xbec5f58277077d) (w 0x3361bb8672816b 0x21f20d8c61d172d 0x24e20f8c8af0672 0xea42e542318682)) (q (w 0x188c20042778b42 0xc8619088bc853b 0xd061d683ab0019 0xfb608b836f07c1) (w 0xfe619a80e1084d 0xee4ab87970075 0x4c00883230dc9 0xcd407086250012))))) (q (q (q (q (w 0x95c2e4432389da 0x9e61508278890f 0xff2196c5a10659 0x17321fec44f0b46) (w 0x14ea244c44f0b46 0x4418449b8062 0x14ee24a8bdc8003 0x54a2fac9c90ddd)) (q (w 0xc9a2fbc32f00e6 0x76445845fb830e 0x180653b83510676 0x303408582110ef1) (w 0x168415483a90782 0x185e00d86428c1b 0x18361a786950c19 0x81c1b487b51161))) (q (q (w 0x7b43c78bb91306 0x183443f801b0712 0x210c1848611050e 0x18361d483de86d3) (w 0x24d434d85bd197d 0x5b40e582130226 0x4a20b6c63d0ae2 0x10660de83090832)) (q (w 0x17241ef85bd03ad 0x106419c84e08ae3 0xa5c421893911f2 0xac445882a910fe) (w 0x330409d46198852 0x89c26184c90082 0x7b414b81210cfa 0x4ee14382a910fe)))) (q (q (q (w 0x25243c2838911f1 0x180414b82c30c4f 0x21fc48e80c913e6 0x180621489390552) (w 0x8c49c8c9b0669 0xad43bc816d0c02 0x24d2011c4290566 0x15f438e86cd0276)) (q (w 0x22c414b83090672 0x1de401180d70562 0x24e448e82b3056a 0x10a4154887f1086) (w 0xe0209dc0230832 0x1824011813b0c32 0x1de2011c4290bfa 0x183209dc10b069e))) (q (q (w 0xc2401181c700f6 0x3fc04188b08047 0x9d4493835908c2 0xfec2388519082e) (w 0x85c3e1842f0506 0x2d0c05986b50e76 0x1e34385838d0dc6 0x11fc47387dd0f1e)) (q (w 0x1431280510786 0x80c0748017000e 0xa1c316845710fe 0x1ca407c838a8167) (w 0x12a43b080f98da2 0x1fc29a88b10a9e 0x146402c808d06b2 0x11341418439005a))))))))) (q (q (q (q (q (q (q (q (w 0x3fc10b87c30882 0x178c35684e9124e 0x130c47380b30c86 0x1431280510242) (w 0x80c0748017000e 0x1e316845710fe 0x1de415787590bfd 0x91407381a902e2)) (q (w 0x32b2059c36f022e 0x14342cd416d8b6a 0x71e12b85c10b6a 0x1ba20fbc54303ed) (w 0x3dc67d42758d5e 0x11e40568c148567 0xabc13683c30062 0xe061598121055a))) (q (q (w 0x2420182030dfd 0xc423c853f0a5a 0xab4157826d0786 0xfee15983810242) (w 0x6bc12082730b91 0xab415586070c06 0x6bc2e085ac835f 0x9b427680090c0e)) (q (w 0x11e42268121055e 0x312464483c30062 0x6be15982ad0702 0x100c2e683490939) (w 0x113400481af0b4e 0x180c2fe8c8909da 0x11e405686090c0e 0xabc13683c30062)))) (q (q (q (w 0x31241c08121055a 0x13b42b441af8566 0x9b41e1803108f2 0xe0409082ad055e) (w 0x24e435582b3035e 0x13b436d41af87f6 0x13b44d385048483 0xe040d786af0d62)) (q (w 0xc423c84030f86 0xabc13682030786 0x6be1598121055a 0x2b8a136c44f0b95) (w 0x145c1354273855e 0x28a159c1f90402 0x1722051c48f0806 0x17ea1c0c3a90b42))) (q (q (w 0xbea1dac4b9076a 0x8e40dd43fb85d6 0x66220cc3d907b6 0x4a40d981c10492) (w 0xea42d085588253 0xa341058b568333 0x1b40bb404b8096 0xa3615583b480db)) (q (w 0xed625c82570b95 0x332247c57b04ed 0x72c25a40cd8822 0x6c25544b589de) (w 0x145e1d185c88957 0x10c422d87570865 0x17e290805f07ea 0x5420a7c2b7029d))))) (q (q (q (q (w 0x3432219c5330372 0x92222dc61d0362 0x172c1ee8519894e 0x15661438b008a43) (w 0xc9e1d1835d064d 0x45c1d1835d07b5 0x1e403b896c8ad3 0x16f40e4457d8036)) (q (w 0x178e1d986d28b4f 0x70a196c4b90659 0x19c20e1c2570b6a 0x20122fdc61f06f6) (w 0x10442fd45fd836e 0xecc1fd832e8c03 0xcbe2d084b9065a 0x652191c44d0645))) (q (q (w 0x24e2076c4b901da 0x2f8408d43fb8c3a 0xcd421d84328237 0x17042e64433858a) (w 0x180e5af86648877 0x12342bd84330e85 0x15fc0bd820501da 0x21c40140ed8dea)) (q (w 0x4a6184812882f7 0xc9a102c5b5154d 0xc9e45782970972 0xed20dfc3a3037d) (w 0xa340dd83dd0a32 0x14ca1dac0330746 0x47622780a7023a 0xa840a3838f0435)))) (q (q (q (w 0x86e274811c828f 0x2a9c2da85c10911 0x13a408e844d09da 0x676253819c871f) (w 0x3cc07f80a71249 0x16d419189548867 0x15c2191c0e1066a 0x54a246c2570682)) (q (w 0x27d4197848f0216 0x3bc0ba84b90562 0xea41ef83db0b42 0x54a077c1cb0612) (w 0xca4253857b08ea 0x12e415585cb0c16 0x2a9a194c62506b2 0x13a409e432f889a))) (q (q (w 0x4cc5018094827b 0x1940bb80450196 0x13b42e08b28812b 0x32e2e18533089a) (w 0x14662dd85b51669 0x95c2da85c10b91 0x249c26788f88ae3 0x90429945a1889e)) (q (w 0x181c13b42418b42 0xf722d0c429094e 0xc3a30cc11700de 0x187e1ef83dd0066) (w 0xa3403e83171605 0x187c0dd84b906b6 0x22c45bb838a80fb 0x187c03e8a19033e)))))) (q (q (q (q (q (w 0x25041f283870c32 0x1e3c4af875b0da2 0x134c07f86430f06 0x129c2278249124e) (w 0x210c47381210a9e 0xf7203ec89b0c5a 0x472146c11706ba 0x144a08ec4e9089a)) (q (w 0x11cc0728bc102a2 0x5da18bc5bb09da 0x194022838b975a 0x1962d1826c808b) (w 0x23da136cc230575 0xf9643e891b085a 0x24cc43e845711ed 0x83c001442d9082))) (q (q (w 0x121a107c41102ee 0xf240b744878b7a 0x11c465f4513893e 0x147460786168c4b) (w 0x30da315c4d70192 0x95c305463581b2 0x1efc449849e8c6f 0xf6a30ec61d1322)) (q (w 0x63c0a4463986ee 0x145c2e583db07b2 0x52625c83a306ba 0xd614280350311) (w 0xf641f081c10681 0xd040d983da8313 0x246c62085ea8367 0x29cc12141c18cc6)))) (q (q (q (w 0x14e417585e4850b 0xf661d4863885d7 0x4d21f0c4b90a2d 0x13943d5411f823e) (w 0x4a603781288a2f 0xc2c01983730d71 0x6cc12443738706 0x626037818900f6)) (q (w 0x168c2dd855b0b95 0x8162dd82048367 0x39c2a083ff015d 0xcfc0c584b0815f) (w 0x131c2348602867f 0x1784223820e8707 0x3340e0858b187e 0x33623f8377022e))) (q (q (w 0xa8c33d85d904a1 0x1c7439587a10e26 0xe4432586310e2e 0x2161af8084841f) (w 0x193452482110c5d 0x145a151c3070552 0xccc03743ff8a8a 0x2b43b643338662)) (q (w 0xebc3a58324815b 0x175a0c3c1870152 0xc960bb817100d2 0xeda123c2c5048d) (w 0x12640b88069029a 0x1a64aa814f02ee 0x91a082c1030209 0x53e1fd8939082a))))) (q (q (q (q (w 0x9b2123c01510f5 0x2a9a136c67109ca 0x12420943af87d2 0xf161e2887e87d3) (w 0x44c0b284bf02d5 0xca20b2c30909d6 0x1a8443d416b8746 0x2f40d080348653)) (q (w 0x179c50c8083024e 0x1b443c1895f01fe 0x1d1a01ac0510f1e 0x2f631082ab0972) (w 0x12e416f825b0c15 0x32b2093c6210556 0x280c1c385ff0ae2 0x14d445682790af6))) (q (q (w 0x95c093837f1246 0xd3430788970d1e 0x45c0b881770c42 0x1a8412280e706de) (w 0x13404141a18d46 0xff4053840701e6 0x257c52980351246 0x18b432180510f06)) (q (w 0x225c3ea88f5115a 0xf0c347825702d6 0x1a8435180770c1e 0x13610c83290342) (w 0x147c60a80af075d 0x6a421f828b0ee6 0x5345bc408381ce 0x3fc2cf88af0556)))) (q (q (q (w 0xd340b889250282 0x18843498245022e 0xdbc04180e71132 0x17fc0b6860a8107) (w 0x15ec50183c9055e 0x5c41bf8535094e 0x1a9c122811702ee 0x20c12b81271266)) (q (w 0x20e310836f01ce 0x80460a84ed1785 0x6a421f828b0ee6 0x18dc1408204815f) (w 0x336c0748379055a 0x2be310865f015e 0x49e1a4843b0349 0x100c60a8a8f0f86))) (q (q (w 0x188406182df16ca 0x127a061c0af04ae 0x16341028141889a 0x2cf455c84750c16) (w 0x95c31080c3029b 0x78c2de819a8187 0x81c0e181a1997e 0x336c5ca81fb055a)) (q (w 0x2bc06181a58162 0x249415084d10c66 0x23dc1c788af00a2 0x1884353843302d6) (w 0x24cc12b88990242 0x32b414187c2815f 0x188430585bb040a 0x1d8403f80f88187))))))) (q (q (q (q (q (q (w 0x153c25384a9001a 0x16a42e58487002e 0x15c406184670c0a 0x95c31082dd0796) (w 0x1442198359115e 0x30e31988f709a2 0x305421381271379 0x95c3038b650596)) (q (w 0x32b43f987c281f3 0x188431b85bb040a 0x66c2ca81e284f3 0x9e430285c9090e) (w 0xb7406183cb0ae2 0xcc12b862101f2 0x95c44c814d06b2 0x1884090838f124a))) (q (q (w 0x24942688633034a 0x10cc47b838f00a2 0xd6445782a10d4e 0x95c49980af0066) (w 0x21f444c80831896 0x4843108219009a 0x15bc35089a6809b 0x2be3558c908107)) (q (w 0x134298804d0105 0x30e34a8934809b 0x80460a81830ae9 0xd8414587790a3e) (w 0x146207cc43f0c42 0x1de4139860b0502 0x1ab407c80e906f2 0x24d421f80c304ae)))) (q (q (q (w 0x21fc310865f0066 0x53660a827281f3 0x9140a68c510165 0xdbc07389350d5a) (w 0x11cc23d40b38c42 0x18842dd857b09da 0x121c2538098829b 0x1c302853500ae)) (q (w 0x1f0c24c849f0872 0x2cd46568441089a 0xf441e583d30ae2 0x210c31082df05ba) (w 0x95c0a688f90242 0x249c2a78b6e800f 0x1d1c10385cd070e 0x16d40e185c10ae2))) (q (q (w 0x68202bc2570c42 0x249c07f8b95040e 0x1de402b8b35023a 0x1c05880e901aa) (w 0x24d43168621029a 0x210c47c805100ee 0x5ac45882a10242 0x1272003c89b04ae)) (q (w 0x3a43e187bf024e 0x181c30482730806 0x1e12b8621000e 0x15c06a81411669) (w 0x9cc3bc85a9029a 0x1c10181fb0b1a 0x30c12b89350d5a 0x226c31080f90166))))) (q (q (q (q (w 0x340c464400790fe 0x13449c800700af 0x280c09b8536800f 0x9140b8897700d2) (w 0xcd431080db00de 0xca443e404d8396 0x2662cb81c280d3 0x18842c88cad038e)) (q (w 0x36e35288688167 0x1d8a07cc68f1005 0x6a416b84eb0406 0x188423f89b90ada) (w 0x15da08ec30b01c2 0x13ac27a41219372 0x4de3478c9c824f 0x80c0fd85a91335))) (q (q (w 0xc2c09b83f9066a 0x1c31080f901c2 0x2abc40140f980d2 0x5063518c9c826f) (w 0x15b42d482cf0c15 0xcd40b5c20303f6 0xc2c0a083f90646 0x11fc07c8257026e)) (q (w 0x1a603480070c42 0x221207cc68f0255 0x14c209bc8970d5e 0x22c2034c0690106) (w 0x3cc1ac822701c6 0x154c2b681e50082 0x1a5c19a84ff0c8a 0xc2c42180e108fe)))) (q (q (q (w 0xcd40b584fe81c7 0x38c12b86ad0646 0x11fc1e28935050e 0x21fc421889b0c42) (w 0x16440e38cac81c7 0x1094464416b8c42 0x24e440280e302e3 0x12f2003c00700d2)) (q (w 0x123a034c62108e6 0x5a412440e38b76 0x696194887e8343 0x1a3c625421990fa) (w 0x11345f0845484f3 0x18846668b290a92 0x38c2b886a1195a 0xc1415482fd0d46))) (q (q (w 0x18f41d483c10422 0x32b4197849e8507 0x80c07185a90ae2 0x24cc66d85490d4e) (w 0xf0410886210506 0x86413c863d0752 0x4f408d4283800e 0x48c22681750a92)) (q (w 0x6ec59a8cad0c1a 0x1884356857101c6 0x844109893505fa 0x30c31e83a90782) (w 0x4ec154830502fa 0xea41e082fd0422 0xc1414189390186 0x1c10c82a90c7a)))))) (q (q (q (q (q (w 0x2b606a80ac8237 0xd8c200825b0ec9 0x18840738245053e 0xc840c187c281ab) (w 0x57c4284123995a 0x53409181ff0b6a 0xaa431e865f015e 0xa740b6849e815f)) (q (w 0x1cc289413b8c42 0x18840168059011a 0x129c052408d8806 0x166c10982f5001a) (w 0x110403182170b82 0xd3420582dd011a 0x91409d86050c42 0xaa431e814d01ce))) (q (q (w 0x11d42d484fb0806 0x39c12280d50276 0x18e154863d029a 0xb40e885f700b1) (w 0xc841e384470152 0x17942538152805b 0x100c01685c11806 0x100423a815f0b52)) (q (w 0x41c25c80bd0766 0x18f40a6862105be 0x2b2016c0630552 0x1134190405981d2) (w 0x16a414e813b0b6a 0x1a8c0a6802d0406 0x164154863d015e 0x1002016c53101f2)))) (q (q (q (w 0x16631085bb08e6 0x66a031c26f0245 0xd8c65f85bd0b82 0x39c12281a9069a) (w 0x129c2e5408d8c42 0x12e405e83b3001e 0x1a8c04681a9020e 0x7ec0f1805900c6)) (q (w 0x3e31e82110552 0x12e41d98c791749 0x32fc16985bd0336 0x32b422686c50072) (w 0x16431e86210026 0xaa410881fb03c6 0x17043278cbe811b 0x1a8c007808d0b6a))) (q (q (w 0x7ec10880630c7a 0xb429882a900b2 0x33a4626400f81f2 0x7ec2d4829d0646) (w 0x3c070834f1876 0x46c02b862101f2 0x2002003c0070432 0xd1a007c8970afa)) (q (w 0x30c49c402d8cc2 0x7b45c8405784f2 0x2031c84300b3 0x1a84374408d851e) (w 0x2be15e82748153 0x22b439a84b90c15 0x3561878188817b 0x3a640180f7118d))))) (q (q (q (q (w 0x3a07cc0ab02a1 0xaf406a800f8d42 0x15c3d182bd0152 0x7b455540a9800e) (w 0x91410d88b7177a 0x1e8c00783530c42 0x2a40a0800700ae 0x2a63528000801f)) (q (w 0x210438f805118bd 0xaf406a8079017e 0xe3c49284d10866 0x200c47b862101d2) (w 0x7b40288558817f 0x24cc05f884101ea 0x1e8c007880311ee 0x3e0a0800700ae))) (q (q (w 0x198c00787191131 0x2fe35088de801f 0x8f2007c00f11c6 0x10fc33a83b7092a) (w 0x171c00e86210dae 0x7434b857e820f 0x314c0a7411b8b8e 0x48e007811b0256)) (q (w 0x21ea09dc695112d 0x4f647a883f0356 0x53e23984e903e5 0x7431086c50bd2) (w 0xa6433e4153858a 0x5b641f887b05c2 0x4ec03b847f0d2a 0x1e1a0d4c123036e)))) (q (q (q (w 0x39c16e41ab803a 0x22b413281af0e66 0x188441f8923118a 0x6dc188890b0d2a) (w 0x6a40d5812302a6 0x6ac09b80570d2e 0x39e02b86970352 0x2b42858c7304cd)) (q (w 0x39c0fd82030b52 0x1a5c16281a90356 0x39e62980ad80ae 0x69c023872d054d) (w 0xec419b8a810e4a 0x24941c880ff09a2 0x21f40a5814f115e 0x6ac47b8a2f06be))) (q (q (w 0xb142bf8195019a 0x3124095880301ce 0x48c05688990fb2 0x326a023c057003a) (w 0xe8c20c40ad801e 0x3545ba830f1162 0x1e3c4c18333057a 0x232403b862d0c86)) (q (w 0x201444d861301ee 0x1c2c0314123801e 0x48c49a86430f1e 0x184c05688f900ee) (w 0x201444d80070c5a 0xf9a031c047001e 0x2b62e38201020e 0x2b435680250dd1)))))))) (q (q (q (q (q (q (w 0x21ec1b8845a820f 0x1d603a8123803a 0x225c03a82bd02d9 0x1ab4083886d08fe) (w 0x23140d7814c80eb 0x15fc12b81230a0a 0x5441bb4107803a 0xc740c980ab10d2)) (q (w 0x5342e58743035e 0x15fc0ca8aed0af6 0x1abc13340ab803a 0x95c08380ab0356) (w 0x3e2083c01d032a 0x5342e587430326 0x2141bb82bb0af6 0x41c15e80f704ce))) (q (q (w 0x6542bf85c50b7e 0x7403a82c5036e 0x95c007862100c6 0x97c3204063808e) (w 0x3e649c801d06e2 0x11cc3598a2f0afd 0x3e446381af0e82 0x11c12b887d1266)) (q (w 0x18c49c801d1006 0xddc0e04047801e 0x9407cc42d003a 0x200c02382bd01d2) (w 0x3c23f80631272 0x237c35788b4808f 0x239c07381a90356 0x18e02388e3001e)))) (q (q (q (w 0xa640a589850ec1 0x41c1dd861301ee 0x235c19885c701fe 0x6542bf88cd00ee) (w 0x18c03a82c50436 0x1fc4443801d0c5a 0x3c02388e311ce 0x34c192400f8c42)) (q (w 0x13a40c38039073e 0xd540158a45048a 0x188400083130662 0x30a01cc2bd001e) (w 0x57c14e40478d1e 0x742bf4063803a 0x188402a809280eb 0x1d040d788688127))) (q (q (w 0x30e190847309c6 0x1d42e285bf0126 0x15c31e84b70d2e 0x2dd44174075801e) (w 0x190c3c789830a4e 0x65403b8adf06ee 0xb840008697058a 0x46c03a80f70c26)) (q (w 0x7425b847f0c52 0x7b42bc407580ae 0x24cc012814b05c2 0x4ac02a88f710fa) (w 0x12dc03a88411892 0x3c310847f00ae 0x7e4137801280eb 0x11cc2d482810422))))) (q (q (q (q (w 0x14f435080bc8127 0x7940e982010b52 0x2f665686210b22 0x113415a8be11535) (w 0x23e459a87791636 0x260c38580bd1086 0x1dc0f286430f1e 0x6c31e82010b22)) (q (w 0x188465681d3000e 0xe4c3508b34817b 0x38c2b880bd0306 0x1d400783a90602) (w 0xe205ec0070f46 0x3dc05e88c9189a 0x16545d54039800e 0x181413b8381094e))) (q (q (w 0x260c15f80b1093e 0x11343c782970d8a 0x3ec1be86431482 0x18f42c8807703ca) (w 0x32b4310801b057a 0x1d407183a90ae2 0xdf410b40bd801e 0x260c293835c81a7)) (q (w 0xfc3c7800b115a 0x2aac35088f50c86 0x6c1a980bd00ee 0x162005c0f70f46) (w 0x23e449a864313ba 0x249c26988430036 0x34c005844d0d8a 0xc040718571195a)))) (q (q (q (w 0x1d400786210752 0xe400387a3057a 0x1c07b8039011a 0x3174181400b8a96) (w 0x2c404f88af144a 0x127c12981e50972 0x164402880930c16 0x23dc5f9844d0502)) (q (w 0x15c41008aa7195a 0x188464e80e31786 0xea440188410c7a 0xe603a800f01d2) (w 0x25c45268229064d 0x1c143878949049a 0x24cc02c85b9050e 0xd4c15e88f7085a))) (q (q (w 0x3a401c884103da 0x1e8c00589391006 0x239a005c075000e 0x2c01cc8e3017e) (w 0xfe35681228017 0x3c00580630689 0x17142df80c280ef 0x12dc31e803f00ee)) (q (w 0x342203bc00f0016 0x138c046c5c50b7e 0x1884055857f0552 0x18a055c01d0c7a) (w 0x1dc43e84e3145e 0x1d400584b70156 0x1ab409e4077801e 0x116c09e83768157)))))) (q (q (q (q (q (w 0xaf401286ad003a 0x2f600584b700ee 0x26d405182b30dfd 0xcc417081eb0b8e) (w 0x18f4310847f0002 0x115c3a240a3803a 0xddc2e28ab70e9e 0x740ca857f091e)) (q (w 0x28c1d48571004a 0x2f407c40bf81ee 0x3dc0518025017e 0x2c25b8077057a) (w 0x2e23f800f00ea 0x3e31080e10a5d 0x1ba203ac86b000d 0xe400340778d2a))) (q (q (w 0xe8c1ad8520800f 0xa4405940398972 0x1cbc16181e50162 0x2ca051c00b0c42) (w 0x43418b8b2904d6 0x29c22781610222 0x190c26780fd08e2 0x188405189490f0a)) (q (w 0x1bac00583350036 0x14ca051c8ad11ea 0x28a05ec57b09da 0xe405e86a10726) (w 0xcd40e5804d06aa 0x13612b800b0d46 0x117c016808f0741 0x2a2016c62108e6)))) (q (q (q (w 0x13435183350056 0x1e8c02b800b0c42 0x28e64d804d800e 0x2cd2054c1cb0071) (w 0x1de205fc18303fe 0x2cc0fc858d02c6 0x72c05e80bf0402 0xcd449a86af1192)) (q (w 0x2c310804d0146 0x28e64f804d80ae 0x8d205fc6a9118d 0x2cc0fc858d13fa) (w 0x72c05e8bc30402 0x2fc00583350c42 0x13449c80a31266 0x1a2c41f404d80ae))) (q (q (w 0x1abc2f940a3912e 0x113417b40b38dd2 0x32b425380d3001a 0xe8c2b885cb090e) (w 0xb425c86210396 0x2fe0058257066a 0x2fc01582750001 0xaf400583350c42)) (q (w 0x2fc015800114b2 0xcd402680570c42 0x1c15e800b06da 0x3cc54880ca817f) (w 0x257c49180a7089e 0x28c33e8717099e 0x225c00d883f11ea 0x1bac19a83530d42))))) (q (q (q (q (w 0x70a051c00b0396 0x9043668771040e 0xce45268bbd0e3a 0x24d442188b103da) (w 0x72c19a80a31136 0x16f431240a38016 0x129c2318497001a 0x14cc2948cad154e)) (q (w 0x199410385150386 0x1b24366879b0ee2 0x16e407a86490e3a 0x24cc42088af0462) (w 0x2f405189391132 0x13412b86210396 0x1c3d1800b066a 0x3602b836d017e))) (q (q (w 0x44d080af0001 0x3401580011a06 0x18841b68335000e 0x2fcc0e7400d8016) (w 0x504011402b8612 0x13600680570016 0x42c08782eb0321 0x1a425c85e313ea)) (q (w 0x59418482570562 0x28e1d486210016 0x7b414d833900e1 0x24e442188b1124e) (w 0x1c02680a30282 0x34310800b02ca 0xc240d0404d80ae 0x38415240718016)))) (q (q (q (w 0x32b40fe807101de 0x38c0e5857107be 0xc241d4804d066a 0x13600680570016) (w 0x24c28f82e90401 0xac403484b90c16 0x2034c2570c42 0x1d45228071884a)) (q (w 0x1a4522800114b2 0x15c005800f00ea 0x1c2006c04d001a 0xa3c0008a59051e) (w 0x1e026800d000e 0x15fc34f800d804a 0x3e00385c7003a 0x3b465380ad0165))) (q (q (w 0x7dc005800d001e 0xdc408e400d800e 0xc642c381dc801f 0x2c34b83350afe) (w 0x1a026c007003a 0x13843a2403f807e 0xf842d58c230e9e 0x95c1af83a3005a)) (q (w 0x1d1c14b800b09d6 0xfc1708621003a 0x134006847f000e 0x15c418f85ac80d3) (w 0x19bc29f82bb0b82 0x74310866d17ee 0x1d612b800d000e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,105557411725365),(1,8117414157133414498332),(3,2064597),(4,128657491853445),(5,1745048),(6,1744940),(7,9335011874132683071574),(8,128657491853459),(9,128657491853475),(10,116560380239984),(12,2804112281281264459785),(13,974901),(14,2072827),(15,9224480056517957427347),(16,7047484989208865742996),(17,76169447903176942798471212),(18,16980123692),(19,14228562032),(20,9335007363931959066720),(21,74356059205296690914427000),(22,9076784491345045053593),(23,89070240825351),(24,5704785945),(25,106115557138476),(26,2311097570799033020492234956125392393332661763586501320710),(27,20937876472523666272633334267837341721),(28,74356059191773245836361772),(29,1032479775680781205898776772628),(30,15348019858490175815705),(31,959372831622963252),(33,954846691939754005),(34,552187755378171936425761931292),(35,16912474233),(37,27039040372569105331368692330046795368808461680644),(38,14295228537),(42,1139544859096834229),(43,2064511),(44,89464679944435130163339289),(47,157909795787474049317704496494017125785620),(49,1139540462392500405),(50,1126018117094326368),(51,3166831053069703132748883200831401373210902534),(52,7933059324531159539809),(53,112709405286428),(54,66498484090639526333349916),(55,106115556016156),(56,1135012667334295605),(58,71334482508008119906754686),(59,105565196902521),(60,93091900318792670742028313),(61,106114751537196),(62,343041682001644177465849723545342452269081),(64,427415755685924351888863206407067406483460),(65,12885926009),(66,1139531666299560123),(67,99516070953004),(70,76473782570681814734291122),(71,972894631594500229),(74,299479723521313070058705984032194209087516),(76,129205971959904),(78,124824727087445609443172371),(82,9224480053219892379774),(84,74356059191769397545664556),(85,6641372855419684495385),(89,105565196853345),(90,40877655553599376166687263162218340479),(91,84628054382817221684649992),(92,102762974726248130400198675),(94,8080646798913022443616),(102,9335011874128588963868),(104,99515802738716),(106,58337386221980192222838812),(107,84122639835164),(108,99516071190556),(109,864790092891234356),(110,999917878492004448),(113,986394433548173408),(114,9002997515050206527584),(116,105563317796917),(117,1139539363417227360),(119,5111645120290382867976657230471197),(120,1139548160517480629),(122,93091900318792670742159401),(130,1764733060227308270370662765346820),(132,10256777044239291965458),(138,16980345020),(139,106113677393948),(140,819742003801809042),(143,4340891272127942952887952855941256),(144,73751411801025941955838072),(147,64987621946008172418457732),(148,869295343664463900),(149,12885942392),(150,139094663725084),(152,1139544861982597307),(156,125732454532869607089537049),(157,100064081944630),(162,2150123604822501335320604474130436),(163,1924905700249282627925939144232148465575876016908993167366),(164,9076667381809868161052),(168,837756402512576541),(170,981886983751221277),(172,7084401006900702191645),(173,3914973031413908349896864662200361),(174,703177749821822150881258446868),(178,9002979499001087713433),(179,88520954478620),(180,7969822202790015131801),(181,71334667097054843168391294),(183,8117288053044910587932),(184,138551351017593),(185,8117508748119154786332),(186,11879571501),(187,8117414157133011845148),(189,99513855737880),(190,869295895300423724),(192,66195773011394296397307959),(194,1396168114978594847),(196,869295891608338460),(197,1825605051164074658084740332044292),(198,12544348967910376710169),(203,604172472168369241218740330644),(204,869298094457921662),(205,1053944579064422445),(206,57429880105955486069669984),(210,138550545686580),(214,57430765657756865496383608),(216,139102919499964),(217,120410953203838),(218,9335106465118758109212),(220,88521357598816),(221,106114550341728),(222,106113677860892),(223,7121285485098746191998),(225,129203757367392),(226,90673605782064157847527453),(227,1062978717964746878),(228,95668317397088),(229,106113677860960),(230,106113677795424),(234,128451984121095870547787811),(235,97318457180205),(236,869297544701878316),(237,1256562576193060930),(239,619044377583589447494807117987),(247,2150158270166174178968100162125830),(248,837768494790975533),(250,76473228943144432673259565),(255,15906725932),(258,138002400526456),(263,28226666622098745635295361664180000732718429347846),(266,100067236438178),(267,76171329700784084413087789),(270,37782178872765186451062813),(273,8523817000),(277,3345258796717257054352151905022835399761985542),(280,1135009368732311597),(281,1135023667216056444),(283,1135037413930401837),(284,106114751782956),(285,9335007330946006122548),(287,1053944579265749037),(289,51509978324425546537373823031492870148),(291,116556353634356),(292,106114751643692),(298,102762974726247580644745236),(299,2023550),(300,16980082853),(302,8154023897059201384501),(303,16980467900),(304,116556756361300),(305,76473192162264970455056480),(308,14610105065593773359110),(310,42041906578239129835515478217026076700),(312,344407298688934952218702951931161562841132),(313,1135006623913246844),(315,1126021965586817150),(317,5071211541164617170905577760972978),(319,3791284592382695815196468235783234518427762694),(322,3457018419703085991618324297126031295594569744),(326,7121298999197236461596),(328,9002997513396912554080),(329,16980074540),(330,163424709428498568361369796612),(334,137453047832757),(337,64986847178268870487834688),(349,5071211541165355067697820354396340),(351,1387141674136010772),(352,100067638714487),(354,139103053717600),(355,180759195041015678651917811721),(356,139102986395692),(363,846777897163456660),(368,1139456889307177005),(370,9334921798841600778324),(371,815240603264786552),(377,1126035160867184803),(380,869295344537821337),(383,262470491963644302907209203716),(384,16912425057),(394,124825944829290444594233394),(395,40545957108654971854806713810421547037),(396,1139530566787604576),(404,98964436099124),(405,93091568020693064557502484),(406,130854434562174),(410,119311307055200),(415,3501389874567060249096647131080455616362233860),(416,106115691053182),(418,98964167467060),(420,122610379333728),(421,227807566732857313112659238932),(423,100617461899397),(433,103916399665180),(435,732918535865579577511902519321),(436,343036697193764086867957451657501974536237),(437,139100906020892),(438,2064481),(439,106115557138460),(441,76171329516123852421169196),(442,5131927531705061904396993064935462),(443,139101174472732),(445,139100905971740),(447,1712269),(448,1126030761679839358),(449,20771662175345689523844295110133579836),(450,6936804533562298638380),(452,1693419986049638453),(453,552187755378171936426433806364),(454,589383682495798378569314784425235984842756),(459,1139516820878991404),(460,1135006066237988909),(461,824258248752439443),(464,120407396073604),(465,106115691405438),(466,139102986395829),(467,74356907723997784650727572),(468,106115691372670),(469,106115691307134),(470,106115691176062),(473,105015911309438),(474,7121285485096464023596),(476,105015642808446),(478,1053963817161850908),(479,7084410014099555205247),(480,9076667383459068944550),(486,76170481051470903827701824),(487,116561118691400),(490,1022576255735541137062188507191),(492,76471679362600694675652636),(496,1108016363170390142),(497,89070240825411),(498,4300331404983765934094430117404701),(500,99135164164157825475747845),(501,3911155618682440302596),(502,7121271974300937355292),(503,109412279795844),(504,9335151485171845038144),(511,9335106465120100450332),(514,116561924366468),(516,12581102844469347541017),(517,1753287),(520,139103052759068),(525,309511609325629358112036331545),(526,9334921800490868220000),(527,963886881375977558),(529,824256599753523363),(530,16912425025),(532,869295345343078544),(534,810713906644492313),(536,102762974708232082422341652),(539,999917875270647904),(546,855785096552530070),(548,1139531115201470560),(549,121509792972828),(551,122609975935072),(552,14027423888),(553,12544200348022356516869),(555,34154847867463557793947673),(561,114912723607648),(562,1139544861982548012),(567,1139510765376946229),(572,14228652116),(574,981902380739747986),(576,9335106465118758371392),(577,12544200349672429617172),(579,137451705589886),(580,1126030763155767392),(581,14228562004),(582,75564984997877077337161773),(584,8634058127776760668249),(585,299607181874223717275201282089),(589,14227611673),(592,524942798423038874101536440365),(594,116556622143572),(595,122606217838688),(597,4464494904794943881241),(598,119311441272928),(599,8191345272805987057760),(601,11363577188362450542621),(602,9335038907825880506464),(603,16979787800),(604,16845856894),(607,101167352012950),(610,37783211994021603576291348),(613,116561118437488),(624,299610808651682561162725400617),(626,139103053766684),(627,84629271813875194875027476),(631,139103053766752),(632,119311374647393),(636,8377477000597060416286307802914836),(637,116010624786578),(638,121510732496924),(642,130306758639728),(643,15975119083354485661716),(644,1108019663718801586),(646,9224444023324234137767),(647,1108019663450030235),(648,6936804533563976523896),(653,15385147555811403669533),(658,869297544567660664),(659,11363433064927097757721),(660,990910679237263456),(661,999920078052491360),(664,12885926008),(665,999920078052130912),(666,999920077515260000),(668,1004422578033639521),(669,121509726691477),(673,139103053717532),(675,1693419988264329241),(678,116561118437441),(680,116561118470265),(682,16980082732),(683,299617156397791854489147514905),(685,122610245099646),(686,1139548161054449760),(687,122609976205438),(688,999917878290677856),(689,1139544860908814523),(690,139102449238081),(691,139104060137653),(692,7121285486745731465244),(696,15772139646),(697,1032479775680763189848315240468),(701,122610244370528),(703,1139548160517644384),(704,4612231000715100921881),(705,1139516820744773752),(711,623988277804180847515549540405),(716,74357756449884256280567958),(720,58337423020893298431606880),(722,124826092376219787239112746),(723,1076448831896272992),(725,9335128990813343154363),(730,16846250110),(733,16846119038),(734,16040452222),(736,16040943742),(737,130856783429758),(739,16980484140),(741,1126035161672564862),(742,1126035162746568830),(744,84627943648301887720202260),(745,153826074712310752356334116195437035700228),(746,122058542399599),(751,9297974255402750197884),(759,11363433064927097757716),(762,76169263440255200305234044),(764,9003002018100078125084),(765,1139548159443640348),(766,83571205996568),(768,1139548156825698332),(769,20771662175345689523848798710364930108),(774,7121271975400449507454),(779,1693419988130136117),(780,7121298993144553373724),(782,626473226376195468948147830932),(783,58337681378905767252525100),(787,11401222812836442054709),(789,36574286124863529807020061),(791,7084364964907732607040),(794,9002857885317668741148),(815,12148056108),(820,882805041156464749),(830,36573252940544623472123945),(831,36573252940547922208333865),(861,14647012050793696116740),(864,126033652970105136648265733),(868,3449141),(869,129660319644891343849947155),(870,3481897),(872,3547417),(878,4949452701291341560526097938292786),(879,387348603703902224),(880,3481969),(881,3514697),(882,604180029024783584518598705284),(885,102266795630643),(891,3547421),(892,14227767348),(895,139103993102500),(899,11400596804790783705136),(901,3547433),(904,19276098118579677124379543765635989516),(905,3481901),(906,3547437),(908,100063947726902),(912,4464494904245188010009),(917,3383611),(928,139104731414706),(929,1139532766214004890),(930,128657491853384),(931,1126034061691363506),(934,299617157098745611293919879193),(935,128657491853352),(939,3449173),(941,3383639),(950,864780198695960640),(952,10920981427534025793574),(953,89070240825464),(956,1134996176338190460),(972,544986138285875220),(978,1126034061355573411),(981,1053962173800874068),(983,1396149973036736550),(1081,1053962173263806516),(1095,1053962173263822902),(1107,1053962173263855674),(1118,1053962173263904832),(1132,35061136435335603819823124),(1151,116556353445913),(1188,3416373),(1193,864796144299327633),(1195,3416405),(1197,11363716799950899027988),(1199,3383607),(1203,3514709),(1208,93091568025196665124528169),(1211,9003002018649833939091),(1215,1053962173935091798),(1217,3547445),(1224,1139531116543770772),(1242,9335106465120168443968),(1243,9002880406064584663187),(1244,9002857885867424555155),(1247,12544330953511867547668),(1252,103366442524835),(1253,1135009364772757533),(1259,11363739315200122454036),(1271,14228553845),(1274,9076667381809868628118),(1278,959355791340642424),(1293,2535603290470436162648534027829268),(1303,139104127500408),(1304,1139548159443738805),(1305,9002880405515030405284),(1311,11363577188362316185625),(1312,4464508415593826107428),(1313,126033911292098154030465044),(1318,11363716799401008930857),(1321,11437512782895236112425),(1324,16912416833),(1332,84627943648301887787311124),(1337,10920981423135710715909),(1339,1135012663307706397),(1347,12544339963460102823956),(1354,11363716802699946532884),(1363,128657491853432),(1365,8389599272),(1367,83571273310232),(1373,287218109226208720308769423380),(1374,9224480056517621768355),(1375,9298154428528259072029),(1382,66527970402389),(1387,299616551750428123834691788820),(1391,139102986444987),(1398,1139541012483833908),(1399,102762974726248130400165907),(1400,742796666782169733297973993489),(1406,589409938217299365422155580590344194170888),(1417,99517815881782),(1419,9002880406064719110292),(1425,9002880406064719110308),(1427,11363577188362718978073),(1432,84628054184644544429195281),(1436,11437512782895235981337),(1438,99516876472440),(1441,10920720216006859235363),(1448,968380035307593881),(1449,7010591510956178702456),(1453,139103993299132),(1456,9224480056518225862803),(1458,99517815881848),(1469,13872496543863466008649),(1472,36573142318630824996937764),(1487,3394597273063037247507),(1488,9003002018649968648388),(1489,103367511432038939215175750),(1495,841834288809837219203554377733),(1500,299617157098781626345097314340),(1506,777463219196379063835288641562),(1509,7969822190145161576581),(1531,1139540462795399294),(1536,9002839869818506780819),(1546,990909028023566469),(1549,102762089264516544363667481),(1551,9335106465120168362038),(1552,954846692007223385),(1553,1139548161054449852),(1563,9002857885317668741268),(1565,9002835366218879410324),(1571,105561170255969),(1573,8523849848),(1577,8523808865),(1579,1139539363417227292),(1580,1139539363417989240),(1584,9297974253752610160668),(1593,1040449),(1601,13577880060690826919984),(1606,1134975283939188821),(1610,138551350992993),(1612,9297974253752878801020),(1613,138546787590241),(1616,13577880113467720826928),(1618,968374536876777616),(1619,12885885025),(1622,128657491927237),(1628,11363577191111229612061),(1668,75566940623005555088785586)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2373542 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x17e43a183ad02a1 0x14b42ad81b312ee 0x1d42e285bf0576 0x13ac3a3800f00d2) (w 0x7400586210946 0x3e003804d04ae 0xa6417084cd0cf9 0x307c576897f0e9e)) (q (w 0x2142d581b11846 0xd7c1d1813107c2 0x74310847f05ca 0x71c29f8d0880d3) (w 0x18843368bf700ea 0x24e12b8007003a 0x11cc29685870db9 0x24c2e285bf0576))) (q (q (w 0xfc17086eb0816 0x1a400e862108fe 0x340268257001e 0xb5a007c00b000e) (w 0x3841b8830b04b2 0x3e003800b001e 0xcd40e580bd0631 0x1c005804d001e)) (q (w 0x12ec0888150801f 0x1360078076807f 0x13407082910631 0x1c00586210d2e) (w 0x25dc01f8742809b 0x14b42ad802d0bf2 0xfe23884eb0c42 0xadc15c86b10ed9)))) (q (q (q (w 0x18842a185f880d3 0x2e845ad8cac80ef 0x33c09340938c42 0x71c0f0830d07de) (w 0xaec2df85c10b5a 0x1a40ac80930a7e 0x743a3800f001a 0x13ac238808f0c42)) (q (w 0x1dc0268257007e 0x1b92034c00b000e 0x1a4070801f05e6 0x18842758471011e) (w 0x95c003801d0016 0x37c60a401f809a 0x1de00780b280d3 0xe82049c5bf038d))) (q (q (w 0x2d843a082f3182a 0x7431084730a5a 0x5aa051c00b01c2 0x187423a84fb0b8a) (w 0x38400e8621093e 0x24c12b80a3195a 0x1ac44da40a38016 0x1dc20580930146)) (q (w 0x1340078007003e 0x6e418b8166801f 0xc6405e857b005a 0x95c0078335003f) (w 0x1c0058621009a 0xad403483a0801f 0x11cc29687a50e82 0x18f400e800b0c42))))) (q (q (q (q (w 0x13600e808c805b 0x14e40c780730919 0x1884184816504ee 0xb4006801d0016) (w 0x1a5c0598069800e 0x1340314077801e 0xb431e86210552 0x1dc18c4063800e)) (q (w 0x2c007802d00c6 0x18e629800f800e 0x1c742cd86e11905 0x2c44fe82bf157a) (w 0x18842d785871322 0xb84007801d0016 0x11cc006847f000e 0x21040f6828717ee))) (q (q (w 0x34005803f0816 0x1c43e893308ba 0x18c12b800f11ee 0x18840988074807f) (w 0x18843a38c47000e 0x18c01f8a2f003a 0x1d600780071266 0x102c0498c590cd9)) (q (w 0x18c01f8a2f00ea 0x3c003801d0c42 0x1d1c0478b64807f 0x2c31084eb08e2) (w 0x1d60078007003a 0x102c051809318b1 0x2c2c1812b00ea 0x17ba03ac00f000e)))) (q (q (q (w 0x2c442081ed041e 0x14cc07288af0a9e 0x33418c80850b5e 0x1884095857f0396) (w 0x226447187d9003a 0x24cc006847f05c2 0xb1419a800f10fa 0x2c0038075007e)) (q (w 0x3412b801e801b 0x188403a803f066a 0x311a006c0070016 0x34499806300d2) (w 0x340168319001e 0x3c2003c00b000e 0x6d2005c5c7003a 0x1394439400d84be))) (q (q (w 0x186c1bb825f0ce2 0x186c1bb8c23003a 0x1ab4282400f803a 0xddc338866f09ca) (w 0x7e00e861b0cc6 0x20fc016c1ed0c55 0xd1400f86ad1232 0xc04012800713de)) (q (w 0x1c3568014803f 0x27242ef82d6807f 0x7a031c9b701b2 0xe14589401f807e) (w 0x132a019c03302fa 0x7c003803f8d5a 0x1a63578026803f 0x1d0203ac40503e9)))))) (q (q (q (q (q (w 0x314a03bc63b08ee 0x315c2b14085803e 0x2361b5861b04be 0x186c1bb825f04d9) (w 0x95c0468c47003a 0x7c1b68933010a 0x6140d1856a811b 0x1c143b58227058e)) (q (w 0x2aec5218b9f0e4a 0x940f6828706a2 0x147406486b3118e 0x24cc22e8841011a) (w 0x27bc14c88f709aa 0x1c48d88e310fa 0x2361b6801f1132 0x28c4047c25f18ad))) (q (q (w 0x24cc623837b003a 0x28e046836d003e 0x11741c6877b0bb9 0x1dcc2e7801711ee) (w 0x3045b082f30b9a 0x28bc281850109b2 0x3c451888030b5e 0x942c18933050e)) (q (w 0x186c003891b11c6 0x21046538257003a 0xdb4042808d0146 0xfa200bc01f1132) (w 0x7a410f408587ee 0x14340e1408d8416 0x9241a086188147 0x1bc08b84a7008a)))) (q (q (q (w 0x14d40998172808b 0x14ca053c0450a66 0x28a056c117008a 0x28e2e085b503fe) (w 0x112c1de825d0f55 0x28c05380af89fa 0xe40378189061e 0x45c1e18257000e)) (q (w 0x2e0447a40a7802e 0x2aac35081ed112e 0x75a059c353094a 0x2c424381770112) (w 0x12e41d1828d077a 0x260c45881c313ae 0x2ee43c78399040e 0x7b4143867d02b6))) (q (q (w 0x24d414c84db0712 0x247444d88f91086 0x5c08b80a70166 0x11c00389ef0582) (w 0xf342c74089834a 0x20c0b840a78002 0x6ec01c40838112 0x2ce00384a48113)) (q (w 0x25243c2838911e9 0x2cc1aa86a10966 0x16f41f040bd8e32 0x29dc19d88b10112) (w 0x189c25940bf84ae 0x226c003891d017e 0x323433e40bf817a 0x210c14c80bf06a2))))) (q (q (q (q (w 0x11c05e891d1136 0x5c0038083034a 0x1c34a80148107 0x188c1b78062817b) (w 0x2f404140638616 0x2fe3508014817b 0x12a061c0070106 0x2dc20b86df07ee)) (q (w 0x13cc028874d0946 0x14d405688f908b2 0x1f7415e8117077a 0x1f426f80a311ce) (w 0x1e3c38586d10c22 0x294c59c878d0dc6 0x17f42a3878312be 0x247400a862306e6))) (q (q (w 0x18b41da88b1000e 0x5c04180bd1086 0x187a025c0c31136 0xa541c3822504fa) (w 0x67c36f80850486 0x23e42738051006a 0x12c060809d1662 0x1c2c3718b3914a6)) (q (w 0x1e3c3c6895f0da2 0x137c2a382a10f06 0xdcc1da85fd1162 0x1f7448e86230786) (w 0x210c316800711ce 0x226c00b8083017a 0xd606181710186 0xaac1d1806504f5)))) (q (q (q (w 0x95c31180070972 0x75c2de859a8097 0xd043a683dd080e 0x2ce414a807f08c2) (w 0x894103804b1162 0xdbc47c8051016e 0x18444738257022e 0x1e0c4af84df050e)) (q (w 0x1e3c3858a730da2 0x226c48e862d0a8e 0x1f600380151086 0x1f4060838d11f1) (w 0x151c3c7870b14e6 0x18b448e88e709be 0x226c4218007002a 0x188c4db85f480fb))) (q (q (w 0x14ec10b40858616 0x24455f813f0856 0x10dc2b080dd0a66 0x246003844f095a) (w 0x12340398053023d 0x300416e860704e6 0xf7a029c30b0c46 0xe1c0e181e3047e)) (q (w 0x1ce17882ef040e 0x40c02d818b049d 0x16442d78073020a 0x13e44df843107e6) (w 0x14c0588c9905a2 0x188c048892708d2 0x272c18588e70fba 0x1c5426d80850542))))))) (q (q (q (q (q (q (w 0x18c3c286c112ae 0x22c43c1895f14a6 0x1f440281cb037e 0x2dec3c7870b1686) (w 0x2474308862d11f2 0x5442182871136 0x9a41774053800e 0x26c09a86bb01e6)) (q (w 0x89c3bc8041009e 0x7940fd820305aa 0x1c2c3608b4300a6 0x1e0c3c7878512be) (w 0xa8404288f916f6 0x72c03181bf1162 0x1f7403e88050616 0x18b448e861111ce))) (q (q (w 0x210c0038015050e 0x30c01a81711136 0x5600b8083017a 0x9401ac6950995) (w 0xddc3384041800e 0x14e00e861b0822 0x18e432846f0941 0x124a039c3510965)) (q (w 0x20fc47a829906a2 0x14c1308695048e 0x5402080070276 0xd60038035002e) (w 0x172c2b8857b0575 0x10612b801d0c36 0x158c12f806504c5 0x7430d835f0746)))) (q (q (q (w 0x257c385828480cb 0x1f62a387830f1e 0x186c1af8c2300c9 0x12d415d4065803a) (w 0x81c43b81c30107 0xbbc176807f020a 0x186c02083870682 0x1ec44358257003a)) (q (w 0x219c4158a530542 0x7430d855c810b 0x17f45a180848137 0x1f44af870b0d82) (w 0xa843c1878f0f0a 0x21bc433828716f6 0x21d411d886b1056 0x941608663000e))) (q (q (w 0xd0403f838700a6 0xaea03ec09b0082 0x245425a84890b82 0x19f422b84cf0bfa) (w 0x1c41c891911de 0x95c00e861b0cc6 0x14c1a886eb0136 0x20c4784085804a)) (q (w 0x81c3fa84c90386 0x1ebc5bd85470c86 0x1c5c4a4895f0f0a 0x186c03e808500e6) (w 0x9412b82c1003a 0x26c020838700a6 0x27bc012806500c6 0x5c00a8035000e))))) (q (q (q (q (w 0x10441b5856280c7 0x1abc43440738c36 0x20e357800080fb 0xa4c039807d06a2) (w 0x9c2042c0070996 0x171c051866d09de 0x27612b801d0c36 0x15942bd81670a69)) (q (w 0xcc42df80010576 0x1c20886710cda 0x26c12b801d0c36 0x1abc1f840b7802e) (w 0x114403e80b702b2 0x2140208953013a 0xd404d80630996 0x5c00a861b000e))) (q (q (w 0x1f6060838c80c7 0x2c414a817900cd 0xb5c17782ed00fe 0x107418583870682) (w 0x2d0c05c807d0bfa 0x1c2c4ab86c114a6 0x1e3c3c2895f0dee 0x1d142488b7b0f06)) (q (w 0x13445382970b12 0x18b434a82570096 0x223c01783e3050e 0x4c30885150e9e) (w 0x26c12f80090022 0x112424580f11462 0x198c1b8800b00a6 0x1c014801d0c36)))) (q (q (q (w 0xe94277804c8013 0x1802005c61b0556 0x2c2b34011803a 0x221445e81810017) (w 0x169c2e640138136 0x74277857b0a66 0x264049402f84ae 0x1c357802880cf)) (q (w 0x19c357801280fb 0xa4004803504ae 0x5c003801500c6 0x24e434889330013) (w 0x36409040138012 0x56185862306de 0x14c014c42d0049 0x200c00b80130256))) (q (q (w 0x28bc07840358012 0xcfa031c01d0892 0x40c3958967175e 0x12cc46c87170e3e) (w 0x131c23483510192 0x11a4263805f0722 0x19b449288af0b5e 0x13dc27784b515be)) (q (w 0x7430d88e30fb2 0x226401a89ef1266 0x21f4003891b0192 0x4c012805300c6) (w 0x2447b80170256 0x7140248144806b 0x1b343898bc5044e 0x1c5c38e820b0e56)))))) (q (q (q (q (q (w 0xa1c0f6897106ea 0x22bc1c8864b1082 0x2a9c33781310b3a 0xd4447b8035145e) (w 0x18c43e89ef0532 0x9402989330136 0x4ac009861b003a 0x238c3ec8017000e)) (q (w 0x522009c0091132 0x4c06a4035861e 0xd042318aa680bf 0x16442040858b82) (w 0x2c9c38e86cd00be 0x95c01a88af067a 0x1c009891b1266 0x2447b887d1006))) (q (q (w 0xbfc0468840806b 0x1e6c33285db0b62 0xfd41fb85ed08d6 0x8745cf86c90e0a) (w 0xd5403c851b0836 0x23dc26e80350a46 0x24cc47187d91006 0xa64003891b0c2a)) (q (w 0xd6004889910fa 0x72c0c4806f0129 0xa1c38380f480bf 0x1164420805f0b72) (w 0x173c2de83a30682 0x13f42e685cb0a6a 0x95c44c85bb0af6 0x1c48d86151266)))) (q (q (q (w 0xd40e5887d0026 0x14d202fc009002e 0x242e685cb010a 0x1e6009801704ae) (w 0x2b4099806d154d 0x2a40c4806f0146 0x72c00982570012 0x5fc46c406d802e)) (q (w 0x11b405d81010d96 0x6403086d50d76 0x13c0e18aa7085e 0x944103820d0092) (w 0x1c4c3b8808d044e 0x3d438f871d0d9a 0x16e41a981ed050e 0x238c3ec884100da))) (q (q (w 0x1c48d86151266 0x21f414c8013002e 0x2447b80351132 0x16140ef401980be) (w 0xeac2058215038e 0x17040e185710912 0x642258205154e 0x95c004800700be)) (q (w 0x51a00cc013002e 0x1cac3668a53011a 0x16e42d885b712be 0x131438b871d0bb6) (w 0x1fc324884112b6 0x172c1d18341115e 0x1f6427b85bb0af6 0x24cc12b889911c6))))) (q (q (q (q (w 0x6c00980170c2a 0x1c48d80c90a46 0x24e443e801906aa 0x158455f40498012) (w 0x249422784ad0a66 0x256c38f896704aa 0x3241aa88f70092 0xd40e580190a46)) (q (w 0x24e430a889910fa 0x5c00380091236 0xb3428740198026 0x25c001817707da) (w 0x172c29a83410116 0x188c2dd857b09fa 0x164201ac36f022e 0x10e421a80a1167a))) (q (q (w 0xdfc102800302ee 0x188c004853500f2 0x95c01a836f022e 0xa024c0170026) (w 0x13cc294837f0716 0x45c0038049089e 0x5c009836f0096 0x77c1d582148007)) (q (w 0x17040e185710912 0xc2258205154e 0x188c12b8007006a 0x2400b80130032) (w 0x11dc2c984c08007 0x4641a18037124a 0xe1c1d183ad115e 0x15ec5b085cd0b96)))) (q (q (q (w 0x95c003891b0b76 0x226440186231272 0x2400b80130032 0x16f42e140358006) (w 0xde0e681bb0682 0x113c49284090319 0x4e432f40498a9e 0x16441a1803b03ca)) (q (w 0x10e421a88af0cd2 0x1e429a82050972 0x30429186231266 0x5c44c80130092) (w 0x1c004891b09ba 0xa1c2b9803c8077 0x19a42c881e50cbe 0xec55f8443087a))) (q (q (w 0x12447b84dd006e 0x200c00180c1006a 0x24cc44c80071236 0x6442086231272) (w 0xe00480170026 0x164449283f30705 0x8dc59e88f70122 0x108421585bb16c2)) (q (w 0xc2c311861504ae 0x21c2dc82310396 0x148c00b80131266 0x1924003891b002a) (w 0x640018525115e 0x175201ac0091272 0x116423185dd0682 0x24cc03c8535040a)))))))) (q (q (q (q (q (q (q (w 0xde00980170012 0xfac10381e70441 0x17742e783150b36 0x2e4063840d081e) (w 0x95430183d51746 0x102c2348633098e 0x1f642a7844f124a 0x2264150828704ae)) (q (w 0x1e7c38587950eb6 0x1e74370879b0eae 0x246c30a85230cca 0x23dc32485b9000e) (w 0x2400b80131266 0x8bc1f583d48077 0x11a4319805d045a 0x2e44928251049a))) (q (q (w 0x164426184ad03ca 0x2afc221843d0ac2 0x1b8401a803b006e 0x1e6c3ce87150eae) (w 0x192433287950f3e 0x8c42dc82870a46 0x21c0e58015115e 0x188c42080030a4a)) (q (w 0x24cc44c87d90032 0x246c49c8615002e 0x24e429880070012 0x296446340038012) (w 0x59c2bd84ae802b 0x1042b28a2f12a6 0x1cc008866d118e 0x24003841100a6)))) (q (q (q (w 0x4c04d801d0c36 0x3a2008c0170006 0x4400188030052 0x293200cc00910fa) (w 0x210445782870e0e 0x27bc43e89330746 0x16bc2e58009000e 0x173c30d866d0b8e)) (q (w 0x16f40e4853508b2 0x6400e82570b9a 0x4c00184ef0af6 0x1c1c65c4029802e) (w 0x116401488c70512 0x173c2de81c90a6a 0x19b42e685af0b8e 0x1c48d84ef0af6))) (q (q (w 0x7430d893304ae 0x4400b80130006 0x64004889910fa 0x660338aa68023) (w 0x4c04d80090022 0x14d2008c0170006 0x254c2de84510392 0x13bc2bd85cb0b9a)) (q (w 0x6404d801d04ae 0x2c46380311006 0xc04d801100c6 0x2448d801304ae) (w 0xc0a001c007002e 0x329430386050b32 0x11427982770b86 0xe411c807b015a))))) (q (q (q (q (w 0xea431e80070c32 0x12aa004c1170006 0x1a8441f880103da 0x2bc0048353094a) (w 0x1c19486a30ae2 0xc02383a90786 0x2cc2c08aae8017 0x22005c00b0652)) (q (w 0x1e3c38588f900b2 0x15c442183bd0c2e 0xea44f78c9b126a 0x137c43f8003008e) (w 0x1c005891d100a 0x149c2de80888023 0x1c844c188b1065a 0x210c32185570f1e))) (q (q (w 0x6c26f801111f2 0x2c48e887f100a 0x1c4f780030c7a 0x1544119400b808e) (w 0x292005c0070016 0x181c278855f0b2a 0x92421482f902d2 0x1c03783d700f6)) (q (w 0xea40de83090c7a 0x135c1b440118006 0x1a8c48e88f9126a 0xc02380070022) (w 0x136c33f40118016 0x2aac35088f5115a 0x136c1b44013894a 0x4c48e88f9126a)))) (q (q (q (w 0x4a41ed8331034a 0x11c1d480110ad2 0x2c1848007037a 0x1a8c07740118006) (w 0x1ec2d082488027 0xc2435181cb0c1a 0xb407740138026 0x4c48e88430046)) (q (w 0xc0088047034a 0x46005800713de 0x29a009c0db10fd 0x32540b38425000e) (w 0x2e00580110026 0x2c0098a7700e1 0x1a3c630400b8022 0xc141b782db1392))) (q (q (w 0x8ca008c2a90c46 0x1c00880138d1e 0xefa008c00b0006 0x42c10984450042) (w 0x7ec639876d0736 0x30dc61d836f06c6 0x44183834f01b2 0xc00582a90c46)) (q (w 0x5e1b781988023 0x8cc00cc007017d 0x2c0018007002e 0x2fc00540118022) (w 0x1a44644017800e 0x36461b836f002e 0x2c31180070022 0xa1c01340118006)))))) (q (q (q (q (q (w 0x190c028878f15fa 0x210c30884df11f2 0x5f4347891d100a 0x188c31e8007060a) (w 0x1c00986290552 0x8604f8b168027 0x1b3411282871269 0x23e402881250de2)) (q (w 0xbec17e820701e6 0x5f41d484df0182 0x8cc4028843060a 0x1c0098017123a) (w 0xc00582a90c7a 0x1c37c40118022 0xda40134013857a 0xcc00388f909b6))) (q (q (w 0x2fc00982e3060e 0x640b84013800e 0xc00580110026 0x4634b80528017) (w 0x3143c281ed1485 0x13941ff86430e9e 0x454611801b0a2a 0x3084012800f04be)) (q (w 0x27bc00e805306ee 0x2c30d84b7000e 0x4e012800a801f 0x149c00bc6950475) (w 0x1e3c4c186970446 0x1c47f86290c86 0x229c39087aa8033 0x38c032809b10e6)))) (q (q (q (w 0x641d485710156 0x1c4f7800f0026 0x3e001800b096e 0x20c2009c6ad0259) (w 0x1e3c385801306ce 0x11e41e784cb16f6 0x6c00584b7000e 0xb241a880008027)) (q (w 0x1d042338c1b0a2a 0x1e1444f89570562 0x4c1e78b7b0e42 0x11e443484df0036) (w 0x18f42b284b7001e 0x1c4f7800b0006 0x6f400883d8801f 0xc007800b0612))) (q (q (w 0xe741af827a8023 0x18f400382b116a2 0x1382009c01d0c36 0x20e447788a90536) (w 0x14740648ad68033 0xd141a8801909ae 0x12fc5e580748033 0x6e0038113095a)) (q (w 0x21ca00bc007002d 0x5c1c085c101c6 0xe5c00c809b003a 0x1e3a00bc0070026) (w 0x228c41783890a0e 0x2b3452040238192 0xa6c11181ed0d2a 0x8e1a882610046))))) (q (q (q (q (w 0x1d3c45384910cfd 0x8c1c085c101c6 0x6404d801706a2 0x740088013072e) (w 0x3c00389ef0016 0x1abc11d400f8006 0x1c008c8690d62 0x661988082802f)) (q (w 0x2c00b84cb0aaa 0xfa011c007001e 0x19c2013c007001e 0x132c01384110032) (w 0x2c00e861b0022 0x2008c00f000e 0x4400b83510a9a 0x2c003800f0046))) (q (q (w 0x7400685fa8003 0x42c27d400d86f6 0x2d2007cc3b074e 0x126c00640118422) (w 0x1541bd8635096e 0x13ea006c0070c36 0x14aa00bc2d91372 0x13403b850909e6)) (q (w 0x18f404d82a90cda 0x1c001861b003a 0x6600f800b0002 0x1e642e08489083d) (w 0x1a5400c85150902 0x11e425b849b0182 0x3400e861b00aa 0x7c15e80070476)))) (q (q (q (w 0x3600180010016 0x18f461d80110c5d 0xefa008c3070552 0x42c10982fd032e) (w 0x4427d82d50736 0xc1c00b863d18e6 0x4bc01740118552 0x3004317847d097e)) (q (w 0x7414e80071876 0x186c02a82a3060e 0x16541a485cc8033 0x16241cd800f0cda) (w 0x5c31e84fb05aa 0xaa400e829d060e 0x1f400c400f8c36 0x5c1b28011001e))) (q (q (w 0xa7400f800d060e 0x7400080550552 0x6001800b0c36 0x23da005c10f0339) (w 0x112c004400d8002 0x38c1d48571154e 0x422004c0010006 0x11ac23485b103b6)) (q (w 0xe4457834b098a 0x17445348125033e 0x148c28d8b9f0dda 0x2a9c217800906aa) (w 0xea407189330ae2 0x10c26e805100ae 0x238c31e82e31006 0x21f400188411236))))))) (q (q (q (q (q (w 0x23dc49c800713de 0xa004c36d0002 0x55400540118252 0x1a441ef80e30492) (w 0xc2431e802b000a 0xc0ec89330396 0x1a441d4400b8002 0x2449980110016)) (q (w 0xdb400089390006 0x2600089390a62 0x1c7436680591265 0x1c48d8803147e) (w 0x442081ed11ee 0x1ac0b7400b86a6 0x5d455381570896 0x38c30685690ae2))) (q (q (w 0x1406b89330d22 0xc184863d0056 0x24e4004800b0396 0x161b6800110fa) (w 0xc0028c4b0751 0x3ba002c0011272 0xc00580051896 0x449c887d0012)) (q (w 0x449c853106da 0x46538025000b 0x249412a88f68013 0x170438f848912ce) (w 0x22bc28a80eb152a 0x231c06484650cda 0x24012812d0256 0x443e891b0b8e)))) (q (q (q (w 0x7430d800713de 0x23c08a4009800a 0x2e000800506ee 0x240008803085a) (w 0x9fc10481d48023 0x16cc02d8143028a 0x62c126824b0636 0x120c0e285f107ee)) (q (w 0x13e454380b9090a 0x135439589670e26 0x3438b871f0e3a 0x2c064851d0656) (w 0x4c45781f10536 0x1f6449982870022 0x1c4f7891b11c6 0x210400481ed000a))) (q (q (w 0x329c000887d0006 0x1b84650400b8002 0x15ec38e85cd0a6a 0x22bc2d78a2f149a) (w 0x3a40b380730cda 0x21f402984110256 0x24cc143801d0c36 0x95400d8924801b)) (q (w 0x72c184851501d6 0xcac38f89670136 0x10b44018013115e 0x23dc006891b0192) (w 0x1c4f780050016 0x210400481ed0c7a 0x46000887d0006 0x17404083950455))))) (q (q (q (q (w 0x28bc3888af109ee 0x1c4c008866d0b5e 0xcac38b871d0e56 0x4c45783e50536) (w 0x7430d88e30fb2 0x3241a8828703da 0x10b4401891b10fa 0x1c4f78933001a)) (q (w 0x2c00188410c7a 0x460008009000a 0x15c42e5857b154d 0x4ac1f2809b0766) (w 0x24005800d0022 0x1c4f78005003a 0xc00088410c7a 0x2c5c0688b3c800b))) (q (q (w 0x26311836f1646 0xd644fa802116a5 0x188c000863d073a 0x80c0028003060a) (w 0xc18286231466 0x174c2d2400b800a 0x62c2f881e703de 0x286c57784f90442)) (q (w 0x1374028815d08a6 0x1bdc3ca82870182 0x1e6c3ab879f0e16 0x185429185b90cca) (w 0xaa006c64906ae 0x1fc0068803069e 0x6ec217860d03ae 0x24cc1038213154e)))) (q (q (q (w 0xea407183c10ae2 0x5f400588af00ae 0x1f6431e83050012 0x2104003891b11c6) (w 0x24e400180050552 0x5400088f706da 0x66c21140098002 0x18f40d682fc8017)) (q (w 0x200c1a783070552 0x2402a88c70062 0x4003891b0c46 0x329a006c003000a) (w 0xc311800900aa 0xb9a008c001000a 0x3c61d86ff0016 0xee4008809b080a))) (q (w 0xd3c2888365001a 0xc4401817b060e 0x2402a812b118e 0x246c00286230552) (w 0x380030002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h64 h84 h100 h116 h120 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R (R (R u116 (R (R Z2698 u84 84) u100 100) 116) u120 120) u124 124)
  have u114 := (R (R (R u116 (R (R Z2699 u84 84) u100 100) 116) u120 120) u124 124)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have good : Claims4 f s2373542 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3956 u120 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u114 Z909 114),(R u114 Z1757 114),(R u121 Z2937 121)⟩,⟨⟨(R u7 Z335 7),Z4033,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1189,Z2138,Z3256⟩,⟨⟨Z505,Z4116,Z505,Z505⟩,Z1392,(R u101 Z2304 101),Z3500⟩,⟨(R u7 Z720 7),Z1550,(R Z2487 u128 128),Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3973,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z993 u52 52),(R u101 Z1891 101),(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨(R u65 Z418 65),Z4052,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1248 57),Z2169,(R u64 Z3275 64)⟩,⟨⟨Z546,Z4140,Z546,Z546⟩,Z1476,Z2347,Z3570⟩,⟨Z759,Z1582,(R u37 Z2714 37),Z3880⟩⟩,⟨⟨⟨Z141,(R (R Z3996 u84 84) u124 124),Z141,Z141⟩,(R Z1073 u69 69),(R u101 Z1938 101),(R u64 Z3058 64)⟩,⟨⟨Z453,Z4071,Z453,Z453⟩,(R Z1310 u28 28),Z2222,Z3327⟩,⟨Z599,Z1509,Z2373,Z3652⟩,⟨Z798,Z1604,(R u114 Z2786 114),Z3914⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4015,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1128,Z2030,(R u121 Z3150 121)⟩,⟨⟨Z482,(R Z4096 u120 120),Z482,Z482⟩,Z1340,Z2240,Z3401⟩,⟨Z679,Z1531,Z2430,Z3724⟩,⟨(R u65 Z854 65),(R Z1658 u128 128),(R u57 Z2915 57),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3960 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,Z918,(R Z1791 u51 51),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z363 71),Z4037,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1197,Z2142,(R Z3261 u128 128)⟩,⟨⟨Z519,(R Z4126 u124 124),Z519,Z519⟩,Z1426,(R u101 Z2313 101),Z3514⟩,⟨(R u71 Z733 71),Z1554,(R u116 (R u114 Z2580 114) 116),Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3979,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1023,(R u101 Z1899 101),(R u57 Z3000 57)⟩,⟨⟨(R u65 Z427 65),Z4056,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u121 Z1265 121),Z2193,(R u64 Z3279 64)⟩,⟨⟨(R Z572 u28 28),Z4146,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1496,Z2358,Z3579⟩,⟨Z770,Z1586,(R u101 Z2736 101),Z3898⟩⟩,⟨⟨⟨Z157,Z4000,Z157,Z157⟩,Z1083,(R u37 (R u7 Z1962 7) 37),(R u57 Z3112 57)⟩,⟨⟨Z459,Z4077,Z459,Z459⟩,(R Z1314 u28 28),Z2226,Z3333⟩,⟨Z628,Z1513,Z2378,Z3663⟩,⟨Z802,(R Z1627 u28 28),(R u114 Z2798 114),Z3920⟩⟩,⟨⟨⟨Z290,Z4019,Z290,Z290⟩,(R u71 Z1158 71),(R u57 Z2067 57),Z3201⟩,⟨⟨Z486,Z4100,Z486,Z486⟩,Z1361,Z2250,Z3430⟩,⟨Z696,Z1535,Z2439,Z3756⟩,⟨Z866,(R u37 (R u1 Z1677 1) 37),(R u57 Z2921 57),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3964,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u115 Z958 115),(R Z1839 u52 52),(R u57 Z2949 57)⟩,⟨⟨(R u71 Z367 71),Z4041,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1222,Z2152,(R u64 Z3266 64)⟩,⟨⟨Z526,Z4130,Z526,Z526⟩,(R (R Z1445 u84 84) u124 124),(R u101 Z2322 101),Z3530⟩,⟨(R u71 Z742 71),Z1566,(R u114 (R Z2592 u113 113) 114),Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3984 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1038,(R u37 Z1910 37),(R u57 Z3012 57)⟩,⟨⟨Z440,Z4063,Z440,Z440⟩,(R u121 Z1274 121),Z2207,(R u64 Z3283 64)⟩,⟨⟨Z579,Z4152,Z579,Z579⟩,Z1500,Z2365,Z3613⟩,⟨Z782,Z1591,Z2755,Z3903⟩⟩,⟨⟨⟨Z161,Z4004,Z161,Z161⟩,Z1102,(R u101 (R u71 Z1988 71) 101),(R u121 Z3132 121)⟩,⟨⟨Z472,Z4081,Z472,Z472⟩,Z1320,Z2232,Z3339⟩,⟨(R Z646 u69 69),Z1517,Z2406,Z3670⟩,⟨(R u1 Z814 1),Z1643,Z2808,Z3925⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4023,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1167 71),(R u121 Z2093 121),(R Z3207 u128 128)⟩,⟨⟨Z491,(R Z4106 u100 100),Z491,Z491⟩,(R Z1365 u28 28),(R (R Z2270 u100 100) u124 124),Z3436⟩,⟨Z701,Z1539,Z2465,Z3801⟩,⟨Z878,(R u101 (R u65 Z1703 65) 101),(R u57 Z2926 57),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3968 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,Z976,(R u37 Z1873 37),(R u57 Z2956 57)⟩,⟨⟨Z386,(R Z4047 u124 124),Z386,Z386⟩,(R u57 Z1239 57),Z2165,(R u64 Z3271 64)⟩,⟨⟨Z540,(R Z4136 u120 120),Z540,Z540⟩,Z1470,Z2336,Z3564⟩,⟨(R u71 Z749 71),Z1572,(R u115 Z2639 115),Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3990 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1056,(R u101 Z1934 101),(R u121 Z3038 121)⟩,⟨⟨Z447,(R Z4067 u100 100),Z447,Z447⟩,(R u121 Z1280 121),Z2218,Z3319⟩,⟨⟨Z595,(R Z4165 u124 124),Z595,Z595⟩,Z1505,Z2369,Z3620⟩,⟨Z791,Z1597,Z2768,Z3909⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z4009,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,Z1123,Z2011,(R u121 Z3142 121)⟩,⟨⟨Z478,Z4088,Z478,Z478⟩,Z1336,Z2236,Z3384⟩,⟨Z652,Z1527,Z2418,Z3713⟩,⟨(R u65 Z843 65),(R Z1654 u128 128),(R u64 Z2868 64),(R Z3933 u124 124)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4027,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1174 71),(R u121 Z2106 121),Z3211⟩,⟨⟨Z497,(R Z4112 u100 100),Z497,Z497⟩,Z1388,(R u37 Z2278 37),Z3469⟩,⟨(R u7 Z710 7),Z1544,Z2483,Z3830⟩,⟨(R u114 Z897 114),(R Z1735 u50 50),(R u121 Z2931 121),Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3957 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u114 Z910 114),(R u114 Z1758 114),(R u121 Z2938 121)⟩,⟨⟨(R u7 Z339 7),Z4034,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1193,Z2139,(R Z3258 u128 128)⟩,⟨⟨Z509,Z4118,Z509,Z509⟩,Z1393,(R u101 Z2307 101),Z3508⟩,⟨(R u7 Z722 7),Z1551,(R (R Z2511 u50 50) u51 51),Z3858⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3976 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z994 u28 28) u52 52),(R u101 Z1892 101),(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R u65 Z421 65),(R Z4053 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u57 Z1250 57),Z2170,(R u64 Z3276 64)⟩,⟨⟨(R Z569 u28 28),(R Z4143 u120 120),(R Z569 u28 28),(R Z569 u28 28)⟩,Z1490,Z2348,Z3572⟩,⟨Z762,Z1583,(R u37 Z2719 37),Z3881⟩⟩,⟨⟨⟨Z154,(R Z3997 u84 84),Z154,Z154⟩,(R Z1075 u69 69),(R u101 Z1939 101),(R (R Z3076 u28 28) u52 52)⟩,⟨⟨Z455,Z4072,Z455,Z455⟩,(R Z1311 u28 28),Z2223,Z3328⟩,⟨Z602,Z1510,Z2374,Z3656⟩,⟨Z799,Z1606,Z2788,(R Z3916 u100 100)⟩⟩,⟨⟨⟨Z284,Z4016,Z284,Z284⟩,Z1129,Z2052,Z3158⟩,⟨⟨Z483,(R Z4097 u124 124),Z483,Z483⟩,Z1341,Z2241,Z3408⟩,⟨Z681,Z1532,Z2432,Z3733⟩,⟨(R Z859 u113 113),Z1659,(R u57 Z2917 57),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3961,(R u65 Z25 65),(R u65 Z25 65)⟩,Z919,(R Z1813 u100 100),(R u121 (R Z2945 u113 113) 121)⟩,⟨⟨(R u71 Z364 71),(R Z4038 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1200,Z2143,(R Z3262 u128 128)⟩,⟨⟨Z522,(R Z4127 u124 124),Z522,Z522⟩,Z1432,(R u101 Z2316 101),Z3515⟩,⟨(R u71 Z736 71),Z1555,(R u116 (R u114 Z2582 114) 116),Z3862⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3981 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1025,(R u101 Z1901 101),(R u57 Z3002 57)⟩,⟨⟨(R u65 Z430 65),Z4058,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u121 Z1268 121),Z2194,(R u64 Z3280 64)⟩,⟨⟨Z573,(R Z4149 u120 120),Z573,Z573⟩,Z1497,Z2359,Z3589⟩,⟨Z771,Z1588,(R u101 Z2742 101),(R Z3900 u84 84)⟩⟩,⟨⟨⟨Z158,Z4001,Z158,Z158⟩,Z1097,(R u37 (R u7 Z1971 7) 37),(R u57 Z3118 57)⟩,⟨⟨Z467,Z4078,Z467,Z467⟩,Z1315,Z2227,Z3334⟩,⟨Z629,Z1514,Z2380,Z3665⟩,⟨Z803,Z1633,Z2799,Z3922⟩⟩,⟨⟨⟨Z291,Z4020,Z291,Z291⟩,(R u71 Z1161 71),(R u57 Z2070 57),Z3204⟩,⟨⟨Z487,Z4102,Z487,Z487⟩,(R Z1362 u28 28),Z2253,Z3432⟩,⟨Z697,Z1536,Z2457,Z3759⟩,⟨Z869,(R u37 (R u1 Z1678 1) 37),(R u57 Z2922 57),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3965,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u115 Z961 115),(R Z1842 u52 52),(R u57 Z2950 57)⟩,⟨⟨(R u71 Z368 71),Z4042,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1231 u84 84) u120 120),Z2158,(R u64 Z3267 64)⟩,⟨⟨Z529,Z4131,Z529,Z529⟩,(R (R Z1446 u84 84) u124 124),Z2325,Z3531⟩,⟨(R u71 Z745 71),Z1568,(R u116 (R u115 Z2626 115) 116),Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3986 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1046 u5 5),Z1931,(R u57 Z3015 57)⟩,⟨⟨Z441,Z4064,Z441,Z441⟩,(R u121 Z1276 121),Z2209,(R u64 Z3284 64)⟩,⟨⟨Z588,(R (R Z4162 u120 120) u124 124),Z588,Z588⟩,Z1501,Z2366,Z3614⟩,⟨Z787,Z1592,Z2757,Z3904⟩⟩,⟨⟨⟨Z178,(R Z4005 u100 100),Z178,Z178⟩,Z1106,(R u101 (R u71 Z1997 71) 101),(R u121 Z3136 121)⟩,⟨⟨Z473,Z4083,Z473,Z473⟩,Z1326,Z2233,Z3372⟩,⟨(R Z647 u69 69),Z1518,Z2409,Z3674⟩,⟨(R u1 Z830 1),Z1644,Z2810,Z3926⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4024,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1169 71),(R u121 Z2096 121),(R Z3208 u128 128)⟩,⟨⟨Z493,(R Z4107 u100 100),Z493,Z493⟩,(R Z1366 u28 28),(R (R Z2273 u100 100) u124 124),Z3437⟩,⟨Z702,Z1540,Z2466,Z3809⟩,⟨Z881,Z1712,(R u57 Z2927 57),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3970,(R u1 Z42 1),(R u1 Z42 1)⟩,Z982,(R u37 (R Z1888 u5 5) 37),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z387,Z4048,Z387,Z387⟩,(R u57 Z1242 57),Z2166,(R u64 Z3272 64)⟩,⟨⟨Z541,(R Z4137 u124 124),Z541,Z541⟩,Z1472,Z2341,Z3566⟩,⟨(R u71 Z751 71),Z1577,(R u115 (R Z2646 u113 113) 115),Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3991 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1058,(R u101 Z1935 101),(R u121 (R u115 Z3039 115) 121)⟩,⟨⟨Z450,Z4068,Z450,Z450⟩,Z1282,Z2219,Z3321⟩,⟨⟨Z596,(R Z4166 u124 124),Z596,Z596⟩,Z1506,Z2370,Z3632⟩,⟨Z794,Z1598,Z2769,Z3910⟩⟩,⟨⟨⟨Z261,Z4010,Z261,Z261⟩,Z1124,Z2023,(R u121 Z3143 121)⟩,⟨⟨Z479,Z4089,Z479,Z479⟩,Z1337,Z2237,Z3385⟩,⟨Z667,Z1528,Z2420,Z3716⟩,⟨(R u65 Z845 65),(R Z1655 u128 128),(R u64 Z2874 64),(R Z3934 u124 124)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4030 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1175 71),(R u121 Z2109 121),Z3237⟩,⟨⟨Z499,(R Z4113 u100 100),Z499,Z499⟩,Z1389,(R u37 Z2285 37),Z3471⟩,⟨(R u7 Z713 7),Z1545,(R Z2484 u128 128),Z3832⟩,⟨(R u114 Z899 114),(R Z1737 u50 50),(R u121 Z2933 121),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3958,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z911 u84 84),(R Z1760 u100 100),(R u121 Z2940 121)⟩,⟨⟨(R u7 Z342 7),Z4035,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1194,Z2140,(R Z3259 u128 128)⟩,⟨⟨Z512,(R Z4124 u120 120),Z512,Z512⟩,Z1421,(R u101 Z2310 101),Z3509⟩,⟨(R u7 Z723 7),Z1552,(R u116 (R u114 Z2578 114) 116),Z3859⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3977 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z995 u28 28) u52 52),(R u101 Z1895 101),(R u121 Z2982 121)⟩,⟨⟨(R u65 Z422 65),Z4054,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u57 Z1251 57),Z2190,(R u64 Z3277 64)⟩,⟨⟨(R Z570 u28 28),(R Z4144 u124 124),(R Z570 u28 28),(R Z570 u28 28)⟩,Z1494,Z2353,Z3574⟩,⟨Z764,Z1584,Z2722,Z3896⟩⟩,⟨⟨⟨Z155,(R Z3998 u84 84),Z155,Z155⟩,Z1076,(R u101 Z1940 101),Z3105⟩,⟨⟨Z456,(R Z4075 u120 120),Z456,Z456⟩,(R Z1312 u28 28),Z2224,Z3330⟩,⟨Z605,Z1511,Z2375,Z3658⟩,⟨Z800,(R u64 Z1610 64),(R u114 Z2796 114),Z3917⟩⟩,⟨⟨⟨Z287,Z4017,Z287,Z287⟩,(R u7 Z1137 7),(R (R Z2060 u100 100) u120 120),Z3183⟩,⟨⟨Z484,(R Z4098 u124 124),Z484,Z484⟩,Z1358,Z2242,Z3424⟩,⟨Z684,Z1533,Z2434,Z3746⟩,⟨Z864,(R u37 (R u1 Z1666 1) 37),(R u57 Z2918 57),(R Z3940 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3962,(R u65 Z26 65),(R u65 Z26 65)⟩,Z922,Z1819,Z2946⟩,⟨⟨(R u71 Z365 71),Z4039,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1201,Z2147,Z3263⟩,⟨⟨Z523,Z4128,Z523,Z523⟩,(R (R Z1442 u84 84) u124 124),(R u101 Z2317 101),Z3524⟩,⟨(R u71 Z739 71),Z1564,(R u116 (R u114 Z2583 114) 116),Z3863⟩⟩,⟨⟨⟨Z87,(R Z3982 u84 84),Z87,Z87⟩,Z1028,(R u101 (R Z1904 u69 69) 101),(R u57 Z3003 57)⟩,⟨⟨(R u65 Z431 65),(R Z4061 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 Z1270 121),Z2195,(R u64 Z3281 64)⟩,⟨⟨Z575,(R Z4150 u124 124),Z575,Z575⟩,Z1498,Z2361,Z3591⟩,⟨Z775,Z1589,(R Z2748 u113 113),Z3901⟩⟩,⟨⟨⟨Z159,Z4002,Z159,Z159⟩,Z1098,(R u37 (R u7 Z1973 7) 37),(R u57 Z3123 57)⟩,⟨⟨Z469,(R Z4079 u100 100),Z469,Z469⟩,Z1317,Z2229,Z3335⟩,⟨Z631,Z1515,Z2381,Z3666⟩,⟨Z804,Z1635,(R Z2803 u120 120),Z3923⟩⟩,⟨⟨⟨Z293,Z4021,Z293,Z293⟩,(R u71 Z1163 71),(R u57 Z2074 57),(R Z3205 u128 128)⟩,⟨⟨Z488,(R Z4103 u100 100),Z488,Z488⟩,(R Z1363 u28 28),Z2256,Z3433⟩,⟨Z699,Z1537,Z2462,Z3763⟩,⟨Z875,(R u101 (R u65 Z1692 65) 101),(R u57 Z2924 57),Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3966,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z964 u84 84),(R Z1843 u52 52),(R u57 Z2952 57)⟩,⟨⟨(R u71 Z369 71),Z4043,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1233 u84 84) u120 120),Z2161,(R u64 Z3269 64)⟩,⟨⟨Z535,Z4132,Z535,Z535⟩,Z1447,Z2329,Z3534⟩,⟨(R u71 Z746 71),Z1569,(R u116 (R u115 Z2627 115) 116),Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3988 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1051,(R u101 Z1932 101),(R u121 (R u115 Z3036 115) 121)⟩,⟨⟨Z443,Z4065,Z443,Z443⟩,(R u121 Z1277 121),Z2214,Z3317⟩,⟨⟨Z593,(R Z4163 u120 120),Z593,Z593⟩,Z1503,Z2367,Z3615⟩,⟨Z788,Z1594,Z2762,Z3906⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4007,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z1120,(R u101 (R u71 Z1999 71) 101),(R u121 Z3137 121)⟩,⟨⟨Z476,Z4086,Z476,Z476⟩,Z1331,Z2234,Z3375⟩,⟨(R Z650 u69 69),Z1519,Z2411,Z3708⟩,⟨Z833,Z1649,(R u115 Z2843 115),(R Z3931 u120 120)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4025,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1171 71),(R u121 Z2100 121),Z3209⟩,⟨⟨Z494,(R (R Z4110 u100 100) u120 120),Z494,Z494⟩,Z1372,(R (R Z2274 u100 100) u124 124),Z3439⟩,⟨Z703,Z1541,Z2468,Z3823⟩,⟨(R Z889 u50 50),Z1723,(R u57 Z2928 57),(R Z3948 u100 100)⟩⟩⟩,⟨⟨⟨⟨Z61,Z3971,Z61,Z61⟩,(R Z991 u28 28),(R u101 Z1889 101),(R u121 Z2978 121)⟩,⟨⟨Z410,Z4049,Z410,Z410⟩,(R u57 Z1244 57),Z2167,(R u64 Z3273 64)⟩,⟨⟨Z544,Z4138,Z544,Z544⟩,Z1474,Z2342,Z3568⟩,⟨Z754,Z1580,Z2700,Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3992 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1070 u69 69),(R u101 Z1936 101),(R u121 (R u115 Z3040 115) 121)⟩,⟨⟨Z451,Z4069,Z451,Z451⟩,Z1288,Z2220,Z3322⟩,⟨⟨Z597,Z4167,Z597,Z597⟩,Z1507,Z2371,Z3641⟩,⟨Z796,Z1600,Z2773,Z3912⟩⟩,⟨⟨⟨Z264,(R Z4013 u120 120),Z264,Z264⟩,Z1126,Z2028,(R u121 Z3144 121)⟩,⟨⟨Z480,Z4090,Z480,Z480⟩,Z1338,Z2238,Z3386⟩,⟨Z675,Z1529,Z2424,Z3718⟩,⟨(R u65 Z849 65),(R Z1656 u128 128),(R Z2882 u52 52),Z3935⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4031 u124 124),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1182,Z2112,Z3251⟩,⟨⟨Z500,Z4114,Z500,Z500⟩,Z1390,(R u37 Z2291 37),Z3483⟩,⟨(R u7 Z714 7),Z1546,(R Z2485 u128 128),Z3833⟩,⟨Z907,(R u114 Z1755 114),(R u121 Z2934 121),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3959,(R u65 Z22 65),(R u65 Z22 65)⟩,Z917,Z1765,(R u121 Z2941 121)⟩,⟨⟨(R u7 Z343 7),Z4036,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1195,Z2141,(R Z3260 u128 128)⟩,⟨⟨Z515,(R Z4125 u120 120),Z515,Z515⟩,Z1423,(R u101 Z2311 101),Z3512⟩,⟨(R u7 Z725 7),Z1553,(R u116 (R u114 Z2579 114) 116),Z3860⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3978,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z996 u28 28) u52 52),(R u101 Z1898 101),Z2999⟩,⟨⟨(R u65 Z424 65),Z4055,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1253 57),Z2191,(R u64 Z3278 64)⟩,⟨⟨(R Z571 u28 28),Z4145,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1495,Z2356,Z3578⟩,⟨Z769,Z1585,(R u101 Z2729 101),Z3897⟩⟩,⟨⟨⟨Z156,Z3999,Z156,Z156⟩,Z1080,(R u101 Z1941 101),(R u57 Z3106 57)⟩,⟨⟨Z458,(R Z4076 u124 124),Z458,Z458⟩,Z1313,Z2225,Z3331⟩,⟨Z609,Z1512,Z2377,Z3661⟩,⟨Z801,(R u64 Z1616 64),(R u114 Z2797 114),Z3919⟩⟩,⟨⟨⟨Z288,Z4018,Z288,Z288⟩,(R u7 Z1146 7),Z2064,Z3194⟩,⟨⟨Z485,Z4099,Z485,Z485⟩,Z1359,Z2243,Z3427⟩,⟨Z690,Z1534,Z2435,Z3752⟩,⟨Z865,(R u37 (R u1 Z1672 1) 37),(R u57 Z2919 57),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3963,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z940 u51 51),Z1822,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z366 71),Z4040,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1210,Z2148,(R u64 Z3265 64)⟩,⟨⟨Z525,Z4129,Z525,Z525⟩,(R (R Z1444 u84 84) u124 124),(R u101 Z2320 101),Z3528⟩,⟨(R u71 Z740 71),Z1565,(R u114 Z2586 114),Z3864⟩⟩,⟨⟨⟨Z88,(R Z3983 u84 84),Z88,Z88⟩,Z1032,Z1905,(R u57 Z3011 57)⟩,⟨⟨Z436,(R Z4062 u124 124),Z436,Z436⟩,(R u121 Z1271 121),Z2203,(R u64 Z3282 64)⟩,⟨⟨Z576,Z4151,Z576,Z576⟩,Z1499,Z2362,Z3610⟩,⟨Z776,Z1590,Z2753,Z3902⟩⟩,⟨⟨⟨Z160,Z4003,Z160,Z160⟩,Z1100,(R u37 (R u7 Z1974 7) 37),(R u57 Z3124 57)⟩,⟨⟨Z470,(R Z4080 u100 100),Z470,Z470⟩,Z1319,Z2231,Z3337⟩,⟨Z635,Z1516,Z2382,Z3668⟩,⟨Z811,Z1637,Z2806,Z3924⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4022 u100 100),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1165 71),(R u57 Z2080 57),(R Z3206 u128 128)⟩,⟨⟨Z490,(R Z4105 u100 100),Z490,Z490⟩,(R Z1364 u28 28),Z2262,Z3434⟩,⟨Z700,Z1538,Z2463,Z3774⟩,⟨Z876,(R u101 (R u65 Z1698 65) 101),(R u57 Z2925 57),Z3945⟩⟩⟩,⟨⟨⟨⟨Z35,Z3967,Z35,Z35⟩,Z973,(R Z1844 u52 52),(R u57 Z2953 57)⟩,⟨⟨(R u71 Z370 71),(R Z4046 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1235,Z2164,(R u64 Z3270 64)⟩,⟨⟨Z538,Z4133,Z538,Z538⟩,Z1469,Z2330,Z3563⟩,⟨(R u71 Z748 71),Z1571,(R u116 (R u115 Z2630 115) 116),Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3989 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1054,(R u101 Z1933 101),(R u121 Z3037 121)⟩,⟨⟨Z444,Z4066,Z444,Z444⟩,(R u121 Z1279 121),Z2217,Z3318⟩,⟨⟨Z594,(R Z4164 u120 120),Z594,Z594⟩,Z1504,Z2368,Z3616⟩,⟨Z790,Z1595,Z2767,Z3908⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4008,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,Z1121,(R u101 (R u71 Z2000 71) 101),(R u121 Z3138 121)⟩,⟨⟨Z477,Z4087,Z477,Z477⟩,Z1335,Z2235,Z3382⟩,⟨(R Z651 u69 69),Z1520,Z2414,Z3710⟩,⟨(R u65 Z840 65),Z1653,(R u115 Z2850 115),(R Z3932 u120 120)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4026,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1172 71),(R u121 Z2102 121),(R Z3210 u128 128)⟩,⟨⟨Z496,(R (R Z4111 u100 100) u124 124),Z496,Z496⟩,Z1381,Z2276,Z3458⟩,⟨Z704,Z1542,(R Z2482 u128 128),Z3829⟩,⟨Z895,Z1727,(R u57 Z2929 57),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3972,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z992 u28 28) u52 52),(R u101 Z1890 101),(R u121 Z2979 121)⟩,⟨⟨(R u65 Z415 65),Z4050,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1245 57),Z2168,(R u64 Z3274 64)⟩,⟨⟨Z545,Z4139,Z545,Z545⟩,Z1475,Z2345,Z3569⟩,⟨Z758,Z1581,(R u37 Z2712 37),Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3995 u84 84) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1072 u69 69),(R u101 Z1937 101),(R u121 Z3041 121)⟩,⟨⟨Z452,Z4070,Z452,Z452⟩,(R Z1309 u28 28),Z2221,Z3324⟩,⟨Z598,Z1508,Z2372,Z3651⟩,⟨Z797,Z1603,(R u114 Z2784 114),Z3913⟩⟩,⟨⟨⟨Z267,(R Z4014 u124 124),Z267,Z267⟩,Z1127,Z2029,(R u121 Z3149 121)⟩,⟨⟨Z481,(R Z4095 u120 120),Z481,Z481⟩,Z1339,Z2239,Z3390⟩,⟨Z678,Z1530,Z2427,Z3722⟩,⟨(R u65 Z851 65),(R Z1657 u128 128),(R u57 Z2914 57),Z3936⟩⟩,⟨⟨⟨Z334,Z4032,Z334,Z334⟩,Z1183,Z2117,Z3253⟩,⟨⟨Z503,Z4115,Z503,Z503⟩,Z1391,Z2299,Z3488⟩,⟨(R u7 Z719 7),Z1547,(R Z2486 u128 128),Z3841⟩,⟨(R u114 Z908 114),Z1756,(R u121 Z2935 121),Z3953⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
