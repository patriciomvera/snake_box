import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2484971 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 125355600674856) (lf 286739) (lf 286739)) (lf 125905692598437) (lf 14430150867) (lf 16040943791)) (node (lf 3288473613) (lf 103915460059301) (lf 6376104027) (lf 8255283293)) (node (lf 117658348609682) (lf 1414197357364863002) (lf 9445746396616225063072) (lf 3178785)) (node (lf 12819095707) (lf 15436792007) (lf 62129454227529) (lf 3211601))) (node (node (node (lf 13221568645) (lf 131956831289446) (lf 13221568645) (lf 13221568645)) (lf 95668787273890) (lf 9003002018649834406036) (lf 9445818464107210014928)) (node (lf 1543675923) (lf 16040468655) (lf 53332555767837) (lf 8657969249)) (node (lf 119309428007049) (lf 4228341807) (lf 59930430971973) (lf 3195179)) (node (lf 6509830169) (lf 1925339) (lf 1080992019110461640) (lf 3318163))) (node (node (lf 92918464454789) (lf 101716168335497) (lf 9076798002144061571270) (lf 2007251)) (node (lf 5704425491) (lf 3288670225) (lf 995415378645057692) (lf 3449251)) (node (lf 102815008776339) (lf 1441222253663879200) (lf 9003074085041039229092) (lf 3424567)) (node (lf 2617548835) (lf 15906480325) (lf 7584194667) (lf 3506535))) (node (node (lf 86321394720901) (lf 102816082665643) (lf 53332287234073) (lf 7986798679)) (node (lf 117108525670533) (lf 2523172) (lf 106390194929471084095537184) (lf 3227927)) (node (lf 8117414157133615890572) (lf 125908377215173) (lf 131407143526599) (lf 3178821)) (node (lf 3020202019) (lf 132505178579145) (lf 132507057627309) (lf 3539315)))) (node (node (node (node (lf 1335443) (lf 1409068) (lf 1335443) (lf 1335443)) (lf 1368103) (lf 14430134419) (lf 111225898279995991999184976)) (node (lf 5436088337) (lf 8707709976289488486540) (lf 6107586587) (lf 208915397443676)) (node (lf 48930482233365) (lf 102816351084699) (lf 6778806307) (lf 3359011)) (node (lf 14966841503) (lf 99135754527527676485877768) (lf 13282160193960349040712) (lf 3490133))) (node (node (lf 13221798021) (lf 26940786663461) (lf 1761367) (lf 9445818464106941382832)) (node (lf 10134659219) (lf 12819226791) (lf 6241820701) (lf 17248952545)) (node (lf 7969822190145161576584) (lf 4228341807) (lf 13134568226422340206660) (lf 3391789)) (node (lf 123705863954589) (lf 6241787981) (lf 7449976939) (lf 3473761))) (node (node (lf 92919001391241) (lf 97318121808009) (lf 9076798002144061472918) (lf 2023635)) (node (lf 46730922074117) (lf 97318524526761) (lf 1576312652513886238) (lf 3178761)) (node (lf 1286173) (lf 55530505183301) (lf 9003074085041038983332) (lf 3359035)) (node (lf 6644129827) (lf 8707854109071898083468) (lf 62129722662957) (lf 3211631))) (node (node (lf 95118293049477) (lf 129205167038635) (lf 119311441764505) (lf 2023639)) (node (lf 47830433718291) (lf 20669825044) (lf 123710025212121) (lf 3424537)) (node (lf 6375612447) (lf 117111747289221) (lf 9076870068535266394278) (lf 3375433)) (node (lf 55528357437477) (lf 132506252353737) (lf 62129856929895) (lf 3219847)))) (node (node (node (node (lf 2483101701) (lf 117661971955796) (lf 2483101701) (lf 2483101701)) (lf 56628003282983) (lf 12544200349672429731860) (lf 111225898279994892218925104)) (node (lf 10805715081) (lf 3288719399) (lf 14832853147) (lf 16040845503)) (node (lf 10330573011789929414664) (lf 9224227824150619963546) (lf 15772459235) (lf 3227943)) (node (lf 2214846489) (lf 7969930299079227113608) (lf 128108608659625) (lf 3490135))) (node (node (lf 40133852209157) (lf 26940786647049) (lf 65426780905495) (lf 974931)) (node (lf 12013723795) (lf 3288719405) (lf 123709890977949) (lf 3195139)) (node (lf 50031738724379) (lf 105015844126878) (lf 13134568226422339960868) (lf 3375413)) (node (lf 123705863938193) (lf 7315497029) (lf 7181459499) (lf 3391845))) (node (node (lf 756688309946753156) (lf 8560081976655523119240) (lf 48934106603593) (lf 2056371)) (node (lf 5704425477) (lf 132503030833321) (lf 15101321431) (lf 3244303)) (node (lf 103914654638235) (lf 55530236715013) (lf 108203214782563847118798918) (lf 3350935)) (node (lf 12013838499) (lf 62128917192777) (lf 7315693613) (lf 3408241))) (node (node (lf 148437157003280) (lf 1053937981860438178) (lf 123709622493385) (lf 1007707)) (node (lf 2080563219) (lf 170428463366166) (lf 141302345474257) (lf 3195163)) (node (lf 4228112407) (lf 1026937276964839556) (lf 9076870067985174806694) (lf 3490121)) (node (lf 3020201989) (lf 1008921229187940496) (lf 1648378493627318318) (lf 3441021)))) (node (node (node (node (lf 4630683653) (lf 1835104) (lf 4630683653) (lf 4630683653)) (lf 10847144907794660253730) (lf 119311307530437) (lf 141303419347177)) (node (lf 14027071633) (lf 4228243495) (lf 6510321755) (lf 1153058959534047422)) (node (lf 101715631349911) (lf 12685099180) (lf 15772442787) (lf 3424553)) (node (lf 2214830097) (lf 8560262142083443753096) (lf 132506789388489) (lf 3342685))) (node (node (lf 40134926082057) (lf 10920940892388331929608) (lf 103367511432038939215052822) (lf 1666398940256026706)) (node (lf 15944596496403) (lf 26941055115281) (lf 123709890863261) (lf 3285391)) (node (lf 120407194837147) (lf 8657444897) (lf 134706081079493) (lf 3506485)) (node (lf 1008894837821505680) (lf 14027432133) (lf 16040943787) (lf 3359079))) (node (node (lf 1155085) (lf 1400875) (lf 48934106505241) (lf 9224480056518695862450)) (node (lf 117108525670547) (lf 12550824099) (lf 14967038111) (lf 3457297)) (node (lf 8117288054694580748428) (lf 11953940565911115702276) (lf 108203214782563297027211302) (lf 3473729)) (node (lf 8338730055520019054755) (lf 12396644407632368042000) (lf 132507057873069) (lf 3359091))) (node (node (lf 11678236816) (lf 11068262641749675245580) (lf 1008925627905638600) (lf 2056379)) (node (lf 87421443301523) (lf 1515688) (lf 8302034753247350751392) (lf 3391773)) (node (lf 10805829783) (lf 179227241136199) (lf 57731273498665) (lf 3260747)) (node (lf 95119098552483) (lf 6107603027) (lf 16175194343) (lf 3383707))))) (node (node (node (node (node (lf 141839281831940) (lf 126455112319016) (lf 141839281831940) (lf 141839281831940)) (lf 125905424130181) (lf 14698586323) (lf 16040911023)) (node (lf 2214731785) (lf 6936768500368374268044) (lf 6241869851) (lf 1711438235333132380)) (node (lf 1253401) (lf 1414197357163397146) (lf 1859683) (lf 3211553)) (node (lf 14966579355) (lf 1646665) (lf 62129454227497) (lf 3375445))) (node (node (node (lf 13221601413) (lf 1884262) (lf 13221601413) (lf 13221601413)) (lf 126455515512999) (lf 9002984002601856041108) (lf 9445818464107210014896)) (node (lf 1812111379) (lf 11745452199) (lf 6510321741) (lf 1056881)) (node (lf 7969714099905612644488) (lf 4228341791) (lf 59930430971941) (lf 3244331)) (node (lf 6509830161) (lf 15705260236) (lf 1080992019110232232) (lf 3342687))) (node (node (lf 92919001325701) (lf 128105521160359) (lf 8191327264458147414166) (lf 2007219)) (node (lf 1946361877) (lf 7583703081) (lf 1826911) (lf 3482023)) (node (lf 120409073868947) (lf 175930450772000) (lf 8707908163813707907236) (lf 3473719)) (node (lf 2885984291) (lf 13758931085) (lf 7315742821) (lf 3539303))) (node (node (lf 95117487743109) (lf 129204361732267) (lf 12691760790363645214744) (lf 974951)) (node (lf 702645114753925252) (lf 2523156) (lf 106390194929471084095471648) (lf 3277079)) (node (lf 2214846491) (lf 117111478853765) (lf 127008828350631) (lf 3227973)) (node (lf 55528357404707) (lf 132506252353741) (lf 130307497500845) (lf 3252619)))) (node (node (node (node (lf 10872832132) (lf 116560715481146) (lf 10872832132) (lf 10872832132)) (lf 2751782947) (lf 14698569875) (lf 111225898279995991999184944)) (node (lf 5436219409) (lf 8707709974640019669132) (lf 14967087323) (lf 208915800096860)) (node (lf 48929945329673) (lf 7010609527555859234970) (lf 7181492323) (lf 3178789)) (node (lf 8191210140627843104918) (lf 99135754527527676485861384) (lf 13282160193960348811304) (lf 3539285))) (node (node (lf 7231862348606289805445) (lf 57727112241189) (lf 52232775720983) (lf 9445818463007429755056)) (node (lf 10403094675) (lf 16040452263) (lf 6241755165) (lf 17248944352)) (node (lf 7969822190145161560200) (lf 4228341791) (lf 13134568226422340206628) (lf 3457325)) (node (lf 123705863954585) (lf 7315529805) (lf 7315742763) (lf 3490145))) (node (node (lf 110511187435657) (lf 128104984289417) (lf 9076798001593970114710) (lf 2023603)) (node (lf 5704458261) (lf 132503030849709) (lf 1576312102422495262) (lf 3227913)) (node (lf 10478164982626875818004) (lf 42336097181701) (lf 1892455) (lf 3391803)) (node (lf 10699552938607316860963) (lf 1712209) (lf 7584194637) (lf 3285391))) (node (node (lf 112711552966797) (lf 102816082649251) (lf 123709622509769) (lf 16577781975)) (node (lf 2080579607) (lf 4228177943) (lf 123710025212113) (lf 3473689)) (node (lf 2080595991) (lf 125908377182341) (lf 8781695141208057757862) (lf 3408201)) (node (lf 2751766533) (lf 123709085524113) (lf 62129856929839) (lf 3375485)))) (node (node (node (node (lf 4630585349) (lf 126458065109076) (lf 4630585349) (lf 4630585349)) (lf 6912548903) (lf 12544182333624451366932) (lf 132507192107241)) (node (lf 11879456905) (lf 4228259887) (lf 14967070875) (lf 1153058960071049438)) (node (lf 10330573015638421454856) (lf 9224218816401005428890) (lf 15369789603) (lf 3309863)) (node (lf 6509830175) (lf 8560226109437932765320) (lf 132506789404873) (lf 3539287))) (node (node (lf 22541666230281) (lf 10920688686960707141640) (lf 103367511432038939215151174) (lf 1007715)) (node (lf 12013756563) (lf 3288719401) (lf 121510733455517) (lf 3227907)) (node (lf 10404368998033204142098) (lf 4228259873) (lf 128108474425541) (lf 3391797)) (node (lf 123705863905425) (lf 7315628109) (lf 16040960235) (lf 3424613))) (node (node (lf 900803498022609028) (lf 8560118005452542083208) (lf 48934106603545) (lf 1859795)) (node (lf 83418980732527781374738436) (lf 132503030833297) (lf 15101321375) (lf 3260687)) (node (lf 103914386186389) (lf 55531042021381) (lf 108203214782563847118798886) (lf 3375425)) (node (lf 15235063971) (lf 53331750363153) (lf 7315497005) (lf 3457393))) (node (node (lf 1302673) (lf 1417261) (lf 123709622493337) (lf 1007675)) (node (lf 5838659603) (lf 170432221659174) (lf 123709890896033) (lf 3244315)) (node (lf 6375596055) (lf 1630279) (lf 1908841) (lf 3162443)) (node (lf 6778363941) (lf 1080978823225868432) (lf 132507192090855) (lf 3473789)))) (node (node (node (node (lf 4630814725) (lf 126459138850916) (lf 4630814725) (lf 4630814725)) (lf 96218610196643) (lf 121510330785989) (lf 132507057856721)) (node (lf 14027202705) (lf 7449600047) (lf 6241869909) (lf 1153056760510791870)) (node (lf 119307280507017) (lf 12684984476) (lf 1053968771944571042) (lf 3457321)) (node (lf 6509830173) (lf 181426532859980) (lf 132506789388457) (lf 3211615))) (node (node (lf 9740205143287027277828) (lf 10920940892388331913224) (lf 103367511432038389123694614) (lf 2023669)) (node (lf 1677893651) (lf 62125695672361) (lf 121510330736797) (lf 3293443)) (node (lf 102814874558611) (lf 175926021586976) (lf 130307497435301) (lf 3522869)) (node (lf 1008894837821472912) (lf 14832771277) (lf 15772442795) (lf 3408231))) (node (node (lf 24740957921293) (lf 32438747504683) (lf 53332287332425) (lf 16443547861)) (node (lf 86321931657349) (lf 12550824083) (lf 1008928926708973726) (lf 3178773)) (node (lf 8117414157133615939732) (lf 117111747322053) (lf 131407277777095) (lf 3506497)) (node (lf 1351717) (lf 12396716465226405969936) (lf 130307900350637) (lf 3391859))) (node (node (lf 1187857) (lf 11068532859376786292772) (lf 977398781112287384) (lf 16846250171)) (node (lf 118207768879251) (lf 1515672) (lf 9445746397716005191840) (lf 3440925)) (node (lf 12819112095) (lf 127008023060679) (lf 62129454243913) (lf 3293515)) (node (lf 125905424130211) (lf 5704933395) (lf 132507192058031) (lf 1245208))))) (node (node (node (node (node (lf 1204357) (lf 131952670539816) (lf 1204357) (lf 1204357)) (lf 125905692565637) (lf 14295916691) (lf 1080995317913796782)) (node (lf 3288473609) (lf 8707709976289488486564) (lf 6376087635) (lf 208915800211564)) (node (lf 13745439023113) (lf 105015911211163) (lf 6913040483) (lf 3277089)) (node (lf 12819095703) (lf 99135754527527676485877828) (lf 57731139051561) (lf 3391829))) (node (node (node (lf 11074183301) (lf 1966192) (lf 11074183301) (lf 11074183301)) (lf 126455515504802) (lf 9003002017000365523092) (lf 8892402629997261095088)) (node (lf 5570207763) (lf 12819226795) (lf 6510321693) (lf 1056865)) (node (lf 7969822190145161576596) (lf 516143) (lf 57731139018789) (lf 3309867)) (node (lf 87046200935750735069642768) (lf 1679437) (lf 1080992018976014504) (lf 3375457))) (node (node (lf 110511187370117) (lf 128104447402121) (lf 9076798002144061571222) (lf 2056439)) (node (lf 46731190542357) (lf 7583703057) (lf 53332690034775) (lf 3514795)) (node (lf 837756402579759250) (lf 1613893) (lf 9003056068993060733092) (lf 3506487)) (node (lf 6644080675) (lf 15906611405) (lf 7315742765) (lf 3228009))) (node (node (lf 95118293082253) (lf 102815948431523) (lf 123709622509781) (lf 974935)) (node (lf 1237015) (lf 20669825044) (lf 106390194929471083827036192) (lf 3375385)) (node (lf 2214846487) (lf 125907571875973) (lf 131407143297191) (lf 3227975)) (node (lf 6778298403) (lf 123709085556881) (lf 1080994218401956012) (lf 3449251)))) (node (node (node (node (lf 872488965) (lf 1523770) (lf 872488965) (lf 872488965)) (lf 56627600613411) (lf 1744981) (lf 111225898279995991998988336)) (node (lf 82209907429036952849055752) (lf 8707709976289488437388) (lf 14832853203) (lf 17248936159)) (node (lf 10330320810210796666888) (lf 9224227824150620029098) (lf 6913024035) (lf 3195173)) (node (lf 1318945) (lf 119310502125765) (lf 132506789404901) (lf 3359063))) (node (node (lf 1122313) (lf 57727649128487) (lf 65427317907527) (lf 1007735)) (node (lf 12013707411) (lf 16040583343) (lf 105180088500219139439820828) (lf 3162371)) (node (lf 1269787) (lf 12819325103) (lf 13134550210374361710628) (lf 3178801)) (node (lf 88521223381137) (lf 5436448781) (lf 7449960547) (lf 3514795))) (node (node (lf 110512261177481) (lf 6789194545579406164104) (lf 1777753) (lf 2056419)) (node (lf 1946329093) (lf 132503030849705) (lf 123710025195735) (lf 3162383)) (node (lf 10478164982626875817996) (lf 55531042054213) (lf 57731273482279) (lf 3440955)) (node (lf 11208532131) (lf 53331750395977) (lf 7584194605) (lf 3309935))) (node (node (lf 918820095555379332) (lf 129205167022243) (lf 123709622509721) (lf 2056315)) (node (lf 47830836387863) (lf 7986470951) (lf 123710025179345) (lf 3490073)) (node (lf 4228112411) (lf 954875284611965060) (lf 9076843046387410583718) (lf 3424585)) (node (lf 6778331173) (lf 132505178546321) (lf 62129856897071) (lf 3391869)))) (node (node (node (node (lf 4630618117) (lf 1736788) (lf 4630618117) (lf 4630618117)) (lf 6912532515) (lf 12544200348022960848916) (lf 141303419363565)) (node (lf 14026940553) (lf 7449485359) (lf 9224371956933029675162) (lf 1153058960071049406)) (node (lf 10330573015638421438472) (lf 9224227823600260169882) (lf 15772475619) (lf 3375401)) (node (lf 2214830105) (lf 8560262138234951729288) (lf 132506789404841) (lf 3342681))) (node (node (lf 40133852274697) (lf 10920940892388331929636) (lf 103367511432038939215151126) (lf 1007699)) (node (lf 7748434236364146507923) (lf 7583703087) (lf 123709890928845) (lf 3252619)) (node (lf 10404369013426501148690) (lf 8657559601) (lf 130307497681093) (lf 3424565)) (node (lf 725166411895472272) (lf 6241755149) (lf 15906726115) (lf 3457381))) (node (node (lf 900812294115631236) (lf 8560118009301034123400) (lf 53332287348809) (lf 1859763)) (node (lf 86321931657363) (lf 132503030800529) (lf 14967070935) (lf 3293455)) (node (lf 121508719730829) (lf 11953868503918762827780) (lf 108203214755541699262988326) (lf 3408193)) (node (lf 11476983971) (lf 62127843385361) (lf 110016382146554406048989228) (lf 3482023))) (node (node (lf 1433745) (lf 26941055131685) (lf 119311307448473) (lf 2056427)) (node (lf 5838725143) (lf 170432221659158) (lf 141302345441441) (lf 3277083)) (node (lf 6375858207) (lf 56630687899719) (lf 62129454243941) (lf 3195211)) (node (lf 6778298373) (lf 1728595) (lf 16175194347) (lf 3506557)))) (node (node (node (node (lf 10000343173) (lf 131956697071716) (lf 10000343173) (lf 10000343173)) (lf 127004935774371) (lf 9003002018649834406084) (lf 141303419347153)) (node (lf 7674638256168252833928) (lf 11879702695) (lf 6241869853) (lf 1126035162746568894)) (node (lf 119309428007063) (lf 1564735) (lf 1876069) (lf 3506473)) (node (lf 2214797329) (lf 1794253) (lf 128108474212521) (lf 3244383))) (node (node (lf 9740205152083120300036) (lf 101716168335525) (lf 122610110881991) (lf 2056437)) (node (lf 46730922074131) (lf 3288702993) (lf 1008927827197329612) (lf 3326211)) (node (lf 120407060603027) (lf 175930450886704) (lf 134705543946405) (lf 3359031)) (node (lf 1008894837687255184) (lf 15906513101) (lf 9224444023324234498218) (lf 3424615))) (node (node (lf 42334217707533) (lf 10994736874783114616866) (lf 53332287332377) (lf 16443539668)) (node (lf 117108525703317) (lf 102266595197074) (lf 1843297) (lf 3227925)) (node (lf 8117414157133615939724) (lf 125907840344261) (lf 131407277777063) (lf 3522881)) (node (lf 2751766563) (lf 12396716473473078755344) (lf 132507057823949) (lf 3424627))) (node (node (lf 1140957193) (lf 11068532859376786292748) (lf 1008925627905540248) (lf 16846119099)) (node (lf 118208171548823) (lf 1531963) (lf 9445746397716005126304) (lf 3490077)) (node (lf 14966595743) (lf 14362935495) (lf 62129454243881) (lf 3342667)) (node (lf 125905692565667) (lf 6107619411) (lf 16175194287) (lf 1277980))))) (node (node (node (node (node (lf 1335429) (lf 1376296) (lf 1335429) (lf 1335429)) (lf 774711505958748292) (lf 14698602707) (lf 1974385)) (node (lf 3288604689) (lf 8707655931444491223180) (lf 6376087579) (lf 208915800211548)) (node (lf 18143619768329) (lf 138001528610971) (lf 7181475939) (lf 3326241)) (node (lf 14966579351) (lf 99135754527523827993837576) (lf 62129453998121) (lf 3424597))) (node (node (lf 13221666949) (lf 1384489) (lf 9003002018649834291348) (lf 9445818464107209818288)) (node (lf 1812127763) (lf 16040452267) (lf 6241820749) (lf 8657969249)) (node (lf 7969822186296669536392) (lf 516127) (lf 59930162274341) (lf 3326251)) (node (lf 88521357631641) (lf 5436448837) (lf 1925227) (lf 3408225))) (node (node (lf 110512261111941) (lf 101716705222821) (lf 9076770979996205891734) (lf 2023651)) (node (lf 1677893637) (lf 91882494582086001678942224) (lf 53332690001951) (lf 3547567)) (node (lf 981871590655615122) (lf 46734412161093) (lf 9003074083391570215076) (lf 3522871)) (node (lf 2886000675) (lf 14832738445) (lf 7584194661) (lf 3309933))) (node (node (lf 112710479126669) (lf 129204227498147) (lf 119311441764553) (lf 2023655)) (node (lf 1677910035) (lf 20669825044) (lf 106390194929469984315408416) (lf 3408153)) (node (lf 4228128799) (lf 125908377247941) (lf 9076870068535266394310) (lf 3342663)) (node (lf 3020234789) (lf 132505178579089) (lf 1957999) (lf 3187075)))) (node (node (node (node (lf 1409359877) (lf 1638472) (lf 1409359877) (lf 1409359877)) (lf 3154452519) (lf 12544200349672429731908) (lf 111225898279995991730552880)) (node (lf 10805715085) (lf 1433647) (lf 16846135515) (lf 17248805055)) (node (lf 10330573015638421454868) (lf 9224227824150620029082) (lf 15504023779) (lf 3227941)) (node (lf 2214846493) (lf 8560262142083443769540) (lf 128108608659657) (lf 3408215))) (node (node (lf 22541666164741) (lf 57727112241161) (lf 65427317907479) (lf 974947)) (node (lf 10403111059) (lf 1450033) (lf 123709890978005) (lf 3187075)) (node (lf 32437673631771) (lf 12819325087) (lf 13134568224772871192612) (lf 3211569)) (node (lf 123705863938201) (lf 6241755205) (lf 7449960491) (lf 3539297))) (node (node (lf 110512261243017) (lf 8560118009301034123428) (lf 53332287348821) (lf 2056403)) (node (lf 5704491029) (lf 97318390276241) (lf 15101321435) (lf 3211535)) (node (lf 10478164982626875768844) (lf 46734143692805) (lf 61029942616103) (lf 3522875)) (node (lf 11476967587) (lf 62127843418185) (lf 7315693645) (lf 3342703))) (node (node (lf 385041) (lf 837765199746654370) (lf 119311441666201) (lf 1007723)) (node (lf 5838675991) (lf 7986470935) (lf 123710025179297) (lf 3522841)) (node (lf 6375596059) (lf 1026932878649892996) (lf 9076870068535266164902) (lf 3457353)) (node (lf 55528088969221) (lf 132506252353681) (lf 1648379043718709294) (lf 3416479)))) (node (node (node (node (lf 2483200005) (lf 1753174) (lf 2483200005) (lf 2483200005)) (lf 6912598055) (lf 12544200349672429617172) (lf 132507192107217)) (node (lf 11879587985) (lf 7449468971) (lf 1810525) (lf 1153058960070918334)) (node (lf 88520954929289) (lf 103916399599773) (lf 15504007331) (lf 3408169)) (node (lf 53328528777241) (lf 8560262142083443769480) (lf 128108608430249) (lf 3277149))) (node (node (lf 40134926016521) (lf 10920940888539839889416) (lf 103367511405016791359471638) (lf 811091)) (node (lf 1220629) (lf 3288703017) (lf 123709890928797) (lf 3260675)) (node (lf 102815008792731) (lf 8657559585) (lf 130307766132933) (lf 3473717)) (node (lf 1008894837821505688) (lf 7315496973) (lf 15906726059) (lf 3539301))) (node (node (lf 900812294652502148) (lf 8560118009301034107016) (lf 53332287348761) (lf 1728691)) (node (lf 117108257235091) (lf 797232803100295312) (lf 14967070879) (lf 3326223)) (node (lf 6936696433977169445004) (lf 11953940561512800755716) (lf 108203214782563847118569510) (lf 3440961)) (node (lf 12013854883) (lf 62128917192721) (lf 132507057873125) (lf 3539313))) (node (node (lf 1433759) (lf 59926672416811) (lf 123709622395033) (lf 2056411)) (node (lf 10256777031044749778962) (lf 170432221462550) (lf 9445746397716005191888) (lf 3326235)) (node (lf 10805829787) (lf 179226167279687) (lf 57731273498697) (lf 3244363)) (node (lf 88255274378863047984037892) (lf 5839167571) (lf 132507192090799) (lf 3539325)))) (node (node (node (node (lf 11074084997) (lf 1867876) (lf 11074084997) (lf 11074084997)) (lf 127005338443943) (lf 8117540287063797563540) (lf 132507057660081)) (node (lf 1204243) (lf 12819243183) (lf 6510321749) (lf 2105473)) (node (lf 88520954912905) (lf 516155) (lf 59930162520101) (lf 3522857)) (node (lf 53328528744465) (lf 1925325) (lf 132506789159081) (lf 3277151))) (node (node (lf 84122371432581) (lf 92919941079177) (lf 122609976533143) (lf 2007267)) (node (lf 1946329107) (lf 7583703085) (lf 1008927827197264028) (lf 3350935)) (node (lf 120409073885339) (lf 175930450886688) (lf 9003074085041039229124) (lf 3408183)) (node (lf 1335331) (lf 14832738501) (lf 1941613) (lf 3457383))) (node (node (lf 24740957888517) (lf 10994736881380318601250) (lf 48933972287513) (lf 2023543)) (node (lf 117108257235077) (lf 20669825044) (lf 106390194929471084095537232) (lf 3211543)) (node (lf 8117414155484147122316) (lf 112713432342661) (lf 128108608413863) (lf 3547567)) (node (lf 55528088969251) (lf 123709085556937) (lf 132507057823917) (lf 3506547))) (node (node (lf 2214731789) (lf 11068532859376786243596) (lf 1794139) (lf 8658051165)) (node (lf 86871620378770) (lf 1414197357364863018) (lf 9445746397715736690848) (lf 3522845)) (node (lf 10671579287) (lf 15436677319) (lf 57731273269289) (lf 3178833)) (node (lf 95119098552453) (lf 5839151123) (lf 16040943847) (lf 116559507521576))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc7c413c2bf0679 0x20a64068809104a 0x154a415c3610839 0x1e2416c2170bda) (w 0xa22417c1b10352 0x1cb2182c317060a 0x1cca418c6cd0fce 0xb5431448338fde)) (q (w 0x19cc342483587de 0x20e63608734906f 0xe6c35987e30eed 0x1d4198483b8006) (w 0x1fbc3c2483d80e6 0x1d76363875c907f 0x1cdc3dac7d50f69 0x1ace35a86b29083))) (q (q (w 0x1fa436746b58006 0x210e00180710d62 0x18aa422c7e50ead 0x166c16a8257012a) (w 0x21263fc873c908f 0x2136179884b8ea6 0x198c15b82130676 0x1ee63fc87b8909f)) (q (w 0x13f2428c40b0cb1 0x1fbc3f6485387de 0x1a1c42bc75510ab 0x215c19f4859867e) (w 0x21660d0885890b7 0x1fc242ec6c50f11 0x2186171885f9072 0x7b417048638d12)))) (q (q (q (w 0x219e2ef854090cb 0xcf2434c2af0c55 0x9de17f868504ee 0x892435c5bf0d11) (w 0x7cc170486d83aa 0x21c6032809c90df 0x1382439c1e705c1 0x1afc36b4875894a)) (q (w 0x1d9e3b386d780e2 0x1b2243bc0650519 0x1c401e86cd0fce 0x1b260168112807b) (w 0x1e243cc7d90c71 0x12a4343487b8366 0x35c202842090fb 0x220642e873890ff))) (q (q (w 0x148c29082e1081e 0x149420748838d16 0x1b0439a878705c2 0x1faa441c8830fe2) (w 0x1a1c3ec88858ff2 0x1fbc37347d98c72 0x1102399c733110f 0x1b1c39d48898802)) (q (w 0x1d063f287408e77 0x3fa445c1950685 0x15a2446c17f015e 0x1962447c50f0b22) (w 0x4b41804891880a 0x1d1e3638746825b 0x1f423dec7e50f79 0x1fbc3d3489390aa))))) (q (q (q (q (w 0x225627087ed8fda 0x1d6c3d5c7ad0f55 0x226642b8342912f 0x151244dc4b70841) (w 0x1dd244ec6530832 0x1c41cd86cf0fd2 0x1cf43fc86e4913f 0x1c52450c10f0e7b)) (q (w 0xc7c42748a39092 0x229e2378816914b 0x2d23d9c7e50f65 0x35c00548a9880a) (w 0x22b61f485009157 0x1c82457c4751029 0x20cc3aa47218fd2 0x8042ce82509163))) (q (q (w 0x1ca63f787289167 0x1112378c7e90de1 0x22de26888b58cd2 0x108a45cc3f70825) (w 0x196c32985131156 0x22ee252814e9157 0xe5c1ca83b906e1 0x22fe2018420917b)) (q (w 0x1caa3d8c7ef0f61 0x1b1c37f472b8faa 0x230636187368dff 0x230e14f817b00f1) (w 0x942462c8410a59 0x7e416488c78436 0x196c1b085449193 0x2336322830e9197)))) (q (q (q (w 0x1054467c6350d0d 0x23463398686882b 0x6d2469c31f0675 0x235627b850102fa) (w 0xd0c46bc8b105d1 0x1be63f786f891b3 0xd0a46dc50f0a7d 0xa9403c48dd9162)) (q (w 0xb44100825691bf 0x238e440841291c3 0x2396243848309c5 0x1082473c3df0a01) (w 0x16ac12f48e98ca6 0xc5213cc27904fe 0x1e20a9c30d02a6 0x5ec46f48eb8592))) (q (q (w 0x5dc46fc30f0626 0x1afe35f877c91db 0x1112477c2650625 0x19a434b48f18c9e) (w 0xcbc03c48f389a2 0x1b1437e48f5865a 0x23de18f83008dfb 0x14fa3bac7750735)) (q (w 0x1e2420a48f986c2 0x1ce436086c50fe2 0x1f943c344158e6a 0xb9a362c7f10d83) (w 0x18a2173c49f082a 0x207a3c3c5fd059a 0x2104170478983da 0x18cc47ec52d11f7)))))) (q (q (q (q (q (w 0x16a42d6852891ff 0x6dc03981bc8b5b 0x6f63f287f0836f 0x1842480c85f0d09) (w 0x210a1ebc2c507ae 0xbcc0798217042a 0x1dcc1cd490385ea 0xa8403c47738d5e)) (q (w 0x193434a42a1812e 0x1141b18394920b 0x241e06f8422808b 0x24262eb85110a7d) (w 0x1faa485c2cd00f1 0x100c20e490d9092 0x22164428748921f 0x1a4a488c1db05c1))) (q (q (w 0x101c2204913899e 0x14542b34915899a 0xdac2a249178be6 0x151248cc65b0406) (w 0x246e28783610b1e 0x1b6a48ec3670839 0xc06986ad0fce 0x247e04b80788db7)) (q (w 0xf62490c20304a5 0x1c043bf81a50072 0xa6403886cd0d5e 0xf6604482350476) (w 0x1a12357c7f90f19 0x1e3635281a11132 0x248e2bc82130469 0x14ac492c6330d09)))) (q (q (q (w 0x1a1442b833c924f 0x1a8c494c673063e 0xbca495c2bf0b9a 0x15b2496c6630426) (w 0x143c335837b0b1e 0x161c1e88388925f 0x21ee0d5887a9263 0xf04499c02106d9)) (q (w 0x80c12985410a8a 0x211437449359232 0x24e61b28544926f 0xa32376c7ad0dd9) (w 0x1ae43bc493b80d6 0x1de63cb86b98736 0x104a3cbc3670a8d 0x16442a0493d8196))) (q (q (w 0x250601c8114927f 0x65c4a0494388be 0x251615f83429283 0x14a245cc34d1171) (w 0x1ec438b49478a0a 0x1e1644387849293 0x45438d87d50dd5 0x221e16180390476)) (q (w 0x139a3bbc7770735 0x21143b6494b87a2 0x1c664228718929b 0x8ea422c58d0a81) (w 0x1b0c38d47198e32 0x253e39981148d87 0x1bba367c6cf00e1 0x1f9437446c78d8e))))) (q (q (q (q (w 0x1bbe2e386848dd3 0x1c24a0c4611281 0xdd42aa48319062 0x3bc33282f492a3) (w 0x2556449861092a7 0x1b1420849578d0a 0x1c6e460871a92b3 0x210a460c34d128d)) (q (w 0x10424a3c0eb01ce 0x127c208495b8c6a 0x142c286883a92bb 0x8542f4883a92bf) (w 0xd3c4af85550aa2 0x13c1ca434f8af6 0x107c32084268bd3 0x109e32b8422883f))) (q (q (w 0x107a362c6c50d0d 0x10724b0c4b708e2 0x1ccc17149638c92 0x14aa4b3c11512cb) (w 0x14142bc89231292 0x25a649b83429293 0x212c19f496b8226 0xb8c399810c92db)) (q (w 0x1df63be839a92df 0x1a1a4b8c0c312cd 0x25d63398973894a 0x109420f840108f9) (w 0x25de440841088fb 0x1ee438a497985c6 0x7408f80508e2b 0x30c4b7497b8122)))) (q (q (q (w 0x199c28b865892fb 0x199c2fc856692ff 0x1b2e3f186ca9303 0xa3b1c7e30ec5) (w 0x10ca4c1c7e70d5a 0x15a24c2c3fd098a 0x18ec31f85f90b26 0xb540268254930f)) (q (w 0x87c2fd85689313 0x56a2fdc63b0c7e 0x9940ec498b8276 0x7e41328282931b) (w 0x26462dc8270931f 0x6f639a81bd0d0d 0x111239ac50f1301 0x6f4171499381ca))) (q (q (w 0x26563188978837b 0x14fa490c0471241 0x180c2b449978b32 0xf443084999843e) (w 0x26761fb84369337 0x15262a4863f0a85 0x267e3438635081d 0x1a6634d86450d31)) (q (w 0xe3a34dc0b705c5 0x11024d0c3bf0776 0xe8a4d1c48d0916 0x18a431583c50b66) (w 0xefc1e28542934b 0x8042878542934f 0x26a607d84448a87 0x134423588f10d2d))))))) (q (q (q (q (q (q (w 0x176431348f18cd2 0x52426049ab8bea 0x26b62fc86288983 0x1940ab49af8b26) (w 0x21c61f688709363 0xc2e18886510615 0x24144c0431184c2 0x1f2c36946518bf2)) (q (w 0x19ac1bd84488da7 0x1c363f4870c920b 0x110e22186490891 0x6f2224c5e70c1d) (w 0x17fc34a49b3819e 0x177c1008548936b 0x1b343f38700936f 0x1afc383470180e2))) (q (q (w 0x75c32c46bf8736 0x26e62ef85488e0f 0x189a4ddc1ed1039 0x1a524dec3bb078a) (w 0x9a418649bf8bea 0x1a1a4e0c3170cf6 0x134434e495992b2 0x1a1c42f82e89387)) (q (w 0xf141e38288938b 0xc35986f2878f 0x99c0ec46b38266 0x21c60258870938f) (w 0xc324e4c67b0619 0xb2c03c49cb84ca 0x1fe443c49cd85a6 0x273e167807890f3)))) (q (q (q (w 0xfa44e8c46b09ed 0x1c2a4eac4d113a7 0xc0fb86ad0fce 0x275e32685688d5b) (w 0x230a4ecc51303b1 0x1fe43a448c3812e 0x1d3e3af874e8e93 0xa124edc4c30d39)) (q (w 0x10412649dd84ce 0x1ac6358800293bf 0x1c24d9c4a91365 0xdec2f446d38da6) (w 0xfdc07784348bd3 0x19ac1bd856693c3 0x27964ad868693c7 0x1e24f3c5050aa5))) (q (q (w 0xa9c4c849e987d6 0x21b6151886c854f 0x17ea48dc65b1235 0x166c47045fb8b2a) (w 0x11623a804491c3 0x26622a1c5910a85 0x167c4c449918cce 0x20b6331882c9313)) (q (w 0x27821ebc6a707ad 0x161c443499988a6 0x240e3308902910f 0xa1a7c347069d) (w 0x1adc00146bd8d7a 0xe35d80028d6f 0x1c235dc6d100e1 0x1b5403846cd8d9a))))) (q (q (q (q (w 0x23636c808c80e3 0xe6a0e5c7090395 0x1f6c31c439b8ef6 0x1b563ee86388da3) (w 0x18e236cc7e10c71 0x1fe40e546398fbe 0x1c263ea876e8397 0x1f4a3b7c7d50f7d)) (q (w 0x1f54046477b8faa 0x1dc63d68770811b 0x1d2a3c8c7ad0f21 0x1fbc368474b8fde) (w 0x1db63f2876c8da3 0x1c7a36ac7e50da9 0x1f9c366471f8ebe 0x1ac63f486b08d9b))) (q (q (w 0x1d923afc7e90ee9 0x1f8c36e47658fc6 0x1b863f186e08dbb 0x1c42387c7e30e1d) (w 0x1f8c3e247118fc6 0x1ade3e586b68eeb 0x1c2001c7a10005 0x1e841cd40718f42)) (q (w 0x1bde3a886f68737 0x1af2393c7510e4d 0x19944cc46bd8ea2 0xf660b383d88ea3) (w 0xe8a1a7c663069d 0x1eb614487a18bb2 0x1c2c3bb85cf03ed 0x2a385c9830d6a)))) (q (q (q (w 0x191c2b747bf85b2 0x195c212456b8ad6 0x193c21147c58c86 0xb6418947cb8c7a) (w 0x12ac33787768fa7 0x1f563458685093a 0x101407c81410169 0x171c40240f985b6)) (q (w 0xb6c45447db9002 0x1f7e32d85468fbb 0x10923f0c64b1199 0x20aa3f1c3c50782) (w 0xb6c3df47e58cb6 0x1f9e28886588f7f 0x19ac1bf47e98cb6 0x12523f7c443088a))) (q (q (w 0x20cc39f47f98cfa 0x233617a82e31057 0x260e13289c90745 0x16f2474c63f11d1) (w 0x21da4ccc5ff0a2a 0x9040924877862e 0xbdc07282418246 0x1aa431549c98412)) (q (w 0x170444f49e187de 0x1aa428049eb856a 0x193c21049ed87de 0x19414149ef8c7a) (w 0x2bc08049f1862e 0x66c0a540af82fe 0x17fc2b3417f894a 0x7a411d49f38cce)))))) (q (q (q (q (q (w 0x15041e0836c83d3 0x1d9c1bc49f58a8a 0xaee15d861086f3 0x1d9e01c84611261) (w 0x972498c6530881 0x16be2d780030e4a 0x1baa392c6530acd 0x25341c546eb8e12)) (q (w 0x111c34687248717 0x32c17147258886 0xe42c3823a929b 0x27e607282f093ef) (w 0x84c2bc85050aa9 0x1abc37249fb8cc6 0x27fe2d9860493fb 0xe1c29687b10ed5))) (q (q (w 0x14142bc852a9403 0x28160f388d89407 0xcfa503c76f0e6d 0x23741714a099162) (w 0x1edc39d82e49417 0x22c417047b78a5a 0x283e01c880e941b 0x28461ae858f0a7d)) (q (w 0xcf24cbc35d132d 0xcfa509c2b30642 0x104a50ac1910646 0x104e3af8411075e) (w 0x285e017801b0475 0x1dda50cc7cf0be1 0x1ac435a86cf0bd6 0x286e0cd833e8bd7)))) (q (q (q (w 0x2876019819d0229 0x1a5250fc1df0a55 0xf8c27e4a21863a 0xae615c823a9447) (w 0x289611d81c10471 0x1aea513c5130a8d 0x101c32c4a29833a 0x143c2c785409457)) (q (w 0x287e2848a1e945b 0x28be25385cb0d05 0x12b20b5c16b0601 0x6741a147798ef2) (w 0x1f1a519c2c11463 0x1ac22eac5d50736 0x28d636787c783ba 0x1b3a51bc03906ad))) (q (q (w 0x142435a4a398e42 0x19d434945098eee 0x58c1804a3b8bea 0x28fe339887c947b) (w 0x28f61918a3d067d 0x29063f886c1081d 0x257242cc49f10b1 0xb0c445495d88ba)) (q (w 0x290e3c887449117 0xfe424d8a410d0d 0x3140ca8942948b 0x292637b877c948f) (w 0xbfc18085ab0266 0x103a525c301014e 0x882526c5290c6e 0x217c4684a4f8556))))) (q (q (q (q (w 0x294e42f82e094a3 0x171c0f68a558d0a 0x1a14449860894af 0x29662f385508c13) (w 0x1a2a52dc2130471 0x194c21148999132 0x13444444a5d8c7e 0xd8452e854494bf)) (q (w 0x3a44214a618cb6 0x9b40ec4a6381da 0xff41ff883a94cb 0x1f2c1df89ee94cf) (w 0x12bc26784fa8f97 0x140426989e894d3 0x2c408049e989f6 0x1d0e3b7874294d7))) (q (q (w 0x1dbe109892d0aae 0x1eda536c3e90731 0xc9c36747b783da 0x29c60c684fa94df) (w 0x1edc31b88e305c9 0x7ac51a47b783da 0x242e16a890a91c7 0x28d64a98a430ea1)) (q (w 0x290e16d813b061d 0xb924e5c2d91395 0xf841e442e583ea 0x29d6320844094e7) (w 0xaae15482ab0d29 0x3da53bc77b0eb1 0xbcc35b81710dc6 0x64c19f4a7985ee)))) (q (q (q (w 0x1fc253ec32714f7 0x11d42114a7f8daa 0x2a0e32b84209503 0x15b238cc7190685) (w 0x8140054a858a1e 0x29643494a8783fa 0x27de16189f694b3 0x1f02384c7090f51)) (q (w 0xefc2a447a98f22 0x2a2e0cb810e9513 0x43a546c9fd086d 0x15224fec43513fa) (w 0x1cc2547c36b004a 0x1e140874a9190f2 0x1eda3c2c1950822 0x32c46647b78196))) (q (q (w 0x2a5645882e29527 0x183e1e885870c1d 0xc7427288970681 0xd0634986950986) (w 0xdb244bc19b09c5 0x7b45014a978052 0x250606189409407 0x154254cc363120d)) (q (w 0x100420e4a9b8c6e 0x2a7e1fb8432953b 0xd0a54bca970a7d 0x3fa3d7c7af0eba) (w 0x111c22081870152 0x228645082f4830f 0x10e2550c3d109c9 0xdd41c447a98f52)))))))) (q (q (q (q (q (q (q (w 0x20cc1704aa38af6 0x171c2c08956954b 0x2aa63f68686954f 0x1a1244ac8950d0d) (w 0x27ac44f8aab8cde 0x17045554aad856a 0x2abe1a284249557 0x25da3dbc34d0f6d)) (q (w 0x32c343894d0c6a 0x1a2a4bbc0cb10c2 0x2a9438b495592aa 0x2ace05d82e29563) (w 0x13ea55ac6cf0d62 0x125c2104ab7896e 0x253c1744ab9816e 0x2aee0618195129f))) (q (q (w 0x227a52cc4c314b1 0x1e3a55ec4c7098a 0x68c1a14abf90aa 0x68c44f4ac18582) (w 0xcf41a18a7d064a 0x128c337875d1587 0x25544ab87d70932 0xb823ebc6a30c22)) (q (w 0x1dda114c2f30452 0x1a141d98ac58932 0x19c43434ac78d0e 0x108a565c4991593) (w 0x2afc3434acd8c92 0x107a4c2c671130a 0x8a419e4abf81ba 0x8a63ae873b0e8e)))) (q (q (q (w 0x2f605e80c90d61 0x1c92064c2a90441 0x61434b472586f6 0x110c327840901fe) (w 0xbda567c4d10882 0x2b4633187930e8e 0x18dc17b87430aa9 0xdd431bcad1086e)) (q (w 0x2b4633180ef08b2 0x1512569c3f10c55 0x2ae43434ad583b6 0x1abc21c4ab985c6) (w 0x83c105884295af 0x1264251875e95b3 0x27ae2e589ea95b7 0x233c4ae4add858a))) (q (q (w 0x215441f849f0d4a 0x257622b8112919f 0x2b7e0d086a50685 0x27ac44f85d3058d) (w 0x1a1c345866f0ce2 0x1a124f5c6cd0e5a 0xb1c570c66f0b8a 0x12642518aad0efa)) (q (w 0x1b5c366872d13d6 0x1cb63528325064e 0x21543a989eb867e 0x2b8e352873f1092) (w 0xb8a572c2d10c45 0x4140838a099412 0x41e09c8494820b 0x199c34981890d29))))) (q (q (q (q (w 0x196c47c4ae78bf2 0x1344354869291f3 0x1cd62c6873495d3 0x278a575c01306b1) (w 0x2bb6287892f149e 0x15a249dc2d11275 0x278a577c5f30a2a 0x1ad2578c5f30a2a)) (q (w 0x1ac43974af383ca 0x2bd605f82e28e5f 0x2bde0f281f50d62 0xa5614a82910aa5) (w 0x154e26886690881 0x138404581750d75 0x49a57cc29309ce 0x2b2257dc12b02f2))) (q (q (w 0x141c2844ac9893a 0x19bc2e186848a13 0x22b623888ac95fb 0x102e20580ab0929) (w 0x28ae33b86691455 0x2bfe15282a903b1 0x2c0601c84610229 0x19ac2cb837b0add)) (q (w 0x247e0bb891e8adf 0x2a581c2c30679 0x2c1e1018b0583f6 0x273a584c4a51129) (w 0x24c12949cf853e 0x16143db4b0b849e 0x1fc44f247b788be 0x279639c883910ba)))) (q (q (q (w 0x15c2586c49f0d0d 0x1a5a587c5150be6 0x107a588c4cf0cee 0x95a589c0dd08ea) (w 0x215451f4b15809e 0x14142ba852a947f 0x1a5258cc5c7162f 0x173c3be4b1b8bfa)) (q (w 0xdc258ec6d70b86 0xb3c43b43718782 0x2c861ba8384963f 0x246407086530849) (w 0x1040ff82569647 0x1fb43454041859e 0xdba592c4e70fdb 0x2c9e2118421077e))) (q (q (w 0x2ca625d84b30745 0x24641b58b230a22 0x20fc42a899e9647 0x12940cd8b24933f) (w 0x2cae2588494964b 0x1fc436087b31499 0x3bc3d48550949b 0x18e23d4c66306ea)) (q (w 0x20ea31cc4370f22 0x2b1a1a4c34906a2 0x14144a84b2d95fa 0x4ec0af4b2f8aee) (w 0x68c2734b31862e 0x10142124b3387a6 0x145c10e8568966b 0x7cc2e48b16966f)))))) (q (q (q (q (q (w 0x2c5e3d58aa08b93 0x2ce6585805304a5 0x2482542c5911509 0x7fc4ef49218b3a) (w 0x2cee070800a93bf 0x2cf6323863b0a81 0x1abc3dc8a9b086d 0x224043860c9537)) (q (w 0x14142bb852a967f 0x205420088169683 0x1a9424f89769687 0x20cc1714b4588ba) (w 0x25964b2810e968f 0x15fc5684b4988b2 0xd440fa852c9697 0x2d3625a83a28a5b))) (q (q (w 0x217c3454b4f895e 0x2d2e1098b4a96a3 0x2a2a4b6c96d05e5 0x1a2a545c0ef08ae) (w 0xc7c4664b538d42 0x2d5e1b0842296ab 0x54e322864b02a5 0xb825acc2690625)) (q (w 0x7b447e4b5b8e76 0x1525aec5790a0a 0x2bec0804b5f8122 0x2d8e375811296c3) (w 0x67e1e9819f0712 0x27d2421c0bb1085 0x1e124fac63b0c8e 0x1d1c36c47858952)))) (q (q (q (w 0xb0c11a46d992a6 0x68c35d4b658afa 0x2d9e19e83430642 0x3e24eec1fd13b9) (w 0x14544f940f981ae 0x266633a899893e7 0x23b2578c59315e1 0x17744cb48ed80e6)) (q (w 0x28462878a10932f 0x2112532c2d914c9 0x19a457448458a1e 0x23062bb88c095d3) (w 0x27724efc2cf13bd 0x19c452249dd8bb6 0x2bb62c78aec948b 0x24ea328c6670ca1))) (q (q (w 0x196c591493b8bc2 0x248649089349647 0x1c9249ac2d91305 0x198454d47258cce) (w 0x1dbe331876e9307 0x1ea242cc6a510b1 0x11840cf47a988b2 0x18de3328636833f)) (q (w 0x299254dc2c51559 0x1a945924a658a32 0x67e01a819e955b 0x2a6a3c2c0c50f09) (w 0x11d452e4a9b8d46 0x14fa592c8f906c2 0x1fe25b4c65b14ba 0x16dc18a4b6b827e))))) (q (q (q (q (w 0x113c4bc4b6d8cf6 0x128625080cf07ee 0x9a42ec85f30b79 0x2dc609f815e96df) (w 0x10820f4c58503d1 0x7e44c64b739652 0x20324c6c2d90a2e 0xc7c34b8b758cf2)) (q (w 0x1cf417a4b77863a 0x1c0638081a496f3 0x2dee268846d09f5 0x2df60f581dd0d69) (w 0x1a2a5bfc499113d 0x2e0e2e78b818946 0x13444d4c4091351 0x19f409f830e970b))) (q (q (w 0x2e261308282970f 0x1f4a5c5c5d70a81 0x19d44df47d38cf6 0x1c603887cc937f) (w 0x26b25c6c0690519 0x9b43e949ad8b1a 0x2e461bf844a971f 0x2e4e31483bd0c45)) (q (w 0x107a569c36115a5 0x32c2084b958772 0x19f43df88ee972f 0xb7a477c317027e) (w 0x1aa44124b998e66 0x18b43424b9b9032 0xcf44588864973b 0x2e862f183a2973f)))) (q (q (q (w 0x1eb614485e10f59 0x1e25d1c2c31291 0x14643e98aff0302 0x263c4f8806b0746) (w 0x23bc18b82d903f2 0x23d24f8c265000e 0x176c5d04ba580ca 0x1f4c25d83a29743)) (q (w 0x1c477831702ba 0x178c3cb4ba784ca 0x27343d6479783fa 0x6045d2800711de) (w 0x99418b830d0626 0x2e841454ba985b2 0x21244964bab83fa 0xb0c19e8753175b))) (q (q (w 0x209441186a3175f 0x27c43d6831d100e 0x23bc1328ba51186 0x20924f8c317000e) (w 0x207c41188071746 0x207c2e388249747 0x2ece25d83c89763 0x9945d58bb11745)) (q (w 0xc1c5d4800711de 0x2e9418b89f1174e 0x26ee4dd8804860f 0x2eac1838789100d) (w 0xc5c00388ef04ca 0x273c4c74307974a 0x27c45d38181060e 0x23aa183cba5062e))))))) (q (q (q (q (q (q (w 0x27c64c789cf859e 0xc1c4e5c6791395 0x8744c64307862e 0x1ac5d28934931b) (w 0x2e9600388ef062e 0x2e7a5dac3171395 0x273440f88250d46 0xabc4618ba70302)) (q (w 0x9945d581cd0506 0x201c18b800711de 0xc74183898d174a 0x21544934bb7976a) (w 0x1a8c58187550f62 0x20945d88bb98b06 0x2e9c0c089cd103e 0x1c4778bab1186))) (q (q (w 0x26345d28807062e 0x7640ed8bb5063a 0x9941838517176e 0x2ee44124ba785b2) (w 0x201c5d5831d103e 0x2edc0ec81db176a 0xc1c4c687ad0a2e 0x16fc00388ef05b2)) (q (w 0x2e9418b8ba70512 0x228c496430784ca 0x32c3fd47ad9246 0x2e9e06086b09147) (w 0x1425dbc62f05e5 0xf140ae40938126 0xc3418e8bb882bb 0xe8a5dcc5c70cda)))) (q (q (q (w 0x99400388ef1332 0x1cce399810e9777 0x212442a8b9d05e5 0x82419e87530eaa) (w 0x2ef614181d9055e 0x129c17a8165113d 0x2aac5ce82b50ce2 0xcf419f86850d16)) (q (w 0x20e442487570fe2 0x2ef40ed82e10e62 0xc3418e88f500f6 0x1f6c40286a30cf2) (w 0x263428b826505b2 0x2ea633c8ba88fb7 0x2e945d587ff0fb6 0xc5c00388ef04ca))) (q (q (w 0x295a3edc98d060e 0x209440f86a31772 0x1ed43f889268fff 0x1ffa493c7371072) (w 0x2e945d587db1752 0xc5c132800711de 0xc744e547db85b2 0x20e43ab8b031773)) (q (w 0x2ef25dfc6a305c2 0xa2c35185bf1772 0x2ea43ed81db1376 0x9945d28bab05b2) (w 0x145c18b800711de 0x1c7c11c47db931a 0x2eac3c48ba29773 0x9943e9813713e2))))) (q (q (q (q (w 0x17642df8317174a 0x1f6c00388ef0746 0x206e0f6881a9747 0xb640ec8aff0445) (w 0x23ec58c4aff84ca 0x20044018aff03b6 0x2e8c401c7db1003 0x27c449a85191756)) (q (w 0x2e9413287d3026e 0x1c47783a3062e 0x23bc1d185d9104a 0x200c4024aff800e) (w 0x27c428c89351756 0x2e9457f8289139a 0x23bc1d187d3026e 0x200e1328317000e))) (q (q (w 0x2c0a5d1caff1775 0x20725ddc6a3141a 0x2eec3d6c8210f5a 0xabc4e688031746) (w 0x2bfc145828903b6 0x24d43e9831d026e 0x9945d28bab0746 0x1f4e18b800711de)) (q (w 0x2d92401c317177d 0x2eba49ac2131562 0x1a8c33c830d063a 0x2eac16c88031036) (w 0x1c4778265174a 0x2ea43d64803862e 0x9945d28bab03b6 0x200c18b800711de)))) (q (q (q (w 0x25223d6c2af063a 0x178440e88211376 0xabc3d6828b0b7e 0x23bc1328ba51756) (w 0x89c3e98317000e 0x76c3ff47ad9006 0xb6414482830bc2 0x23bc1328ba51756)) (q (w 0x1ffe3e98317000e 0xc5c3ff87ad1395 0x74c40088048f5b 0x263c14482830bc2) (w 0x2a5419e47ff84ca 0xa2c1e28161016e 0x2014351880103a6 0x1ffc157831d04ca))) (q (q (w 0xb4c47a41d3862e 0x1eb43ff88c303a6 0x23bc1328bab0fa6 0x2ed418b8ba5000e) (w 0xa2c09b815c83a7 0x230c0e981f913e2 0x2eac3d68bb50ffe 0x1c4778265174a)) (q (w 0x5763ed87d3062e 0x74e2e481f311f5 0x7e60f688fb1405 0x1b3a2e4c0e705ed) (w 0x1eb63af82b1057a 0xbda3e9c2bd113d 0x7b411b47db8142 0x2006198869c8fff)))))) (q (q (q (q (q (w 0x2222401c669159d 0x7fc5c6480588d2 0x20760d186d69037 0x1aea410c2b715bd) (w 0x8e201dc03b0d96 0x79c16f46cb8422 0x926124812a91df 0x25c247dc64f0895)) (q (w 0x7541104949832e 0x263e5be877683ab 0x68416187af1541 0x27c6255868a9397) (w 0x1ad45624a038b96 0x2b3e2e5868a958b 0x2b7257fc5cb1701 0x120c56e4b8d8932))) (q (q (w 0x2e96180833d1747 0x1a1a219c3750865 0x3bc5494ba5974a 0x68c16283429753) (w 0x2ebe0f28ab49757 0x20525dac34d1279 0x2ef632d8bbb968a 0x139256ac34515a9)) (q (w 0x107a5dfc4e10752 0x24bc40f4bc186c2 0x2f0e4118817101e 0xd0a5e2c62d14ad) (w 0x2a544454bc7941a 0x2ac411d488b8186 0x164c1f4838e9793 0x2f361b2800a9797)))) (q (q (q (w 0x1424b8c19512e1 0xd7c1df88e70122 0x24545e583a3072e 0x11ac2c98af107d2) (w 0xabc1194bcb86f6 0x1524311820903b6 0x16342eb85f315de 0x12c42038b6a979f)) (q (w 0x2f4e1b383a297a3 0x2dba5eac4670fc9 0xe8a5ebc5150cf6 0xdec44489a10916) (w 0x2e5a5eccaf10b26 0x2ce25cbc63108be 0x24862878b071242 0x9e20e80270841))) (q (q (w 0x2dc061889b0ff9 0x3841b4841e97b7 0x19e416c897e97bb 0x143c2ef88f892ff) (w 0x12dc2008bd497bf 0x18b4352897297c3 0x2f8e177833e92e7 0x219e100850f10cd)) (q (w 0xbbc39680350225 0x1d5c3f88adf067e 0x68439c88390dda 0xb7432c4be588c2) (w 0x2a5b7c51516de 0x27ac56f4be785b6 0x6843ab87f11756 0x2ad43ae8a7c93d7))))) (q (q (q (q (w 0x2fa616282b50fee 0x106e329841b0a8d 0x18b441988551571 0x1d8451b82389573) (w 0x227c50b87730532 0x2ed250bc631127a 0x198c4094a3788be 0x2ed62fc85689027)) (q (w 0x2fae0d086a70685 0x2fb60f382b71791 0x2fbe31686a314ad 0x8825f8c6a5067d) (w 0x1a9c5f14bf3839a 0x4f424a4be38342 0x44c375876697eb 0x118401c842f085a))) (q (q (w 0x10be18e89da885b 0x1bae28782010a89 0xe8a3b3c31d067d 0x1934288836717ea) (w 0x125c26185410a92 0x1a143438aa10b7e 0x1d543ad88550f56 0x122c34949db8c5a)) (q (w 0x252e353894a9543 0x1bba4f4c82f13d1 0x1e2377c62d0d46 0x10b44e54bf58bfa) (w 0x205c39a88250d4e 0x203c23081a106fa 0xf441c58bea885b 0x118401c82c30b0e)))) (q (q (q (w 0x76c2df8a548717 0x163c287891b11f2 0x2dc0de49cb8c5a 0x119c5ea8423092e) (w 0x208c33088171686 0x18b432d83611396 0x38420f41bd881a 0x2c22689cb86c6)) (q (w 0xc1c18b8a4309ca 0x1e0440683db0cf2 0x227c3af8a3d02ea 0x125c25184990ffa) (w 0xc74343897315fa 0xcfc3a487f11012 0x20e416082b70566 0x2f1c3aa87a70e62))) (q (q (w 0x1e2452b8aa505c2 0x18b41c181bd103e 0x1f7a1edc6a50342 0xd142df878183b6) (w 0xb0c1c5878d178e 0xe2e35281a10c5a 0x108421e80c90d39 0x295e0eb84010cb6)) (q (w 0x1d743b3c7670d39 0x1a1c44a87f70986 0x197c32c8a57092e 0x196c35281a10c5a) (w 0xd9c21248958802 0x19d433b83a30976 0x16342fc8569112a 0x10041c588250e6a))))))))) (q (q (q (q (q (q (q (q (w 0x1ff432f842d0a1e 0x11844b380b71292 0xf6c40780390342 0x198c411438b8cb6) (w 0x44a1c5c38b085b 0x1b9c177c33f05de 0xe2c3c48aa50eaa 0xf6c407803908c2)) (q (w 0x201c40c81a10d4a 0xe2c5dd88188717 0x17e42c986208717 0x205c26889d087b7) (w 0xf6c44ac8230cc2 0x17aa4a4c52b0b7e 0xb8c3058a3d0176 0x1d7439d877b101a))) (q (q (w 0x100c2678b6b0e92 0x1fcc1e783d508fe 0x255c1d187eb0fee 0x16fc2f185db0d0a) (w 0x1a8c0de880f0c5a 0xa641bc43cf896e 0xe1c11c8b030862 0x1dc436187570222)) (q (w 0x20e40ce81910dda 0xb8c4b387390e6e 0x161c01c82c30d46 0x2d0c2328bda86f3) (w 0x19941eac815102e 0x143c3ef834506f2 0x2f240ed865b0a96 0x203c2c382c30072)))) (q (q (q (w 0xde640a86a3037a 0x2d0c26884650881 0x208c1bf8661102e 0xde4218c8150cbe) (w 0x20240f581dd079e 0xe42c38bed1792 0x222c0de87fd101e 0xde640a86a30586)) (q (w 0x12dc4b0897b1159 0x29b401689710ffa 0x259a1e7c47106c2 0x12dc1ea84fb031a) (w 0x1ff421484d108ca 0xe439a897106fa 0x205432d880f0862 0x17ac2cc83ce8bd7))) (q (q (w 0x20541bc88251736 0xde6403838b09ba 0xd5c0ed802f0465 0x15cc2c385490532) (w 0x285c2df86cf0ec2 0x2e740b3875f0ee6 0xb0c5818aab0686 0x126c253851d0d46)) (q (w 0x1d5c39b86c3132a 0x1bb450e88390fe2 0x217449e83450196 0xbe318894d0e72) (w 0xb5c41784cf10a5 0x175c2ef829d0746 0xf6c4d785690bba 0x22541f4850f0bf2))))) (q (q (q (q (w 0xe8a16bc65f07d2 0x17ae33b83cf87c6 0xdf42688ae909fa 0x6342fc8735179e) (w 0xe42bf89431046 0x197c2b982d7101e 0x166416b4761900e 0xdcc1e5838885af)) (q (w 0x17e42c687350c42 0x2fb440485df085a 0x1d8416b880f0072 0xd1401788251736) (w 0x217436187fd127a 0x125c25486ed0ee2 0x25344ca87390e6e 0x137431883790196))) (q (q (w 0xe62017c8070716 0xd14456841f12f6 0x16fc344852f092e 0x15cc2bc882307b6) (w 0x11c4403862f0c5a 0xf6c21642d787d2 0xfa416b852b0b7e 0xe8a16bc8150c5e)) (q (w 0x15c4587864d1226 0xf2c1f1838906e6 0xabc10485bf0c4e 0x17e45e482370a56) (w 0x203c21880390b0a 0x2094317865f05ae 0x137440f8bef1736 0x1b0c39c87710716)))) (q (q (q (w 0x20e43f887370f6a 0x201c017878905c2 0x1d86332881686f3 0x197c2bc88231796) (w 0x125c1f48949100e 0x32c3db8995101e 0x2e6c39b87b506f2 0x1e245f782e1104a)) (q (w 0x40c317802f103e 0xbe403838b09ba 0x1c5c58182ed0471 0x11645a18ab90eaa) (w 0x6f440780390b0e 0xb0c5f7881f0cb6 0xde640a844d0d46 0x246c4d7801f0125))) (q (q (w 0x7405480e28127 0x13445f08423116a 0xe3c04983810802 0xd841f485990732) (w 0x614198401d8cb6 0x19e434c82a90127 0x15a457484d1116a 0x17e42c688171686)) (q (w 0x203c21884590a1e 0x1134081865f003a 0xf3c313401d902a 0xabc2df86750cee) (w 0x2f24295881715d2 0xe42c284590bf2 0x1fc416b880f0862 0xb8439b88390f6a)))))) (q (q (q (q (q (w 0x2e6c00e881f0f12 0x13743178379104a 0x7601788070716 0x59c24d8325113d) (w 0x2aac51986870686 0x1a8c1618a2f1606 0x20e43f887570c5a 0x2f2c21642d7929a)) (q (w 0x203c16b88251736 0x74229845f102e 0x40c32f8807005e 0xb8200ec38b09ba) (w 0x17e4574402f924e 0xde625d8bdc85af 0xe2e1b385e30a91 0xe3e318849f12f1))) (q (q (w 0x200a1e7c4a912f1 0x11ac27f443186f6 0x1dce31883ce8a57 0x1ede25a847111cd) (w 0x268439d869b083d 0x1bbc1d187f706b6 0x110440f89f309aa 0x119c0de837b0b2e)) (q (w 0x1b220dec4010cbe 0xabc4ed825717c6 0x16fc10e878d0016 0x143c59185411672) (w 0x40c3168591177a 0x118435281a1003a 0x7945f4469b901e 0x1a6c40f8aa70dde)))) (q (q (q (w 0x76c06380c30ffa 0x2f9417082e30dd2 0x203c1e882fb13d6 0x40c3168825037a) (w 0x1004352801d044e 0x23a234dc8190ec2 0xdec4f18497030e 0x1fc4407868708ce)) (q (w 0x18b432f883917ca 0x61e20086a50206 0x119c4f18bd911d1 0x28ac059800a8d93) (w 0x19dc25984d5092a 0x15a42eb8bd3043a 0x143c59188450a8a 0x17e42ca8401177a))) (q (q (w 0x1d7436382ee8167 0x2cb412b87f7005a 0x79440486b505a2 0x1184059881f10de) (w 0x76c3fe86c9101e 0x2dc06380c30176 0xbec0c382e305c2 0x197c34d85950bf2)) (q (w 0x7411381030c5a 0x20643b086a50342 0x61e5e985448167 0x1a943168aa91295) (w 0x1a6e33b83a285df 0x1d8603c84d90889 0x1092059c0b30859 0x20221c6c421071a))))) (q (q (q (q (w 0x17342a0878d8402 0xc7434e488b8b7e 0x244e2ee83a2912b 0x240643785d11201) (w 0x2054065845d071d 0x27e2059c8190166 0x14542b8438f863a 0x36459d445d8bfe)) (q (w 0xdec498856c9287 0x2ba2498c46b0b2e 0x1a8c412494993ae 0x25262ca894892c3) (w 0x28ac33a87cb0745 0x2c05880a90cb2 0x119445a865b1232 0x10345a1881709a2))) (q (q (w 0xf5431e869c8f97 0x1cec17882e3063a 0x197c3f587f71092 0x2cc332881709a2) (w 0x1a6433c809287ab 0x1bbc4128b9b15d2 0x158c3e5881f07aa 0x82410f821d0abe)) (q (w 0x197c22084dd003a 0x134423288b501ca 0x19945a180b3102e 0x64455a4093881a) (w 0xcfc0f282c5056a 0xbb4170852d067a 0xf543ae873b0f66 0x160437787f70fe2)))) (q (q (q (w 0x252440f88250d46 0x743178093111e 0xdec40788b501ca 0x13442068b430882) (w 0x205c32f80b308ca 0x243e540938cca 0x11041bd865b1242 0x1194268840d1686)) (q (w 0xabc12743d5902e 0x1dec170860b03b6 0x1bbc3fb87f30e76 0xf5440f8bb10b02) (w 0x15842ad88250d46 0x24c2f385f90aca 0x1194220837b101e 0x199440b8b4309a2))) (q (q (w 0xbec059801d0cbe 0x2522049c40d0206 0x150c40443d58bf2 0x1a8c5ce85bf0b9a) (w 0x13f433a85ea8a87 0x150c4128b9b15d2 0xd143b987fd105e 0x117c5cb893d092e)) (q (w 0x137431889e3101e 0x217405984d10196 0x253441c87f10e72 0x157e287801d0b22) (w 0x24f4445844d14e9 0x150c3518345173a 0x157c2fc8565104a 0x18c432f85910a1e))))))) (q (q (q (q (q (q (w 0x2cc332881709a2 0x20e43f8873910ba 0x157e00e821f129a 0xdec40186ef1735) (w 0x18c451b880f08d6 0x199440b84dd0206 0x24f41a285428ac3 0x2f0c2fc845f104a)) (q (w 0x1644287855f0ad2 0x21743f88561103e 0x19944a687391072 0x74318865f102a) (w 0x76049854b0166 0x10b2049c6750745 0xb44404401d803a 0x10b623584308167))) (q (q (w 0x1084218c0dd0ff9 0x151a2afc497094a 0x255c1f985bf0772 0x25631683cb012a) (w 0x103a2b0c9330a8d 0x18c41a6856388b6 0x1dce56a840e8bd7 0x1e2307c2c30c1d)) (q (w 0x18bc47e49218096 0x5c06087c69267 0x1a623e3c2e305c2 0x2f4a49ec5e70986) (w 0x18401549498fd2 0x1b142f540618406 0x17ae31686a5093e 0x1a742d384cf0745)))) (q (q (q (w 0x1bc59f85e70be2 0xd0c18e8167034a 0x1a143fb875d1606 0x206400e862d0cbe) (w 0x1b163e487030586 0x59c24d86bf0349 0x28bc5558687006e 0x1fc411c8b030686)) (q (w 0x1cdc41c86c30eae 0xb0c31689b3003a 0x2b240d246bf8b0e 0x172c369889f0e0a) (w 0x1a14555829902ce 0x1d5c3f882351606 0x1cdc41c80370d86 0x18b41708bc9178e))) (q (q (w 0x243a0b3c2c3003a 0x178c2ed83a3095e 0x1b120d2c65b0a8e 0x16fc2f186851126) (w 0x28bc3bb42998c5a 0xa62362c62d1556 0xa662f185db0d36 0x2d0c32d84690abd)) (q (w 0x1a6e214849f102a 0x26e310809b0c45 0x2a381c1ad10e1 0x2c32382c0db01aa) (w 0x1f32438c62d0d4a 0x3f419848938006 0xc942e58b7e921f 0xcf434286871556))))) (q (q (q (q (w 0x64c0d187570fe2 0x18b41708bc71072 0x26862598bd292e3 0x29f43428b8d0d0d) (w 0x25c441c87570fe2 0x25c6351862d05c2 0x274619282b50679 0x4ac07e804900f1)) (q (w 0x45c3b049d7824a 0xd0c15782570092 0x2dc0ed89d7031a 0x1d7439d82e305c2) (w 0x2dac16e41178cbe 0x19041ae85448ec3 0x1a3448a84410746 0x278c0e689f30d56))) (q (q (w 0x2bb4497858f0e6a 0x20524ebc37b0a1e 0x194c34388710abe 0x164c4c087f10c7e) (w 0x21944128b9b1072 0xdec4eb881f17de 0x1fec316865f08de 0x205c3318823003a)) (q (w 0x275e403869f0cca 0x25fc4edc31f1019 0xdac3aa800b1606 0x143c20081a51572) (w 0x197c5c286631046 0x1fec332881708da 0xbb458141a5803a 0xbb641c86bf0eae)))) (q (q (q (w 0x13e425c82990ac1 0x1f1c05b812b012a 0x1ff40d782ed05c6 0x18b40d288151366) (w 0xb0c33188230a1e 0x199440b846d09a2 0x20240ed801d0ff6 0x161c26e816703ce)) (q (w 0x13e204ac80f104a 0x841b689a70772 0x126c36240218a92 0x2c0c3aa88550d0e) (w 0x842ad869d063a 0x30414c812b16fa 0xb8c3e381af016e 0x20544d982ed0ffa))) (q (q (w 0x18f4320865b0882 0x76c0f38809012a 0x1374268846d02ce 0x197c41286ab0b0e) (w 0x205c00e87fb0c5a 0x201c17c869f0cca 0x208c28789d7101e 0x158c40a40218cc6)) (q (w 0x26e442283450cb6 0xb8440481db0bbe 0x1fc439d86c110e6 0x2e6c34d86870fee) (w 0x18b401086070b1a 0x208c00e87fb0c62 0x1a7c33288170cc6 0x864eb880f100e)))))) (q (q (q (q (q (w 0x125c0b3cabf0ff9 0x2054343897308d2 0x20e41a2834d0fe2 0x2fbc43289331736) (w 0x8440f87890b0a 0x18b440389d7101e 0x199440b801d0ff6 0x3ec5e640218d3e)) (q (w 0x24bc3928395043a 0x1644237837b009e 0x1a741c787ee834b 0xe8c33b84d5080e) (w 0x76c42285dd0bae 0x212439d820905c2 0x17e43f587f7111e 0x137434d86ab0d0e))) (q (q (w 0x69434f862d0cbe 0x208c33288170042 0xa6600e87fb0cc6 0x8745a785ff0ad1) (w 0x205c20087cb0842 0x28aa176c5910a1e 0x134420384b10ec2 0x17fc44a88268ac3)) (q (w 0x2e841d188090cea 0x26cc00387fd0ac2 0xf04176881506da 0x76c05b85410a8a) (w 0x1d7439d82e105c6 0x2e1444586850fee 0xa6440c8b9b09a2 0x143c34f862d0cbe)))) (q (q (q (w 0x205c01081a50b22 0x1fec33188230cca 0x1dcc1704299803a 0x1fdc3f8873b0d82) (w 0x205440c849f10e2 0xa64226846908da 0x205c00e87fb0c62 0x208c2c8850f0cca)) (q (w 0xbc214cc0210cc6 0x1b7c36780f7064a 0x26e440481e1174e 0x103c5998209068a) (w 0x223c53e82e1047a 0x1cec08b86c10f56 0x34406088490eba 0x1fdc3f887f50bf2))) (q (q (w 0x116c35589590fd6 0x197c26e869b10e2 0x264434f86310c5a 0x69440785910a1e) (w 0x208c33288170042 0x190400e87fb0cc6 0x45e14c865b102a 0xb3c51e88771019)) (q (w 0x173424d8809113e 0x1a1c5178aab0a72 0x1fc44e885430d0a 0x1cc441c87490eae) (w 0x205433188230c5a 0xcf2176c07b0cb6 0x94436782af064e 0x6fc10e89d10d62))))) (q (q (q (q (w 0x1843fb800b0eba 0x198c41185910a86 0x1594400406180f6 0xb3e167825110ee) (w 0x1d744e88a6f104d 0x78434286b10fee 0x14e416788090b9a 0x5c05b80c100c2)) (q (w 0x18f417682e105c6 0x196c40a89b30ffa 0x2e145cd862d0d3e 0x12403d865f0882) (w 0x13443f780fd00f2 0x19040d281171032 0x264433288170532 0x198c41185910a1e))) (q (q (w 0x2c1c00e87fb0042 0x197c08b8819170a 0x199440b801d0ff6 0x7845d340618042) (w 0x26e407b88090dbe 0xc740ed834505e2 0x1a7453e82e1081e 0x1d7439d86c10412)) (q (w 0x10f406880c11092 0x1fac3fb87f1111e 0x21c42fc873512b2 0x11b440c86ab0d36) (w 0x196c40a8061089a 0x197c2c882990c7a 0x743fd86310c5a 0x199440b86631046)))) (q (q (q (w 0x1d9a030c0210d3e 0x1ff433b84d50336 0x10841df8b730746 0x19d45b741178846) (w 0x2c9c0028007022e 0x1cec17180b70d92 0x2ae434387550fee 0x197c40a8b430abe)) (q (w 0x1a7c00e87fb0c5a 0x17e4332881700c2 0x8426e86ab0b2a 0x1e208bc6631046) (w 0x15bc0d2c0fd043e 0x1ff440787250e06 0xb4408b89b30bd6 0x205c00e87fb0c5a))) (q (q (w 0x18440f869f0cca 0x137435585950bf2 0x45e33188230042 0x45c14cc9011011) (w 0x18440f869f0c5a 0xbb63b58384822f 0x1a721dfc31d05e1 0x13544248445071e)) (q (w 0x176434283a30fd6 0x18b432f85bf0bc2 0x208c2fc8665102e 0x10fc120438f8cc6) (w 0x1cc02481ad059e 0xfc425d8b94859f 0x138a167c0dd059e 0x1d743d5833f085e)))))))) (q (q (q (q (q (q (q (w 0x25cc25287f70fea 0x49a1e0c65f0336 0x8fc11e800b01f6 0x1ff406e82cf03fe) (w 0xe3c31283cb0782 0x199440b865f05a2 0x8242ca85f909ba 0xa643318823043a)) (q (w 0x17ec4c089e30ad2 0x1aac32e85f90b2a 0x45c31f863d0c82 0x1fec316865f09ba) (w 0x205c3318823003a 0x207c010869f0cca 0xd7c1d140dd80c2 0x17a448a89f3117a))) (q (q (w 0x197c1bd804f037a 0x198c411801d0ff6 0x8434f8665102e 0x37440c8b9b00c2) (w 0x20545a18422822f 0x16042948345069a 0x165c08b423d8c5e 0x45e01086631046)) (q (w 0xc74389821905e1 0x17fc05f869d0006 0x12dc2578b4d0ffa 0xd14222841f01ca) (w 0x14a431e86410cba 0x45c4078581047a 0xb8c0fa81e5016e 0x1cec3d989d105c2)))) (q (q (q (w 0x1fdc3f888490eba 0x1aa45d886ef0fd6 0x37440c8b9b09a2 0x198c411862f0cbe) (w 0x89c34f8665102e 0x86030881f0042 0x205440785eb1031 0x84234846f08da)) (q (w 0x743fd8061103e 0xbc2010c665102e 0x3940fb80618382 0x101c5bb84451606) (w 0x197c1398ba109aa 0x1fac424851d0042 0x25c439d82e3002e 0x29f45d586cf0e1a))) (q (q (w 0x1a1c3fb875d13a2 0x1fec33288170d36 0x376352862d003a 0x17fc2a28bd31029) (w 0x1a5426a85910182 0xc745bb88070d62 0x209c0f381e10cf2 0x76c30388091052)) (q (w 0x17c208bc0170a1e 0xb0c30789570b52 0x1644407880707a2 0x3742a08a2d0ae6) (w 0x1b3c36b87cf022e 0x2eac4e88a7d05c6 0x1fcc3ae873b0ef6 0x143c34d86870fee))))) (q (q (q (q (w 0x743fd862d0cbe 0x199440b86631046 0x25c40ed86a50042 0x203c0de8814822f) (w 0x2dc358823d0182 0x274453e82e30d9e 0x1d7439d87b31756 0x79440387f70fe2)) (q (w 0x2ec43c486ef03ea 0x198c4118117103e 0x181c3528665102e 0x2c7c03c411792e2) (w 0x2ddc18f84d9101a 0x264440482f101ba 0x201c0f081c10b22 0x1f1c37086b101ee))) (q (q (w 0x1b3c35d80170182 0x2eac4e88a7d05c6 0x21243ae873b0ffa 0x20543f587f71366) (w 0x197c34d865b0d0e 0x208c00e87fb0c5a 0x8433288170cc6 0x18fc4b881db0d4a)) (q (w 0x8641df40dd822e 0x1ac438886950142 0x182436786bb0bce 0x2eac4e88a7d05c6) (w 0x1d7439d858107a2 0x1fac3fb880f1092 0x7d40f28807037a 0x2ec43c4865d0dde)))) (q (q (q (w 0x45c31e80dd103e 0x18b432f860712e2 0x199440b86631046 0x1a4a06ec6a50042) (w 0xe8a08bc67709aa 0x21140dec5dd0bae 0x1fdc39d82e103b6 0x1fec316869b0d0e)) (q (w 0x17e408b86a5003a 0x205c01086631046 0x1e8211fc65f0cca 0x21bc167c8090bc2) (w 0x16fc34287f70e76 0x208c2fc81170c5a 0x199440b80210cc6 0x1654572435f8cbe))) (q (q (w 0x20545a1855e871f 0x1a94316868710e2 0x201c1c78808877f 0x1fdc39d886510de) (w 0x8fc40f835f077e 0x84332801d0ff6 0x37441285f90d4a 0x26b21dfc6631046)) (q (w 0x137c19e83cb055e 0x1fd422d875d0f56 0x1a1c40a880f0fee 0x163434d865b13c6) (w 0xc7431f86a50c5a 0x18f434984c30d2a 0x1a1a1e0c65f0bf2 0x173c2e18a7d16fe)))))) (q (q (q (q (q (w 0xb0449387570fe2 0x2e7c15985731072 0x201c311878910ca 0x84316838f139a) (w 0xd7c33188230bf2 0x207c14c86a5103e 0x2b9c34a831d0782 0x20942fc83bf0c7a)) (q (w 0x18b432f86a501ba 0x198c411801d0ff6 0x3760108665102e 0x223c17c8095100d) (w 0x3f41bd80790552 0x19e42228441107a 0x134434986990c9e 0x37440c86a30c0e))) (q (q (w 0x208c33288170042 0x197c00e87fb0cc6 0x1ff44d98814812b 0xa661d184b114d2) (w 0x21ec27f8b7b0776 0x1a8c04a85ff0c06 0x37440c84d10c5a 0x208c33288170042)) (q (w 0x25600e87fb0cc6 0x19e4154890f0889 0x2ba434c85690c9e 0x25441285f90b1a) (w 0x743fd865f0a1e 0x134401086631046 0x199440b80dd1032 0x24141f581a4812b)))) (q (q (q (w 0x13fc11e880f1262 0xcfc171818d016e 0x1fc43ae873b0f66 0x171c37788070fee) (w 0x13445bb86a3178a 0x205c01080dd1032 0x1fec33188230cca 0x25440f865f003a)) (q (w 0x13dc14f89bc812b 0xe8c07e83e300f2 0x19e433a8445107a 0x2ba408b86990c9e) (w 0xa620d2c4d10bf2 0x1e427f8b7b07ca 0x17fc30180fd10f6 0x18f43208693088a))) (q (q (w 0x69441286a3012a 0x197c06e881909a2 0x208c00e87fb0c5a 0x8433288170cc6) (w 0x15142c88806812b 0x103c36783450f8e 0x1d7439d86c113a2 0x1fc40ed81930346)) (q (w 0x21c44b882ef0fee 0x208c318850f093e 0x11a440a844d0cc6 0x2064353846f101e) (w 0x199440b809508da 0x207a06ec01d0ff6 0x205406e81a58bd6 0x2064237880f08d2))))) (q (q (q (q (w 0x199440b809508da 0x206206ec01d0ff6 0x205c04a846d047e 0x209400e87fb0cca) (w 0x11a440a81a501ba 0x11b440c846f101e 0x1fec3328817012a 0x3dc03040dd803a)) (q (w 0x130c37186b116ee 0x29f426f86d30d9e 0xf444b88bab13a2 0x304424875d0f56) (w 0x1fdc3fa882501a2 0x21c41e089950fd6 0x208c32f86a5093e 0x205422680210cc6))) (q (q (w 0x2064237880f08d2 0x199440b809508da 0x197406e801d0ff6 0x205c04a846901ba) (w 0x7600e87fb0cca 0x1f7a010c04b0255 0x290a030c36b040a 0x135434e40958cf2)) (q (w 0x19d44da40dd8cee 0x196c1b58906834b 0x8fe09d80b4847b 0x28120b5c16b1495) (w 0x2df41704299856e 0x63c0cc86ba85df 0xefe05086da86bf 0x141c1908a3904b9)))) (q (q (q (w 0x1d2443c83010606 0xf0615b834284bb 0x1e21f2c19b1611 0x55a21fc13b1362) (w 0x273414644df834e 0x7042aa44e38bbe 0xffc05084368a0f 0x150e16086ba8a73)) (q (w 0x2d5a1b1c3630055 0x22c272455f8cb6 0x15862cc8b2489cb 0x137a177caf505dd) (w 0x9640ec44df826e 0x15961f683968ac7 0x15922b7c0df0015 0x16741ca45658b3e))) (q (q (w 0x20522f5c04f06c2 0x284c47145f1889e 0x182656d86ce8bf7 0x2b6211fc409047d) (w 0x18be17982f501e6 0x1c02272c08709c9 0x15fc40746318112 0x8fe16d823e8cbb)) (q (w 0xb8a35fc1931039 0x84c59746c5819e 0x195c4c982f48d93 0x84c4f346df8c96) (w 0xfee1fd89788ddf 0xb6c09d8b590745 0x82e10583be8e07 0x110a386c2db10a1))))))) (q (q (q (q (q (q (w 0x6040a3444381fa 0x1d861b285488e4b 0x1c9618687250625 0xc341bc82690745) (w 0x193c20184050016 0xc1e18383170cae 0x2cf2164c2c91711 0x7c436d47678402)) (q (w 0x344172477383c2 0xfee06083fa85cb 0xd4c1728881082d 0x1654411441781a2) (w 0x1b3c57b82e08f43 0x150a3e5c18f0f8f 0x1d7439d834305de 0x1fbe1098b648a87))) (q (q (w 0x1d4a400c0df1155 0x29f407a84c715ae 0x21bc2e88b50903b 0x29f43d68ac29053) (w 0x53405f81348f5b 0x21461fb8878907b 0xb1a438c5110a81 0x79c2ea48319062)) (q (w 0x2b843e9487b83da 0x2256007803c8fa7 0x18aa0f4c2b703d1 0x8c1b648bd8bbe) (w 0x24060ce86ce91c7 0x1a1a482c0ab0629 0x114421949078936 0x15fc403490f87ee)))) (q (q (q (w 0x249e25c8160922b 0xe8a497c85710f9 0x12e4381c7030cf6 0x24c609d815b0962) (w 0x28a20e3c1c70431 0x5a438049338322 0x255e5db855482d3 0x2724b8c4a7113d)) (q (w 0xad43e5403f807e 0x1cec19e833f058a 0x64448047cb8eba 0x146e2da851a9203) (w 0x114417188811171 0x22062588b6a8b6b 0x58445cc0690015 0xe8c034892692e7))) (q (q (w 0x984134800b105e 0x5745c3830d1486 0x654062810e924f 0x6660cc834292ff) (w 0x3041714981858a 0x75615181d49327 0x69222ec66708b9 0x19a408b41a58cce)) (q (w 0x37633480dc822f 0xbd24cac01d05e5 0x144c3cb49a7803a 0x26b62c68bde8f2f) (w 0x219a375c5910dd5 0x190420d48678b1a 0x227632d889c8837 0x2cba381c3170e05))))) (q (q (q (q (w 0x1342b249b18cc2 0x26d623a8a988acb 0x2a4a487c661121d 0x1a8c58149bd803a) (w 0x279e00e8b5493af 0x2ea24f5c6a71755 0x11bc2f449f98cca 0xf5633483d48bd3)) (q (w 0x1b22307c6a70c1d 0x15e437746c98cca 0x28163528a1a8ddf 0x2332498c3171261) (w 0x7445048cd803a 0x10fe18b843e9143 0x25b21f2c6a507c9 0x74114496d803a))) (q (q (w 0x261624c89848453 0x1b6240ec6651039 0xc5c49346d98cca 0x18be332862e924f) (w 0x17a23cbc65b0f2d 0x198c37745e98b2e 0x285e0688ba68ddf 0x5a23e9c2b10fa5)) (q (w 0x21e19f833d010e 0x18420b4c70512e5 0x11ac1bf49738c62 0x25fe5bc897e9453) (w 0xe8a294c5cf0a51 0x12cc3814a2f8962 0x100c5e94a378976 0x22c41774a39883e)))) (q (q (q (w 0x2194415892c9497 0x2836506882694af 0xe8a11acab10469 0x107c06f800b0f2e) (w 0x2a534c40317a6 0x37c20f40298052 0x21fc0054a6d86d6 0x2982537c65b14da)) (q (w 0x1674400c8cb1002 0x35c2b74a7586c2 0x2a4e05286d08adf 0x2a54cc5111715) (w 0x12dc44d802701b2 0x1c62553c15d004f 0x235c19f4aa9856e 0x2a9a46bc1950186))) (q (q (w 0x139444a4307860e 0x1e9c56f8113021e 0x13960d087550dce 0x58244ac5e10c55) (w 0x30c5044aa781c2 0x30c4664a09832a 0xb845598b7c9563 0x2afe42489529573)) (q (w 0x2b562d4850b0aa1 0x14fa56bc67d17a5 0x1dfc1ee4ad98bba 0x36459843dd8d9a) (w 0x12ec03583790016 0xfe44ac437982ba 0x17143be43f98936 0x24c445c46cd8ba6)))))) (q (q (q (q (w 0x1dfe0ae831702c2 0x152245cc4990d99 0x223424a49318bba 0x30c4a749598896) (w 0x65406188a095b7 0x2b964a1877e9143 0x15961f4856511a9 0x2032458c8b10781)) (q (w 0x2d3c3f248d582ba 0x2b9e23886530a22 0x109457ac5131285 0xd8432d889d1196) (w 0x250c59a800a913b 0x2c8c44e81fb15ef 0x22761b0865b0b3a 0x11ac4bf80ef102d))) (q (q (w 0x7cc5064b03889a 0x85c10a8946941b 0x24c2584c2f305ea 0x784170493186ba) (w 0x7c416f4b0d8d6a 0x1502587cb0d01a2 0xf0c4714a97952e 0x2cc403587028787)) (q (w 0x2c7e33d8b5891c7 0x2720ecc21b03b1 0x19c4483421b809a 0x2b3e2538ace920f) (w 0x227c25385cf0d15 0x1a2a592c90715fa 0x23cc40b4b278ba6 0x270a598cb9b165f)))) (q (q (q (w 0x270e40c88170cd2 0x2cd6264875f0f35 0x2c9a3a8c3270ea2 0x242c10d4b3b894e) (w 0x2d361ae83c88437 0x2b3c44f8a9b1461 0x2fd2518c9071556 0x1aa434b869509a6)) (q (w 0x193c4788b9096a3 0x214a5aac4d10c8a 0x20ba5abc82f0972 0x2d6634c84fd0bfa) (w 0x189c2f0c5e11011 0x20225b2c2af056e 0x12e45ac4b6f9742 0x2d6635484d107c6))) (q (q (w 0x2dce3fb873b1299 0x19c4f6821b08f5 0x134c4798b51105e 0x1aa434a85fd0d2e) (w 0x2c441d187fd07c6 0x125c35486950bea 0x10345b9887d0d0e 0xc7440686790206)) (w 0x437 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,222653386473476),(14,119),(16,65289410679057909309145233),(19,73752777004220180549877917),(20,108312969625746),(23,576520132911472676),(29,21762361988639290457923588),(30,21762362033678585266511876),(31,62870636594534725597626501),(32,8560118007651766509701),(34,8560248627436069265541),(48,8707894651364685750405),(56,201763470950416),(67,792320314311073782273811906584),(70,128451320029296518781566984),(73,16846110924),(74,855787295844049043),(77,9445818464107210014865),(87,14362566807),(89,132503030800428),(94,1769961385082691605),(100,105014636109986),(110,130856582308030),(124,959369535638675603),(130,576494838841794569),(131,75566055071195379098968221),(139,140753462059223),(150,1414215503333277755),(169,9113547359157465882773),(174,102815948365981),(179,8117540287062857687068),(180,544750443182392329141432295570),(181,6368978705862759486646085520424983),(191,1279075622433538068),(195,604185469892033728732838142116),(204,1441222252724199441),(207,31435650307131915578294289),(210,140753260830910),(219,123156108116120),(222,132507057823962),(227,10847144907794861588519),(229,15237451980739866558499),(233,62129320009773),(234,11476992167),(236,68310876637340193592213667),(244,10920927395333613625352),(252,59380540940329),(261,207986319528567087866688217092),(269,40878649488224742661580048936074690585),(276,238052857856041),(282,468400752277372964),(286,8449581680390569140357),(287,7932942211147155800211),(288,65288230010875998232559764),(292,534845714089895152849112998036),(302,562166743273900483512545607453928759443472),(315,940931155507589985373583269933),(316,6085460710890110692861538700902412),(330,108203214755541699262816303),(332,576485494066774036),(336,131403519107230),(339,131403183644834),(341,1153058960070533287),(348,89464347776934416151093256),(349,911162558709718157057434427433),(356,56826413392396192471875724),(359,132507057733676),(363,1126032413497762007),(370,169331569369093),(371,4722803378767308029972),(374,125732122559049518329413700),(375,218273727979549),(386,584365431650461100515561529484),(387,604182749218571708071161471133),(389,855787295844155546),(392,7010609527555657932954),(416,42540367076656655988005358845437542432),(420,32040260867454665727688722),(423,7261382443689337159571317329534994),(431,217706389577757),(433,64382716224268346938425477),(440,1067478470241067140),(444,7969952819275648835741),(453,8560320691627646886052),(454,73752592523266994701131924),(455,77380144857966264374894761),(461,222658218901580),(479,25388696716618210167922692),(480,1441222252522971168),(481,116561655931021),(483,8154384221869138354346),(487,396363501955948564),(490,8892371098751414378662),(491,13577312604388730871825),(492,402911604345648235855822955621033229688860),(493,9445818463007362646217),(494,33853465088905123471802384),(498,549492487162101789),(508,4722915972057869754388),(509,50583441154067),(517,9224371956933029175443),(521,973123633484091255527666499604),(522,11400664348888046010388),(523,454914145805574149),(525,8707894648615906992292),(527,990910679573102740),(531,9002984002600916377748),(534,9445773420962701189272),(535,1126035162745528383),(536,117108257234972),(537,846786653983331405525146026057),(543,463042169349179571497212215443),(545,8191327264457341788313),(548,111229993524735998929010736),(558,129208120033446),(574,604182447134690762501706154132),(592,53332153114653),(608,995415378645057565),(623,56826413320329801267052684),(625,72846230087339015459291276),(626,566251128172000652737644060150022323511318),(643,886400735277397600362400358435),(644,3726688208735562776580),(653,1067479570826682530),(660,13134550210374361784388),(661,77379554490086765215948960),(662,13134550210374361751557),(668,103367511405016790553763859),(673,130870942546954602802298909),(676,1062977070777794724),(681,1013428677844287686),(687,8449581680390569533588),(688,72846488526425624830746772),(689,8338730053320861573163),(690,42540184482971304553892697756367290520),(693,1071984270166769830),(695,117108861247637),(726,13134581738870691110980),(727,33549388792942766262992900),(730,454911396825079828),(740,1396180758221234195),(746,33853944816854227697106988),(752,132507057627180),(756,8523364146487770816665),(757,69218973125754597615673497),(760,116554742833239),(765,792320312945771512694457909264),(772,3911146643920657825808),(775,13577312605487772540969),(791,93694961032848305400446980),(792,29017208250474767954706456),(795,31435871735624143372337174),(796,302093036513269621684580171798),(808,9445818460808339308734),(814,109958210052137),(844,140753462083774),(845,1031442522436280413),(854,30224768984008544149979140),(855,3383639),(856,216056316706820),(857,27202085455049552476389380),(858,218255339962372),(859,220454363217924),(860,220459195646028),(861,217706389553168),(862,224852409729028),(863,224856637816865),(864,3449173),(865,3481897),(866,20670226461),(867,3547417),(868,13208332683068834390057),(869,89464348038147043567673352),(870,224307687669805),(871,215507366297616),(872,1878068122742440018),(873,220455168622608),(874,1896082521251922002),(875,224853215133712),(876,4501446954582872145945),(877,25388696716618210033680388),(878,3252501),(879,93699942347398217106112574),(880,3252503),(884,3449113),(885,9003051565391419908265),(886,3514649),(887,1612349146651205673),(888,3219739),(891,3350811),(892,3416349),(894,3514653),(895,3547421),(896,29015916919841163728584720),(897,8043699253277296402579),(898,89070979195029),(899,75566940623001156505100451),(900,2892105),(901,2211045117288815011800500217724932),(902,75566940623001157109244051),(903,3252517),(904,3252519),(906,2941225),(908,38689463366630789695668232),(909,2531625),(911,3547433),(912,3219755),(914,619035913036677177452637946002),(915,3350827),(916,3416365),(917,3481901),(918,14019962379821019103248),(919,167677805084676),(921,11400484171913575448596),(922,132506655170758),(925,3547445),(926,2547993),(928,3449143),(929,2941239),(931,3547447),(932,3383611),(933,3416379),(935,3547451),(936,6936846556754740262152508392595481),(942,3547457),(943,216061149134924),(944,8707908163812029923461),(945,3252549),(946,3252551),(947,9113754549483296104617),(950,3449161),(951,4058752127206894845993),(952,3514697),(953,25389102585522427514757138),(954,3252585),(955,217710416576588),(956,32040076413534074370097180),(957,3481969),(958,224307486343244),(959,68010194762983572092723348),(960,8707894651364685938725),(962,3247009808023130677270),(963,9445818460806795616425),(964,15301156901),(966,125905424130092),(968,3514711),(971,1031441426414936227),(976,132506788896870),(980,272378244514564324466885206041),(981,3514721),(982,96718788413088096477347885),(983,194072392630304),(984,3416421),(985,3449189),(986,3481957),(987,9445746392767196111008),(988,3383655),(990,3449191),(991,12550824068),(994,990909029164671124),(995,11363649238258229157904),(997,15975456890713960595485),(1001,114852675635238392436203550),(1002,1783634368238813213),(1003,4169450606599229538352),(1004,4722915986901947875410),(1005,1396180758221201427),(1006,7859155233203050152083),(1007,8707894651364685938852),(1008,1112493574183149722),(1009,9003078578194030895252),(1010,8449599696438547857609),(1011,75566940623006105582846130),(1012,75566940582470409327886514),(1014,194072393121884),(1015,1333127619021185060),(1020,8191345281055680061594),(1023,10920940921525390065672),(1024,574473397201542202150675054745),(1025,9445746394417134616728),(1026,9076798001594171441305),(1033,126458065248340),(1037,71333560125763489614766213),(1038,4722803380417850818591),(1040,1441205210092740633),(1043,1441222257086545965),(1044,70375522926637),(1045,2548021),(1046,13208377720715449483311),(1047,123706736386205),(1048,33851730937318615227285520),(1049,3416373),(1050,77380144857964064948953233),(1051,208915800096827),(1052,3449141),(1053,3911115109376611991556),(1054,47193313717680913458562447735689224204),(1055,3416405),(1056,2924853),(1057,13903901439286981884510212),(1058,9003096605238333579428),(1059,633898146602641110428116353169),(1060,3383607),(1061,2629943),(1062,176479535611942),(1063,463904849499856928),(1064,15237560108916392255573),(1065,77380144799411771899379857),(1066,3416445),(1067,3121473),(1068,549492486557909017),(1069,209465555533856),(1070,3514709),(1071,3121461),(1072,3121172),(1073,67077457805332),(1074,20670357545),(1075,9003096602489419833513),(1076,9445818463007429754929),(1077,208923115077724),(1078,15436439719),(1079,20670357549),(1080,9003074086690508021924),(1081,20669898793),(1082,106390194929471083826642973),(1083,71333523232275341860118673),(1084,1860053724232958034),(1085,33853944816848729199157285),(1086,1711438235332943901),(1087,9003002018649833939091),(1088,8302034752697192112285),(1089,38689500498837758402011218),(1090,3121467),(1091,279801047939936766108719325204),(1092,9076798002144061595846),(1093,73753035317191151713132653),(1094,10403119255),(1095,9076870067985375895718),(1096,75566940623001156706517139),(1097,201762665545732),(1098,77380144830929271703077037),(1099,106390194929471084095471645),(1100,576520132105732128),(1101,73752777004220180549836948),(1102,69219120717728183072661661),(1103,3911115109377417396240),(1104,396350854015426582),(1105,10201243669),(1106,463903200232415264),(1107,119310501748822),(1108,7859114700806403817619),(1109,69219378967641615043338372),(1110,77380144799410671918325920),(1111,119310501748820),(1112,1391682656621895712),(1113,69218419556783805007446152),(1114,999917878962176150),(1115,1013428677844287638),(1116,1837528577861197869),(1117,10478187500625012621324),(1118,77380144830940816776495277),(1119,9003002020299303198868),(1120,13134568225872584286281),(1121,12819243169),(1122,11400556267445663858724),(1123,70124191579785292424700040),(1124,8560077475255120322696),(1125,8560320698775009566884),(1126,4160929812),(1127,1878054376631902228),(1128,208915799965755),(1129,175925820260384),(1130,95118695833658),(1131,576494839580041241),(1132,576487142998671380),(1133,9003074085041173471428),(1134,169883136819232),(1135,75564800543957035869487248),(1136,8892362069009352695944),(1137,66498963701488990584733843),(1138,106390194929469434022330395),(1139,77379554481080115515695264),(1140,1022438076189417620),(1141,797232253143072912),(1142,9224218816401005355167),(1143,169327810912276),(1144,9445746393866439213206),(1145,1153058958661574846),(1146,12819325072),(1147,172631513325594),(1148,8707908163813708046537),(1149,9261373532570748764310),(1150,468429893160960036),(1151,553999935549767716),(1152,215507366322201),(1153,93695551441260199662452740),(1154,75564874330933331311632531),(1155,208915799957589),(1156,9003096604688644874436),(1157,132503030800542),(1158,3121463),(1159,12618036868861838139465),(1160,2523301),(1161,1085497818029531354),(1162,92366024007753),(1163,9076883580983483097286),(1164,8560320698775009304709),(1165,1040457422299799716),(1166,73752924596188818204934349),(1167,97318457319579),(1168,905319193217540233),(1169,10920936417926232481828),(1170,208915800096867),(1171,619038028730648479348733223060),(1172,70375992418352),(1173,7583785005),(1174,170431215026217),(1175,1445725857318084637),(1176,8892375604549394178212),(1177,217706389577753),(1178,62129319518244),(1179,2629913),(1180,73753035317191153861034117),(1181,72845344643623477736407197),(1182,140750239948895),(1183,73753182900152593737392292),(1184,10330613570576129957913),(1185,117108861280405),(1186,1441222257086406688),(1187,1697253590914048327684),(1188,619044377030187124733630783666),(1189,106389641527147773028802592),(1190,20670226457),(1191,3246789104153330352136),(1192,886400735277397600363541504038),(1193,170430141284377),(1194,38689795678274732484591664),(1195,886458764233252442975060344870),(1196,5071211534515746555492944578134168),(1197,12544339963460102823956),(1198,84628386433205103327625224),(1199,3800475185030400983044),(1200,1966209),(1201,9113790571682373214404),(1202,396334361072549908),(1203,396334361072533512),(1204,154489974030368),(1205,38688873070815482449412104),(1206,70372905238560),(1207,144128933447761928),(1208,32039965719556081901092880),(1209,4103511359879034376755540657262827694165557272),(1210,1711438233655009309),(1211,576511335744577561),(1212,414379549934632980),(1213,92369782481033),(1214,144131132672360456),(1215,35666558688428588668231702),(1216,1441222257086275601),(1217,1022571721747150195846537592854),(1218,38689980096168726585073734),(1219,1103514415360712870),(1220,8892235968219517862033),(1221,66497856896837421186056339),(1222,1040434329870999715),(1223,3911115109377081909266),(1224,1044962122311000233),(1225,20670226451),(1226,20804255782),(1227,9003096601389707141321),(1228,129758144553130),(1229,911162558709718157058575507504),(1230,103367511405016791560798230),(1231,15385161068809510625348),(1232,8634107672321068671133),(1233,9076793500193768792262),(1234,77380144830936419401334960),(1235,20804255766),(1236,9076798002144061104275),(1237,9445818462456063066285),(1238,8892371100950303678637),(1239,9445818460257040015536),(1240,13208332683068834390054),(1241,70376932155421),(1242,9002970490153102155909),(1243,8892375604548789969065),(1244,8892375604548789969060),(1245,1080989266169692197),(1246,46733405134870),(1247,1153056760712224958),(1248,8670825501388973645981),(1249,1126030761477800022),(1250,576527828687028244),(1251,71032730632416633300484259),(1252,767588112586946646435689562230),(1253,8117540287063193264261),(1254,132503030833310),(1255,97318390276254),(1256,175930451304495),(1257,77380144799411771899830473),(1258,9445818456959310553289),(1259,175929444253737),(1260,8449410519962276364451),(1261,1523775),(1262,8671001142324062691491),(1263,6789181034780523896965),(1264,8892393620598513074321),(1265,8781695141208057897161),(1266,11400664348888247476244),(1267,3959603220),(1268,77379554481080115247038621),(1269,175929444540433),(1271,1130524467246309524),(1272,1711438234393354269),(1273,129208187412678),(1274,74659729681894429093560452),(1275,10920981438528873594905),(1276,47834460569625),(1277,1612345298226036777),(1278,2393557092557860895820887300947988),(1279,1080995318115123374),(1280,2109620692289638907222691686940680),(1281,1711438234728898589),(1282,175928370511901),(1283,2941237),(1284,70372905164825),(1285,70371965665300),(1286,576522881488896045),(1287,109953914445833),(1288,9003074084491283243209),(1289,1441222253462544425),(1290,1441222253462413337),(1291,216059739389973),(1292,1837529677976879150),(1293,1441222256012804125),(1294,10330573020586223763473),(1295,13134568226422339739683),(1296,1153058960071049279),(1297,77380144799411771899748512),(1298,10920940892388331905032),(1299,9003074083389556687011),(1300,1035951623917723847),(1301,1099002568590942386),(1302,9003074084491283210404),(1303,1053966022695551133),(1304,940931148645333615617180418073),(1305,1441222252254404625),(1306,423386199433396249),(1307,8154420250116200046739),(1308,70730610047152245268177044),(1309,1153056760712224990),(1310,11807330407834039312415),(1311,1878071419062411293),(1312,14056833363716612964420),(1313,9224227824150619857043),(1314,576510785988763716),(1315,10330559527380601511961),(1316,155588009607244),(1317,218274600394781),(1318,943342954769967045938242035780),(1319,131402915176610),(1320,169883137179707),(1321,3121188),(1322,70376932343844),(1323,56631627333673),(1324,59488145727277893074570365975808172102),(1325,10920940922625371480072),(1326,1022435876964696212),(1327,9076811512942943707334),(1328,70126147119328882098208916),(1329,26295833830209098598187012),(1330,1058448727910678691),(1331,3911101602428839280644),(1332,4746650890291373614996738452693138),(1333,117659757953175),(1334,8449599696438547390597),(1335,8449599696438547464345),(1336,9445746397716005191713),(1337,72846488485888830138253452),(1338,69218973125754595669475481),(1339,3023169),(1340,767558490841625538155302240260),(1341,1441222256012804127),(1342,175930451173407),(1343,1715938536157102162),(1344,73752334255334215747051668),(1345,9003002018649834152084),(1346,9076838541686392299686),(1347,125905692565650),(1348,8707908163813372436644),(1349,10330613578271906013204),(1350,84931392655893696445202454),(1351,8707908163812835106949),(1352,1391679362986426450),(1353,15385134061506068127763),(1354,2629652),(1355,604186074354943536047022768328),(1356,9003096604688644874404),(1357,14020034452260276019230),(1358,9003002018649968648388),(1359,103367511432038939215175750),(1360,9445859000902036988123),(1361,812122821726039217393512292360),(1362,3416100),(1363,66498779238544706290942085),(1364,38689463353119990813556744),(1365,208915800137835),(1366,486442091976196125),(1367,9003002017000365129797),(1368,34086806822934),(1369,20669734931),(1370,93088985363920109413990404),(1371,77379554490087315306971293),(1372,218273727979545),(1373,396336560364265480),(1374,32040113316027771239383056),(1375,227054990114841),(1376,1441222256012632081),(1377,96718788413088096477347888),(1378,32040113307014521851887620),(1379,14611532744613297995873),(1380,208915799957533),(1381,208915800006747),(1382,9113790569483148492948),(1383,1711438234728964173),(1384,3837386685926860963865),(1385,348489191507637147036457735358352259940496),(1386,108203214778061896826019910),(1387,9261319493223376789691),(1388,73753367372096930460573892),(1389,3246789104153598828552),(1390,508966687316779038),(1391,175928370397209),(1392,208915800088621),(1393,11474311689951915540496),(1394,557139516457655171958430761117),(1395,1031449124338835657),(1396,1126032413967524055),(1397,11953940565911115702281),(1398,8523427204579470934178),(1399,9076883580983483097254),(1400,1085496718316462281),(1401,1787984579886465028),(1402,1031449123533070485),(1403,73752592523259295502147716),(1404,8032705751522923705994622194294816),(1405,7969822189595405746312),(1406,208915800088677),(1407,1711438234729062477),(1408,84628386370159656816549908),(1409,557138609320257806458008346649),(1410,1031417234474549380),(1411,125905424130194),(1412,93696104915640004651384836),(1413,8560118005452542083217),(1414,1788098379876810756),(1415,1788098382561386514),(1416,1153056759638352062),(1417,8117526769666905841817),(1418,70125113957525223174865049),(1419,1062191243502485005502205468704),(1420,1603343596663906340),(1421,9445859000902238060719),(1422,4021845121112157175824),(1423,8670816494189718904986),(1424,812120101642945084477869203524),(1425,8560320691625230835845),(1426,114852675684782935938154512),(1427,1711438233319612461),(1428,128657693253789),(1429,75566165760667020611002522),(1430,14611532744613297954913),(1431,1153058958661369942),(1432,9224385451232055787606),(1433,106390194929469984315351057),(1434,3911142141423495249950),(1435,9076870068535265927331),(1436,574464631308560197744541761668),(1437,1711438232849850413),(1438,1112518865903722660),(1439,111225898279995991998603281),(1440,13134568225872584187940),(1441,14160674900),(1442,6510256153),(1443,3416084),(1444,3210062249192123973652),(1445,463918595274252313),(1446,71335072956955161272066188),(1447,128657961754837),(1448,9224480054869361148048),(1449,1711429988056309852),(1450,77380513756812893159407766),(1451,633898146196781227154322202769),(1452,8892344071655421100189),(1453,3547172),(1454,56631627382825),(1455,900812295256481924),(1456,534854781291724614308432330888),(1457,12138353934861957513224),(1458,77380144857950869466259497),(1459,119695462634569544986132510),(1460,71335183677956398759051412),(1461,8191345281055680061597),(1462,8744815141316914987162),(1463,130307497607212),(1464,66499000599488434212601996),(1465,25569173529),(1466,2056250),(1467,140753998954559),(1470,218255809880082),(1472,1711438234393518157),(1473,1711438233923756109),(1478,4169455106350297522206),(1479,1058449279075770522),(1481,9445818464106941358256),(1484,18857885716),(1485,17247895648),(1486,208915800186988),(1488,130307497607341),(1489,4169455104148321320987),(1490,63144820948321707296427499924536909854),(1494,227056063856681),(1495,762601591274006623186365579268),(1496,16107995245),(1497,71334482607099957166186636),(1498,9076883579334148505766),(1499,170430946590758),(1500,15975348768584749072392),(1503,106390194929471083827011616),(1504,8449599696438547783828),(1505,747653619948109896),(1507,70371965698080),(1512,8302034752697527656605),(1513,1053968221517553861),(1515,1085496718316232877),(1523,102816351010948),(1525,1441214009675481113),(1528,175928370511904),(1529,95668787273893)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2484971,get4 s2484971 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2484971 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1abc43c850b0ea1 0xfe417184a70e62 0x208c065897707ee 0xc7432f86671662) (w 0x2d3440743f989ba 0x2c945a58067103e 0x2cc441188070ffa 0xfbc1d1807b09ba)) (q (w 0x17e42fa8b1116a2 0x125c2df86a90d2a 0x2dcc43e86870d0a 0xfe4412831d0436) (w 0x19e193880d0cf2 0xc7403384531661 0xc9426e880d0cf2 0x114c077873280cf))) (q (q (w 0x137459880cb129a 0xc7403383370437 0x25da033c80d0cf2 0x114c0ce833712e2) (w 0x2cc410d8325064e 0x19bc33884dd063a 0x19e406867900ce 0x2b744a6819d11b9)) (q (w 0x241c34286a3113e 0x1a8c5b98aab159e 0x1d5c3f88a308437 0xc9c10d43f99072) (w 0xb14505421b864a 0x11ee35180cb033a 0x227a10dc21b00cd 0x2b3c338866f08f6)))) (q (q (q (w 0xc9c4a688390fe2 0x19c10d86a3064a 0x86e5a2881880cf 0xe8a033c31f00ce) (w 0x209440b87fd16b2 0x225223dc6750cee 0xf21f3c3e705a6 0x3140a5465f80b6)) (q (w 0x233c40c4733832a 0x23cc35288188ea3 0xafc5cd487d902e 0x17d41d148959012) (w 0x237625c8a22919f 0x2caa4b8c3c509f9 0x60446e83a3080e 0x17d41568331105e))) (q (q (w 0x2f4209418195d2 0x16c40e484c90f36 0x2cba05ec48702de 0x216440c8b9b08f6) (w 0x6020b7c0670ce6 0x216c342418189a2 0x17742cc86208393 0xbfc05e83008827)) (q (w 0x1b6439f874b107e 0xfdc07782f5146a 0xe1a05ec67308a6 0x1d0c4fd447b96c6) (w 0x199405e45b1925a 0x1b660b984c8817b 0x1e6e01a80311611 0x253439889671092))))) (q (q (q (q (w 0x203c411801d0196 0x200c226806710b3 0x216e1bf86a90206 0x19e45e888cf15d1) (w 0x23ec0c048cf89a2 0x20344de816f01ca 0x216c0c688dd119e 0x19c214866909a2)) (q (w 0x5be1bf86a90c0e 0x216e03389f9102d 0x16544c8882f11b9 0x193433a88070746) (w 0x5bc2fc82d7022e 0x216c35487fd09a2 0x19c22f885891f7 0x27441fc4859901e))) (q (q (w 0x25321fcc825129a 0x25de1fc87551066 0x5be3fe816f10b5 0x20640b7896112ed) (w 0x5be42c81910342 0x193c25c88cf0301 0x11ac478844513a6 0x205c072866909a2)) (q (w 0x19c35489f9137a 0x1d5c1fc41818ffa 0x25344de883901d6 0x24a1fcc96100ce) (w 0xb5c08b818d11ba 0x32c40b896709a2 0xe42fc86a913f2 0x203c0b788fb08be)))) (q (q (q (w 0x1ff410d83f90302 0x1a4441a40cb80ce 0xfa4268852a82df 0x1aa44ea41818d52) (w 0x8ce38d823288d7 0x2562295c17b0661 0xcfa42cc40709aa 0xcfa467c1a10d4e)) (q (w 0x3944bf48dd925e 0x23c603383f50896 0xdfc0728b031169 0x19c1fa88f112fe) (w 0x208c33184d10cd2 0x53c0068b0887eb 0x212436386ff022a 0xfd420887830f16))) (q (q (w 0x23d4411807b0cc6 0x65403388f305ae 0x19e42548825018a 0x23c60778784801b) (w 0x36006881707ee 0x14d41b880070a35 0x3fc0588a2a86e3 0xe6424688b506e2)) (q (w 0x230c04889a50c56 0x167c268832f11ea 0xfa40c0842d08d6 0x114c40788171662) (w 0x19e4006844d08be 0x1374065840d0206 0x1e6c08a400d904a 0x60442486c7101e)))))) (q (q (q (q (q (w 0x10440bd87830f16 0x208c1fa83310cc6 0x2cc457482d70bfa 0x1374062819500ce) (w 0xdc640b84a9104a 0x1a6431088c312e1 0xf8c2fc85951726 0x22d4581837e8a37)) (q (w 0x198c3c280e50896 0xe8c28d882307ea 0x19c1b8864f0cee 0x19a441284d11476) (w 0x5e41504535902e 0x2c445aa8699134a 0x167c3c3852b10fa 0xdec1f4818108d6))) (q (q (w 0x113422f8803101e 0x205c33484d10a6a 0x203433980bd11ba 0x6540338103001a) (w 0x3641284dd0196 0xfd42088bad0f05 0x2f641180c500ce 0x15cc40f85df13c1)) (q (w 0x213c404876f0b62 0x200c27f83731186 0x208c1f780bd089a 0x2ba416b88f50bce) (w 0x65403386791662 0x201c06584a909ba 0x13442148103001a 0x24dc5234179904a)))) (q (q (q (w 0x10b45b2880f0676 0xe8c1f180bd0bf2 0x19c08183710cee 0x28ec21484a9032a) (w 0x2f6334882509a2 0x177c2cc88690675 0x2024424881f0ea6 0x208c452892d0b62)) (q (w 0x203c1b9837b07d2 0x2f4226845f1006 0x19c0818179101a 0x201c41280cb032a) (w 0x114c478400d801a 0x32c006881707ee 0x2f65148444801b 0x3ac0738a490269))) (q (q (w 0x215417a8733159e 0x19c433988490df2 0x1d4c3aa862d0cde 0x12a4351833f11ba) (w 0x340bcc19500ce 0x2f4225400d8196 0x1d443aa8a04817b 0x60640c80c500ce)) (q (w 0x602150c8c1101d 0x1d42006c0cb001a 0x5e441241818d52 0x19c19f87550302) (w 0x32c34f80c5032a 0x212417a400d801a 0x28bc42940c58ea6 0x2f2065c82f16ae))))) (q (q (q (q (w 0x26f205ec6410c76 0xb5c05e80e500ce 0x86c006863d09a2 0x23d458d400d87f2) (w 0x32c47a406780f2 0x28ec34986970bfa 0x84453140bd8d52 0x216a065ca250472)) (q (w 0x1354222400d801a 0x23c0ad4179880e 0x133c440408f82be 0x41e26b81068303) (w 0x2cc210dc1f515e5 0x43c19f80ef063a 0x1ce441c86ed0eae 0x8e640c867905c6))) (q (q (w 0x205c5a18465116d 0xb5e40a80e501de 0x8e408782bf12d1 0x3440c82d71012) (w 0xb43d082548473 0xbdc0898209042a 0x1cc439c88490dda 0xdc600e8b0d0d6a)) (q (w 0xcfc1fac84b134d 0xaf41b886ba87f3 0x166c1294371855e 0x21bc10481db103e) (w 0x212441982f705c2 0x25ac3a98755005a 0xc9419383710686 0x7405d80c707f2)))) (q (q (q (w 0x2024081882505f6 0x8e4006881905ae 0x97c03e827c86e3 0xc9c0f087230d76) (w 0xb845868aab064a 0x20cc42a80bb07f2 0x25ac3aa800f0e52 0xdc415f85cd0686)) (q (w 0xb5c40482fd0472 0x27a203ec00d1032 0xfa42cf82398f0e 0xc745988459101e) (w 0x19e44128b9b07f2 0x206416b8815096e 0x2321b8c44d001a 0x2ad441d83a900ba))) (q (q (w 0x7c4338810b0176 0x2aac192832703c2 0xfe4170868505c6 0x1d6441988550d16) (w 0xafc2e683430eaa 0x206416b807d06e2 0x17600688071012 0x1f626185e70f51)) (q (w 0x206418f82d707f1 0x17602e880d001a 0x7cc43788411681 0x208c40f808d8ba2) (w 0x167c2ca859b101e 0xb5448989e08217 0x1a545888b510bea 0x54c1368bd285ab))))))) (q (q (q (q (q (q (w 0x12dc44d841d004e 0x13b431040278c92 0x2f4c2fa85d70d32 0x203c5a480b7084a) (w 0x19240c0802708e2 0xdc633c84b705aa 0x26244118b41101d 0xea634a8b510bf2)) (q (w 0x109428283450a5d 0x192433381531046 0x9ec10482590752 0x212439587b505ee) (w 0x7cc43787310e6e 0x2cc41b8881f0ba2 0x1a8c34f831d066a 0x205440c84b705ae))) (q (q (w 0x42c00e8679001a 0x28e444d415392c2 0x95c0168113089a 0x76c40f82af1532) (w 0x1d4c170886f0676 0x1d1442488330dda 0x23344d380b70e7e 0x206425b82d702a6)) (q (w 0x2584085800d102a 0xcd610483a882a7 0x21243da869105ee 0x19c3988737106a) (w 0x134c2e881f310de 0x18ec32d80bd103e 0xbec00e810b02a6 0x205434f81030cf2)))) (q (q (q (w 0x206416b89611012 0x9d419d4153801a 0x1d2c3a982e105fe 0x269c39f88491066) (w 0x54c406831f0ce6 0x201c404881905ae 0x23d202ec05d001a 0x19e405e82d502de)) (q (w 0x56402c8278817b 0x2c39b813b0e56 0x76c0fd82e11286 0xbf410482151672) (w 0x121426440599646 0x1d143c884370872 0x1c843d1805905ee 0xc9419989010dae))) (q (q (w 0x740ce81910206 0x3440a8819096e 0x203c1ba8459031a 0xcf4158893280b3) (w 0x31c3988753161a 0x1644668abf0176 0x19a433388171046 0x22b408582d7017a)) (q (w 0x3440a84b7031a 0xc7419a41539032 0x208c17a82f70cce 0x1cdc2bb88490f6a) (w 0x7cc437802f0e62 0x207a0acc01d0ba2 0x22b4407815902a6 0x206425b867905ae))))) (q (q (q (q (w 0x54e0c6800d102a 0x2ad20acc3f5104d 0x13220b7c2e103e2 0x1fc421c868b0902) (w 0x5bc39888390d5e 0x11645688375042a 0x16742c8880f1046 0x1b5c3d1801d0ae6)) (q (w 0x23e430085e484eb 0x22744f488e715ce 0x87457b4279896e 0x208c2ff8a8517a6) (w 0x2c4413c837d00b2 0x12dc16b88090d2a 0xc744798817031a 0x205459186791032))) (q (q (w 0x11c402c4279801a 0x604411802705fb 0x9d413c86490cce 0xc942e6819d0322) (w 0x56418e88f3102e 0xb5c40a8153104a 0x19e440c8809001a 0xe8c3db880e84f3)) (q (w 0x199c0d285811622 0x74c0f98823005e 0x196c13c43358b9a 0x56418e8335103e) (w 0xb5c4048153104a 0x63400688151032 0x9e62328a5e82a7 0x9d419ac37f102e)))) (q (q (q (w 0xcd21b8c8190b3a 0x205440c82d700b2 0x250a02cc54b001a 0xd84465841f03f6) (w 0xdc402c889d15ce 0xb5c0ce81910a96 0x3440a8819096e 0x1efc4484059864a)) (q (w 0x232c59c43358016 0x2c8c19a81fb043a 0x16441185910a1e 0x205432d86790206) (w 0x9d417e4059801a 0x60440b8823004e 0x16432486690cce 0xb5c0ce81910cb6))) (q (q (w 0xc7400688151032 0x71c13d4027864a 0x1cdc424872b05ee 0x74c0f9886f0e62) (w 0x24cc3888027103e 0x22542e68159064a 0xbec00e81531736 0x2024403805d0206)) (q (w 0x9e006881905ae 0x1d2c42a875304ed 0x166339873f1092 0x205c10483d51045) (w 0xbd44a982f10cc6 0xb5c495882500b2 0x9c406831f001a 0x9e40c8809100e)))))) (q (q (q (q (q (w 0x192459e81811225 0x207c32d80bd1532 0x20cc170886f03b6 0xb5c4d3810b0e7e) (w 0x4b202cc00d102a 0x2dc39f815b0e96 0x19cc18c89e7134e 0xcdc4b08059101a)) (q (w 0x12dc16b80270d3e 0x201c40a88091032 0x9e02e818d001a 0x16617081e102dd) (w 0x1762e881f31681 0xaf4396885f00b1 0x226205ec327064a 0x19c4366883b0946))) (q (q (w 0x2ec35a86bd158e 0xb8c57081e103e2 0x1d54419885505c2 0x4b635281a115be) (w 0x3ac3aa883300b1 0x2b8c05e82f5067e 0x7409682bd0562 0x9c0d088090d4a)) (q (w 0x2b7c4f5872c804f 0x54e0e086ac81d7 0xb8c17080c7175d 0x27ac07587f70e76) (w 0x2b1a0acc327064a 0xbd20b7c7770ce2 0x1d544248855173a 0x2a0c0c33f0ea6)))) (q (q (q (w 0x242c10181fb0282 0xb5412a82530fc2 0x203418e82090cf2 0x279c17a82f7005a) (w 0x20645cd82d712fa 0x212400e8195001a 0x166c06182e30e62 0x2f45024141904a)) (q (w 0xb8c41c8757025a 0x1a8c4a240bd8186 0x20e43ab80bd0282 0xc6c17d80c305c6) (w 0x9c3fe81950206 0x19c4264412d9012 0x2e41ff863913fa 0x1b4c35d879f0d6a))) (q (q (w 0x260c49e84388283 0xd408986e50d5e 0xdd456882150282 0xc941938b3108b2) (w 0xb5c5cd8195063a 0x506331800d1032 0x205c5a184650aa5 0x1f434b41c7902a)) (q (w 0x28ec5a7407d8d2a 0x74e33484d108d6 0x45c51d851b0745 0x45e2fc866709a2) (w 0x9fc13e81e304bd 0xc9419386d700b6 0xb5c3be80c50e4e 0x215440c8afd173a))))) (q (q (q (q (w 0x1294255849d0e52 0x24ac1a188990eaa 0x65400686a3057e 0x17c32f405b8ba2) (w 0xabc598827f08b2 0x203410482550cf2 0xc741928327005a 0x4344f3810f05ee)) (q (w 0x1bb439582d7134e 0x1ce439b88191092 0x7cc05e810b0e62 0xbec00e80c310de) (w 0x207c2e8805b104a 0x20243fe8195025a 0x9e013800d0206 0x179202dc7f101d5))) (q (q (w 0x2d24407405f878a 0x11241a040bd8b3a 0x3ae35383d108c2 0xdfa013c027100d) (w 0x20540e381d3022e 0x2184468410b8852 0x4b65e98ad8822f 0x1d7414a8a7d1061)) (q (w 0xf4c3f587f70f72 0x1a94556868b1132 0x28120e9c663094a 0x1a9418f897510ae) (w 0x167457388ca83c7 0x143c445818084a7 0x2ddc129837f0b22 0x205416b81c709a2)))) (q (q (q (w 0x71e3348429001a 0x211c1c58ad31371 0xb4408585df0b36 0x71a129c201102a) (w 0x12dc23284d114e2 0x97e00688150cb6 0x19642998b2908f9 0x151a13ac65b0fd2)) (q (w 0x19dc33a8ba117a6 0x216213bc65b0c9a 0x9d41c583a30966 0x144c287894306fe) (w 0x100433487e90cb2 0x1fd213ac2770cb6 0x2ddc39684c3162e 0x9ee41282c512c2))) (q (q (w 0x1e6c58480c712cd 0x741628ae304f6 0x9f623081a1104a 0x9f456f8a7701d5) (w 0x20942b985911046 0x2054403820104ee 0x3ae0d08027001a 0x135415583310d2d)) (q (w 0x1efc59c84b3020e 0x3ac2a08b231742 0x40c40782750caa 0x9dc32d84010cd2) (w 0x258412f8819102a 0x8040068253104a 0x2982075c807004e 0x119c2ce88cb15ea)))))))) (q (q (q (q (q (q (q (w 0x804006881501d6 0x16a075c807004e 0xb8c40c88390eae 0x6540618a09038e) (w 0x20944b080eb0ffa 0x9c32d820104a6 0x16e0068815100e 0x28240c68ab70ff9)) (q (w 0x42c5bb896107f2 0x205416b846509a2 0x19a075c669001a 0x203426c861310ee) (w 0xc7418f8b770d2a 0x2efc562410b8cd2 0x130c0638afd09c2 0x112c4b388550f56))) (q (q (w 0x41410a87550eb6 0x25b419f80e501ce 0x39e35281a107f2 0x39c18f8b750215) (w 0x19a42ca882306fe 0x10400540e785a2 0xc5c04a815d00ce 0x2ddc40684d90cf2)) (q (w 0x8244b6831d063e 0x100433480e7049e 0x1a940d0800d102a 0x2064407846105a2) (w 0x19e4033409581d6 0x2ddc073c80d09b2 0x824026896d063e 0x167c334824f04ae)))) (q (q (q (w 0x2ddc03d80e6809b 0x2b7c19f872d063e 0x68433487570fe2 0x201c07588190d4a) (w 0x1ff4026809481cf 0xb8c17080c303b6 0x9c16880e71072 0x3ac40c86a50342)) (q (w 0x251c1fc404d900e 0x79415a82c504f6 0xf4401787d703ea 0x1a940d084610b02) (w 0xf5c55a4095904a 0x1d543ac88330ef6 0x7d4192832702b2 0x39e352802f03ca))) (q (q (w 0x1d644a3877b07ad 0xfe44b688cf042e 0x208c0fa81e501ce 0x201c2b98597005e) (w 0xe8a082c6a50342 0x15d41bc8823034a 0x2ddc073880d09aa 0x2054013831d063e)) (q (w 0x3ac40c8669001a 0x23ac12740e7900e 0x20cc26c89111616 0x3941048755088a) (w 0x19a41fc896d119e 0x30c171410b8342 0x1d543fe81c79066 0x414085815901ce))))) (q (q (q (q (w 0x2ec404a880f08ce 0x2064352804d104a 0xbec02d881f01d6 0x9c08186690802) (w 0x1360068815100e 0x19e4282857700f9 0xc7c328880d1046 0xc423d405b863a)) (q (w 0x1cbc163403186a2 0x44c19d80b9006a 0x2afc3728753021e 0xd622c819501de) (w 0x26140cf8b1d03a5 0xd419381410d4a 0x2b4410b82150062 0x9cc22c83750aee))) (q (q (w 0x14140778665004e 0x26ac5a74035832a 0xb441f484710aca 0x15241b580528173) (w 0x177c2cd88e1108e 0x141403e40538402 0x15cc2ca88230cf2 0xc7418f805b101a)) (q (w 0x208c1048ad080b7 0x95c12685730b2a 0x1224243843480fb 0x203433983010266) (w 0x39e3fe84b70efe 0x6440d088191142 0x1f40168113031a 0x76c0f286b50de6)))) (q (q (q (w 0x1d2c376879105c2 0x2dc06380bb1066 0x254c466873f0e8a 0x1164029881f00b6) (w 0x2054081880f06fa 0x205c0778665001a 0x12dc11c405b85a2 0x1f62cf83e908e2)) (q (w 0x3ae40c81a112b9 0xb8c06187fd00fa 0x1cfc3a288330dda 0x95c104802d05ee) (w 0x19940068815049e 0x1392082c59f01de 0x2d4440c84570d4a 0x203426189890cf2))) (q (q (w 0xc9c18f8b770412 0x254c17b831d064a 0xb8439888331092 0x16c1c1810503b6) (w 0xb4440b80ef0cca 0x2aba02dc807004e 0x42e4b7847b016e 0x4ce25b815d15c9)) (q (w 0x2afc06387311569 0x4cc406831f13ce 0x20540c68191033a 0x23f20a0c0ef001a) (w 0x1094126834503b6 0x2d2408580b7005a 0x3440a84b70282 0x14141ba845901de)))))) (q (q (q (q (q (w 0x2b4410a82170412 0xc4421410b8aee 0x1a9440e819f1692 0x85408588190342) (w 0xd456887fd042e 0x11641ba881f0aee 0x2054081880f00a6 0xb4430380ef001a)) (q (w 0x2e2018c807004e 0x95401680eb00fa 0x212437682f70412 0x76c17087310e72) (w 0xe04018859f020a 0x192432286671046 0xb4417d805b0c76 0x205440380270206))) (q (q (w 0x205c0778665001a 0x92c40d4031809a 0x2c8c375802b13fe 0x7fc034865b06d6) (w 0xd641781328057 0x254407804706c5 0x207c5d880351032 0x1a40ff82c90056)) (q (w 0x57452189430016 0x20544038027062e 0x203433c8695001a 0x2a6a015c31d063e) (w 0xd0c5648add13e2 0x11e41c87570fe2 0xac3fe80c305c6 0x258441283f9064e)))) (q (q (q (w 0x1d4c5d2868480a7 0x2124339874b10aa 0x4cc4a9880d0e7e 0x6843fe88190056) (w 0x14c0c681950322 0x3bc0068815004e 0x1e2015c961104a 0x4dc130886d13be)) (q (w 0x290c3f0830d0016 0xc7c406831702ba 0x14e322864b063a 0x39c4e886f11201) (w 0x1d2c3c887531032 0x4240c681910342 0x1d1442480b70176 0x254c46683f90e7e))) (q (q (w 0x3440a87fd00a6 0x11a029c0ef0cca 0x30c50482e3064e 0x199c0298047832a) (w 0x20944b082fb0056 0x40c02688170062 0x1c2a015c807004e 0x16ac0518483018e)) (q (w 0xb8446886850386 0x215417f830105c6 0x1d4c3aa87491066 0x1a12018c673067e) (w 0x1fc4180833d1746 0x1cc441c87490eae 0x13633982e3022e 0x8044118b19103d))))) (q (q (q (q (w 0x954126855b03b6 0xbdc1a18209055e 0xb442487b50eae 0x25bc39887371072) (w 0xd2029c01d05c6 0x30c3fe83170622 0x270c222888d00a6 0x1004268827908ca)) (q (w 0x203418e84290cd2 0x40c40a82fb063e 0xd600682d709ba 0x4c40f8bb10a61) (w 0xf42b980bd0022 0x116415782c504aa 0xbdc08783430412 0x212437687b50eae))) (q (q (w 0x1ce439b8839005a 0x201c171896f0e62 0x190c183403d803a 0x1ff4099892709ea) (w 0x205c01e80b70186 0xb5c3548b9b006a 0xc74015869f09ba 0xc7c4068327064a)) (q (w 0x201c006881505f6 0x206a01ac103004e 0x1c0c1d1800b0bb2 0xde40bc831702ba) (w 0x22ec22680e50ffa 0x214040896712de 0x1d5c3f883430e5a 0xb8c39c88390dfa)))) (q (q (q (w 0xac34f800d102a 0x9c168831f101a 0xe8a01ec669100e 0x24ec2ec861501ba) (w 0x290c00581ff1036 0x30c3fe831702ba 0x203418e802b007a 0x201c01382d1063e)) (q (w 0x12cc0838078807b 0x18641d180410806 0x206c49d82c90bb2 0x290c005806903fe) (w 0x30c3fe831702ba 0x205c077845712ca 0x206435582d1007a 0xc7c40682fb006a))) (q (q (w 0x201c0138103063a 0xd6015800d102a 0x93c00586191035 0xb84168823f03b6) (w 0x1aac18b815d1286 0x8243fe8833102e 0x1d5407280ef05ae 0xfe44b68a09101a)) (q (w 0xd417d8031067e 0x201c01382730206 0xac34f800d102a 0x70c24186b2806b) (w 0xb8418082ff11a2 0x1cfc419874b10aa 0x1344d380c70176 0x4cc4068673063e))))))) (q (q (q (q (q (q (w 0x1ff440c8b9b05ae 0x6340ca81910342 0xf634f800d102a 0x19e4406831f0061) (w 0x9c139803d006a 0x2412013c02b0d3e 0x176c438402b85b6 0x108c4d084208063)) (q (w 0xf62598b70806b 0x18aa020c1a117e1 0xac419e404d8bba 0x7c41704053864a) (w 0x1c603885ee80b7 0x269a03ec1ed0475 0x19dc24a409582e6 0x24b205cc4030966))) (q (q (w 0x17e42d240bd863e 0x49a073c56d0ae2 0x199c07340eb96c2 0x4162cd88bc81cf) (w 0x1ffa083c6671769 0x9b41864109810a 0x43e01c894e8217 0xd0a099c0270ff5)) (q (w 0x63c54d41418336 0x1a8c564833d067e 0x1a2c251877682b3 0x17b4318417395c2) (w 0x1c020c7c60b0c22 0x158a0cfc2c5056a 0x1d1c17982ff0412 0x84c11a41c38e9e)))) (q (q (q (w 0x2b542ea41d383ce 0x80634286870766 0x2b5a11ac99f05d9 0x217c43742398cf6) (w 0x2ae055830e847f 0x2a7a087c1e7021d 0x142c038424b8986 0x94e21e837c849b)) (q (w 0x16f212ac0c31515 0xdd431b4257854a 0x17b4108855684bf 0x9d60778ab084db) (w 0x29d42ce89191609 0x9e61ad83a284ef 0x258a13dc92b1019 0x2a6c0cc427d8c76))) (q (q (w 0x2aac5648a03113e 0xbcc0b880f68333 0xd2429442a585ee 0xb1e1ff83fd14ce) (w 0xb263d886d10a5a 0xb4620480fb088d 0x110216ac59d0ec1 0x1dda16bc40709aa)) (q (w 0xbb65708b3b120e 0x48a178c50f127d 0x65c56d42fb81fa 0xbf610d82e0832f) (w 0xc1e34388b90d09 0x2a9a188cba1144d 0x2214342431980d2 0x19a434a43378602))))) (q (q (q (q (w 0xd0600f809c8677 0x1a0a15dc5cd0575 0x23e21a4c6710932 0x2ae435d43718b32) (w 0x2b042fd43799062 0xd8423a88008753 0x1004234842087ab 0xff651b815a87eb)) (q (w 0x1dda216c2c317d5 0xb0c0a044358436 0x10f623a85ea8873 0xc8c190860911a1) (w 0x111e24f88d08643 0x112635387af1295 0xe22225c9e505c5 0xc7c4eb40838106))) (q (q (w 0x11ae177877688bf 0x11aa23ec6a3104d 0x2b245558a031066 0x8a44eb87f70eaa) (w 0x19a442c42298d46 0x12062eb862088d7 0x168a242c0cf12f1 0x163441144898a96)) (q (w 0xdfe2a5837e893b 0xe02255c54b0b41 0x143c41143818a96 0x139628a88228993) (w 0x208a27ac5f91045 0x15b4411450f8ace 0x146e2b488228a2b 0x208a294c56b1045)))) (q (q (q (w 0x152c11245318ae2 0x14ce2a58604844b 0x21b2111c54b0445 0x164c41145358a96) (w 0x154e2c788228a8f 0x208a2adc5971045 0x19ac41145638b22 0x159e33388228acb)) (q (w 0x208a28bc5171045 0x17fc41145698be6 0x15b630188228ad7 0x208a2aec55d1045) (w 0x874411437b86f6 0x87e10f8822843b 0x208a2b8c91b1045 0x26bc411458d930e))) (q (q (w 0x16464f988228b1f 0x208a2c9c9991045 0x28444114595945a 0x168639a88228b2f) (w 0x208a2d1c8451045 0x2bc441145a595de 0x174657688228b63 0x208a2f5c9e31045)) (q (w 0x2f5c41145ed931a 0x17e64d688228be7 0x208a2f4c5e91045 0xf6c411445d88ba) (w 0x17ee46d882287b7 0x208a0d2c1a51045 0xe3c41145ff90ce 0x152e2a58812871f)))))) (q (q (q (q (q (w 0x208a300c88f1045 0x245c4114603966e 0x41e08388228c0b 0x208a073c0e71045) (w 0x256c34442f185e2 0xda61b48bb28c13 0x1962305c29d0441 0x1c92308c4010aca)) (q (w 0x184e004826502ba 0x76616c826b03b1 0x1ffc14980850075 0xbdc49681711246) (w 0x38a01dc213003a 0xbbc1af40e3804a 0x1dda135c73b0a86 0x2b2450181991496))) (q (q (w 0xc9413587f71556 0x8a63518229064e 0x79c439871b0fdd 0xa4e03d807884d7) (w 0xcc21a9c3530075 0x26c0c488f5053e 0x26e34a86930c46 0x14a20c4c47504ed)) (q (w 0x13d434942778f42 0x18561bd82d08663 0x1a5230cc6e50225 0x41a316c56709ea) (w 0x2a31bc49d0992 0x33c1e746398a26 0x100406b8422879f 0x7ec10183810016)))) (q (q (q (w 0xd8432d8a75087a 0xa7614e8bf2887b 0x232a322c59d1271 0x176c14546518b32) (w 0x2fc10d465f84d2 0x2c52333c2e305c2 0x58c0cf466b8b3e 0x19cc49483370392)) (q (w 0x72644985ee82c7 0x23e04788df02b5 0x23f219bc13b07f9 0x14140f6857f069a) (w 0x15e41a988fc87fb 0x21240f6850507fa 0x219439b86c30e62 0x2b3c555898e86a7))) (q (q (w 0x21544c982e1120e 0x7b401743fd9066 0x2b32341c5c70b06 0x11d445546918c76) (w 0x10d42ea46c786c2 0x1bae0f38aa88dcb 0xf361e684a309cd 0x1bc625280c31389)) (q (w 0x139c270808b1579 0x1a0e351868289cf 0x1bbe4328a070ddd 0x1bce2b2837b0a29) (w 0x206237cc3c51511 0x11cc40c447188e2 0x13a6274881888e7 0x20620d8c1b11031))))) (q (q (q (q (w 0x12dc40c41af835e 0x1aa63548818896f 0x20621efc3df1031 0x12d440c44b98972) (w 0xf8e1f18818896b 0x2062268c4d11031 0x134c40c44cf899e 0x13ae275881889a7)) (q (w 0x20621f4c3e91031 0xfbc40c43eb87d6 0x13ce279881887df 0x2062276c4ed1031) (w 0x11dc40c44f189e2 0x11b6236881888ef 0x2062232c4651031 0x12bc40c44ef89de))) (q (q (w 0x12c62588818895f 0x2062266c4cd1031 0x6a440c41ab8356 0x6ce0d988188353) (w 0x2062280c5011031 0x13ec40c44f789ee 0x13f627e881889f7 0x206227cc4f91031)) (q (w 0x137426d44ff89fe 0x6de26e81b689b7 0x1aaa1f8c4dd07e1 0x137425e46ab89ba) (w 0x12fe26e84be897b 0x6e20ddc4dd0375 0x137423c41b989ba 0x13762cd89b688f3)))) (q (q (q (w 0x1852209c3e10825 0x15f4136461588de 0x10ce330843284db 0x4b221ec4750879) (w 0x1a8c1fe412d873a 0x66635181988e07 0xe5c1ca83b90745 0x19a42688a3a872b)) (q (w 0x13ec04c84f68e17 0x154c26488f88e37 0xf8c25a84f68e43 0x134423684408e47) (w 0x2410347258cd2 0xf8c2804009800a 0x1ca645188148e4f 0x10461fb84510821))) (q (q (w 0x3aa397c6a71335 0x1dda399c3f510fe 0x1f9a1aac3550ec6 0xcc239ac6690cea) (w 0x15a424043318ace 0x100c25787e48903 0x196c54c81868e8b 0x240e78028830f)) (q (w 0x175c33d85bd0be6 0x13242b48a991212 0x19f409f808e8013 0x21e405282e28053) (w 0x23e00e821b0a3e 0x1ed43f889250a5d 0x14be17087371072 0x1aca2b4c90b0c51))))))))) (q (q (q (q (q (q (q (q (w 0xc0c17f816d0146 0x5c0ee887b0b56 0x19a426886968607 0x17ce33988628b57) (w 0x13fa1f8c07507e1 0xfa41cb46b387de 0x1d464e686268e9f 0x11021c7c4f5071d)) (q (w 0xc8c53d475989a2 0x1d6e1be850e8647 0x13fa38ac7151361 0x1e1a3b0c4fb0776) (w 0x133c198477f8b3e 0x1e1624b84fc8f07 0x18823c3c6cd1701 0x1e21dcc53f0772))) (q (q (w 0xc7c4b646218362 0x28ec26987508f37 0x42449147a98bea 0xcac19486c300e2) (w 0x84c0fc85a90e6e 0x7b4377886514ae 0x1b5a038c6830af2 0x1ffc3e780f5010a)) (q (w 0x17bc40882f71246 0xa6c19d88490d86 0x179c3988737063a 0x152c377886514ae) (w 0x19e42bc81ed0426 0x1c603885c31016 0x21605e882b05c1 0xb7a084c993161d)))) (q (q (q (w 0x21d200cc01b0032 0xbda00dc4a50fda 0xf8c1b6429b803a 0xbde1608a5a85bf) (w 0x1f601b82c100f9 0x2aa194c2030c89 0x11d43f240ab815a 0x11c41f485008657)) (q (w 0x145c10e86f28677 0xcbc0d6843e843b 0x35452188f5065a 0x1aea1b6c679062e) (w 0x13fa158c2bd0562 0x14aa21fc1b307d6 0x1a5c295c8f5055a 0x16a631d854b8d26))) (q (q (w 0x1a4c38d852b09f5 0x14ae334846d0b56 0x191642a810905d9 0x1e2379c4050015) (w 0xe123d7c1b30356 0x1d621d5c3b10756 0x1d6623284010cd2 0x1a2a3dbc56f1029)) (q (w 0x35c45447e1894a 0x1a9452084468fcb 0x13c23b874e8fcf 0x151c1be85308e9f) (w 0x1d3a298c10709ea 0x13942de474f8b3e 0xe6423383808fd3 0x1fbe42f8b528fdb))))) (q (q (q (q (w 0x18b2400c2130535 0x156c10e48038d52 0x202e354858e843b 0x2a72401c6791005) (w 0x28cc55a481188ca 0xbbc55587769027 0x8da177ca031592 0x1dda007c00f002e)) (q (w 0xa9240cc66f0ce2 0x206e104837d0852 0x2a0a411c4f50d39 0x1a34280482b8c86) (w 0x196241ac4f9105f 0x1a72420c51305b2 0xc9c3e348438ad6 0x1d743e5898113a2))) (q (q (w 0xc9c17a47c78e76 0x85c1928bb6908b 0x20b63dc8849105a 0x1d1221fc43f11e9) (w 0x1aa4385474588e2 0x10042328420908f 0x140434784f89097 0xd842a985fa8d1f)) (q (w 0x124c0c184da8bf7 0x107625a841c8307 0x40620284010201 0x42e33d82d90215) (w 0x1fea235c46908d5 0x2d7c093446188c2 0xfa416f4493824a 0x18860d4862085bf)))) (q (q (q (w 0x26e2b384f50135 0x64e0c981a30d9d 0x213e35a80f50d75 0xa9c13782a30a35) (w 0xa8e227840e84df 0x17f4314829f0d29 0x10fe21f8696853f 0x22621f3c3e71011)) (q (w 0xcb418648538336 0x214e2528852861b 0x20b64e8882d0ea5 0x2744192820f1099) (w 0x1ea62ec87a8841f 0x32a426c4a5112d 0x1ad407686bb0566 0x84438a40cb81d2))) (q (q (w 0x77c0f78a630196 0x243a076c0390afe 0xdd435787b914b2 0x28845db457f8cc2) (w 0x1ee42ab85550bce 0x2022331c6631092 0x128c59347159372 0x21663d784fe90af)) (q (w 0x216e1f486a909ed 0xcfc1a183270fa5 0x20e04480828fa7 0x22612a80c31731) (w 0x2b0a190c6a50641 0x2b8418386710f0e 0x1a941a186bf060f 0x79c17088390fe2)))))) (q (q (q (q (q (w 0x1a940294787856e 0x1a9418347878f0e 0x41c326809a860f 0xbac59a843a8137) (w 0xf14347443b864e 0x133c31483a31186 0x1e4a314c3e908ee 0x18a42278a9f16b6)) (q (w 0x1a54349809b0986 0x19342b385a50456 0x205c3328373020e 0x209427a852906f6) (w 0x203c10485730b06 0x26e109881f0b0a 0x2e6c227849f1105 0x205c1fb809b0d3e))) (q (q (w 0x209427a852906f6 0x203c10485730b06 0x26e109881f0b0a 0xc7407280c51409) (w 0x12443fe88231152 0x9e425784b30916 0xe344da8a5d0016 0x26c40a87b7115e)) (q (w 0x19342c685670b4a 0x41c28b86550ca6 0x14a41bd88170cca 0x15cc2c1882509ea) (w 0x207c2c2880f0412 0x6844b5409b8426 0x1fec34f8b9b08ae 0x68455f8618818b)))) (q (q (q (w 0xe8a30cc0ef08ae 0x133c2388279083a 0xc7400688150c32 0x3bc06286950d26) (w 0xdec40b809b0ff6 0x163432686530a52 0x203c08384f50b4a 0x207c2c18585104a)) (q (w 0x8bc11685730412 0x248204dc2130ace 0xb82062c4ff09a6 0x1636406841d94a2) (w 0x16962e687ef05c1 0x2f0420183c50745 0xbac19e46198abe 0x20e43578757133a))) (q (q (w 0xbae00e82e10e62 0x1ff20fec1fd1011 0x250c1c6468f90a6 0x19640e8868f0966) (w 0xe3632d86770806 0x684077845712d5 0x1fec589868e8f27 0xe341d183c50f26)) (q (w 0x16fc1b084c90ace 0x1324465865b0bf6 0xdcc11582ea871b 0x1a9c1c685f1102a) (w 0x8b41178515101e 0x18dc41285871786 0x132428d856b0a3a 0x15cc04d85670412))))) (q (q (q (q (w 0x28fc3fe422f8426 0x275c258880d0eaa 0x133c5bb84fb087e 0xbae00687fb08ee) (w 0xd741ef80c50731 0xbaa062c4770f5e 0x1ebc06283a30cee 0x10ea062c00d0ff6)) (q (w 0x1fc419e8acf1556 0x1c0c41c87550f1e 0x1994116822b05c2 0xdcc23f822b87ee) (w 0x258428e8bc30a2a 0x18dc4128587045e 0x159c104809b0992 0x26ca116c5730426))) (q (q (w 0x12e43fe822b0ce2 0x8b41d183df09f2 0x1ebc23b80c50d1a 0x14541b9800d0ff6) (w 0x8bc4b0851d1786 0x18dc4128587101e 0x132428d856b0ada 0x84c2b985670412)) (q (w 0x25ec41a40c58136 0xef41e283991782 0x1d142fd83610746 0x31440a865b08e2) (w 0x20942c3880f045e 0x132431b851b0ad6 0x82411385670136 0x295204dc5730426)))) (q (q (q (w 0x1e1434440c58b9a 0xc6419b800a8457 0xe12116c15d1286 0x1d9a117c38915d6) (w 0x134429542eb8b36 0xe161f4885886bb 0x12e1f6804b0731 0x18d43d286af0865)) (q (w 0x20221c6c3e509c2 0x66c1c643df8bbe 0x17aa1c6c6a5094a 0x134419843e58a8e) (w 0x134434c44338d52 0x17741dc443b8d52 0x10fe25183028773 0x2daa270c6a5088d))) (q (q (w 0xad435d452b899e 0x17764f5832316ce 0x1b6a2efc7db14f1 0xbba007c00f0fb6) (w 0xc4440442ef90aa 0x17ae3d787268623 0x196c32989b50d8d 0xfa42cc862a8be3)) (q (w 0xb8c0f585de8c57 0x2a409545df85c2 0x77417041298252 0x1344222412b8bbe) (w 0x2a2efc4650cd2 0xdec2ad821d008a 0x2022022c5650c2a 0x5d404a42838506))))))) (q (q (q (q (q (q (w 0x9861308808812b 0x2cd22adc8d51011 0x22d2043c08702ea 0x14644e3417588ca) (w 0xab615685328d1f 0xae2299c46d09f5 0x9cc18d40338066 0xc5e18b88088573)) (q (w 0x2022140c2811011 0x7fc4044205840a 0xc6e2ec880883ff 0x2022182c3051011) (w 0xa14404428d851a 0x17662f18808850b 0x2022035c06b1011 0xa1c40442898512))) (q (q (w 0xa2e1458808850f 0x81a138c27304e1 0x994404420784e6 0x1a6034880884cb) (w 0x17922edc5db1011 0x99c40445e384e6 0x9a6134880884cf 0x2022165c2cb1011)) (q (w 0x98c40442d385a6 0x18e031880884c7 0x2022032c0651011 0x22cc40445e59192) (w 0x1b1e47088088d4f 0x20223b3c9ab1011 0x9cc1534785939a 0xf1e1e38808854f)))) (q (q (q (w 0x20223c9ca871011 0x277440447978f2e 0x5760ae88088f4b 0x20222ffc5ff1011) (w 0x138c404438b8716 0x5a60b4880889c7 0x20223f7ca691011 0x13744044823963e)) (q (w 0xc6018880889bb 0x202241aca371011 0x1a3c4044105820a 0x17e139805e8d1f) (w 0x202218cc3191011 0x17b440445f98bf2 0x21664e088088bdb 0x202219bc3371011))) (q (q (w 0x184c404485f939e 0x197e32f88088c27 0x20221c7c38f1011 0x184404486191c6) (w 0x1ea63d4880880c3 0x20221b6c36d1011 0x9cc13747518ea2 0x8b6116880884df)) (q (w 0x1502139c2eb1011 0xa443042eb96de 0x1f242d685ee9013 0x1ec4358806f0aa2) (w 0x77c0f780ed0f72 0x28043b4876b01d2 0x1414330838708f6 0x287a037c37508b2))))) (q (q (q (q (w 0x166c54c40e98b7e 0x146413385bc81db 0x85c07981c883bf 0x198c17a8551042a) (w 0x1cc41a888490f72 0x740f9886f11fa 0x163a0e4c3750a0a 0x24404b83970702)) (q (w 0x1cec1d482e083df 0x45c3fb80c10eba 0x85e24f86a509c2 0x1d54419830305c1) (w 0x1d5c3c343038186 0xd460f382e11072 0x1a94339849f0fb1 0x15409443a9803a))) (q (q (w 0x1afc1834005800a 0xadc1e080530253 0x3d607a8844860f 0x14fc5b480251155) (w 0x25221e0c3df0e2a 0x8e416d87dd0286 0x2cb45c188188473 0x146636b86cc88f7)) (q (w 0x3bc12a873d1001 0x215417e847a84ab 0x1cb217ec6a51066 0xc9c1928831047e) (w 0x1d5405d82fc847f 0x1a940d08adf11b2 0x20cc55982fc8b1f 0x234421f883685fb)))) (q (q (q (w 0x2b2c33982e105c6 0x20e4174443f8d4a 0x4340bf82310df6 0x132086c17102da) (w 0x7f4188404d87c6 0x8c61f8862482e3 0x574382898b02d1 0x8445dc87c282d3)) (q (w 0x641ac421184da 0x1dc45518387074e 0x6638b871d1066 0x2ec1ff8a8d0221) (w 0x28940f58b7d14c6 0x1aec3b1801913ee 0x1164006819d0322 0xb0c00e80390422))) (q (q (w 0x2ee2e5883a8033 0x2a0cec2b30d95 0x168a108c21d0c2a 0x144c1b8421d87be) (w 0x7dc00080d284db 0xb8c109800e8003 0x284c50a8812801f 0x7de17081eb03ba)) (q (w 0x15602a80730201 0xbba188c19b0531 0x2bfc0b742ef9066 0x20cc42a8ab91556) (w 0xd661618adf0eaa 0x9fc34583b50ef1 0x19c4337872b0fe2 0xb8406287371072)))))) (q (q (q (q (q (w 0x12dc3fe43a78b9a 0xfc653e86ba876b 0x231a108c5650421 0x101454043ff83f6) (w 0x196c1b0818901ae 0x168e1b285e88313 0x4aa009c0130ffd 0x1fac3fb88490e76)) (q (w 0x66419381588b5b 0x1d5c3f889d11406 0x172c2518b5282b3 0x125c25281668333) (w 0xc2c0c28a6a82cf 0x1ff22f4c0af0626 0xb5c1ca4615835e 0x167c2d8856506f6))) (q (q (w 0x202a1bdc46f009e 0x127c5a9439587d2 0x4c409785188acb 0xbfc180868904b6) (w 0x4be339874d0fe2 0x96e1b0874502e1 0x146620084670abd 0xcda2d8c8351011)) (q (w 0x22c443940d981b2 0x217c0ff8282866f 0x191641986448cc3 0x16a627d871b0b51) (w 0x17aa12bc5f704ad 0x19dc3c145eb88e6 0x141442888168bef 0x19cc33b85f706ba)))) (q (q (q (w 0x198e00687fb003a 0x19245b583cf0ff9 0x205c1fb84510afe 0x17dc1ae85770a0a) (w 0x198c406867d099e 0x205a1aec00d0ff6 0x17dc1bf87250b6a 0x33c00687fb091a)) (q (w 0x203c1ae84b10ffa 0x15fe00687fa86bb 0x14ca2dac73105c5 0x15dc59044cd899a) (w 0x133c27e83cb0bee 0x12c4266881708a2 0x1ca406787fd035e 0x10341ae87690b6a))) (q (q (w 0x22fa1aec80f069a 0x12bc26786770b52 0x1fec5a58132899b 0x20541bf8759102e) (w 0x1aa42fb880f06ba 0x37c1b7827c8a67 0x13ec38d84cd0a96 0x2054257853308e6)) (q (w 0xe7428e86a906ba 0x20521aec4cf0cee 0x1dfc257880706a6 0x40c23b838509ee) (w 0xfa435485f7099e 0x12bc238885a86df 0xdbc3fd800d102a 0x23f21aec4cf06ba))))) (q (q (q (q (w 0x15e41c08391068a 0x9e21b7c1ed0a0a 0x159c14f83990cea 0x272c028836f0a8e) (w 0x3440a81b500f2 0x23120dac2270ff6 0x30c1c882e9068a 0x15cc3fe85050702)) (q (w 0x7bc0d88091072a 0x13440be81b5012e 0xfa4238833b09ee 0x3440a81ed0d52) (w 0x6c428040918ff6 0xaac07341b187de 0x107c1a2806f0ace 0x253c05b89ef11d2))) (q (q (w 0x7b4113851d0c0e 0x1be22c85850072 0xdd418d82630b25 0x1dc4361838903d2) (w 0xe8c1e587390e6e 0x634393850105c2 0x1aa40d8807900de 0x134c2c2800d102a)) (q (w 0x116455d87fd06fa 0xe40f684d1102e 0x4cc1ae8091101e 0x16fc017406f8ff6) (w 0x8ec0f483390ea2 0x7b417087370d86 0x1d42073c5850072 0x1f40f48a6301d2)))) (q (q (q (w 0x1bb436187b50226 0x161401c87390e6e 0x31c17080e988b2 0xa3c2fe80e7129e) (w 0x1164099803903da 0x83427a40e78ff6 0x31c0898a6301d2 0x1ce43768459129e)) (q (w 0x1b0c11d82b3046e 0xe42c281ed0e6e 0x15c2f0836881d3 0x1943b3809d0746) (w 0x1b0c11d81e9055e 0x39c03c88650e6e 0x1ff403784ed09de 0x134c40b84591576))) (q (q (w 0x20540f686a909a2 0x1fec01c8227001a 0xd74048880f0b0a 0x63407440578266) (w 0x15c3fd86a909fa 0x161439b86c300fa 0x4cc1ae8091101e 0xe8c1ba845c80df)) (q (w 0x2761e583e30712 0x27427e81a900dd 0x205c22c8abb0ffa 0x1dc402b86a906fa) (w 0x1b0c11b82090e72 0xe40f685850e6e 0x4cc1ae8091101e 0x1c8c1d1406f8ff6)))))))) (q (q (q (q (q (q (w 0x246354884708ca 0x15c048806f10c9 0x1fec006881506ba 0xc7413a40578266) (w 0x692037c5f50d32 0x254c077831d1002 0xba440b87311092 0x1ff41d180c3108e)) (q (w 0x205402b84b7096a 0x1fec099800d03da 0x14c202bc35d0d52 0x265452b820909ca) (w 0x1cc442489bf063a 0x4c01d409190ca 0x15e4364821316ba 0x1ee436180910ace))) (q (q (w 0x219439887371092 0xb1c36a401383da 0xc7c17f874d0f66 0x964134880d0ce6) (w 0x21bc0fa831b0b7a 0xee2d3801d05c2 0x16f433982691019 0x14b4163831b10f2)) (q (w 0x1cc439b87b500ba 0x14142d3801d0076 0x281c4d8403b8aee 0xec0f2821505c2) (w 0x159c1c0874f101e 0x201c33a85f50c8e 0x15c08188170026 0x1d0c4ca403b8d52)))) (q (q (q (w 0x1edc210405d9362 0xb243c7890f102a 0x18fc329805d042a 0x1e440682570ce6) (w 0xfbc27584ed00ce 0x7243d4831b03be 0xe043a7880f0aee 0x169c00e86070a0a)) (q (w 0x4c40386750bea 0x130c02b8103102e 0x26fc18e8a3b09a6 0x1d6a033c6a90076) (w 0x19c3d084e5072a 0xec51d84d31216 0x1aa42fa8013100e 0x4e40b80570206))) (q (q (w 0xc7418f88031019 0x201c2f0838e8077 0x18ba033c86510de 0x15cc403852d00fa) (w 0x203c1be852904ee 0x82400e881701ea 0x18a41ed407d932a 0xcc4316807d0a8e)) (q (w 0x82429885030c9a 0x212436187b5132a 0xec03387310e6e 0x15c354856709ea) (w 0xd7400983a307c6 0x170c269822a8077 0x206403d82c900f2 0xbd4079821b1206))))) (q (q (q (q (w 0x17410a801d01ea 0x15dc3d8852d10aa 0x1cec17087470a0a 0x17f43e187bb0f5e) (w 0x178431385e70aa2 0xdd42bb808d0166 0x295c403874f101e 0x205c02b801d0d52)) (q (w 0x4c1d183e3074a 0xec1c0850506ba 0x205436287fc80bb 0x92a033c4b50972) (w 0x1c9c27e8815089a 0x1f043c880670bd6 0x2cc31385e70aa2 0x743548865100e))) (q (q (w 0x1ebc2f0850507c6 0x179c059862680cf 0x14143648551100e 0x1d4203ec57706ea) (w 0x1cec03380770bfa 0x2342f0807d0f86 0x7435483750aee 0xe8c1f1881700ae)) (q (w 0x19e01d835d0026 0x1c434a84b504f9 0x7e41a985e7068a 0x1d3c40386ef16ba) (w 0x19e4033880f08ee 0x17418e831f101a 0x1aa4303803b0702 0x4c1d180570206)))) (q (q (q (w 0x230c21d401386ba 0x1ebc1e285fd0c4e 0xe8c1f184ff09ee 0x4c423846d09a2) (w 0x4e354835d00ae 0xe8c26f82690cc1 0x2c25884b900d2 0x5740d7836d02d2)) (q (w 0xb8c3fe80b7062e 0x5a201dc73b0f8e 0x199a02ec317035e 0x1ff40ac87d51072) (w 0x1fdc345849700ba 0x14745d889610076 0x20943418133100e 0x1f2c3fb403b8026))) (q (q (w 0x17618f883702c6 0x1cac44f807f04fd 0x2f1c338866f075e 0x14bc39b8327064a) (w 0x283415f8829018a 0x203401d81f305c2 0x2ec4341802700ba 0x1474009882512c2)) (q (w 0x17628685068077 0x19e0c280b101fd 0x1c632d84b51239 0x1cd41bf80671085) (w 0x13443ac81750cea 0x19e32d84010cd2 0x1ff203ec643084d 0x1ac539408d8966)))))) (q (q (q (q (q (w 0x33c5a340918976 0x2c60ea85bc813b 0x31614e823117e5 0x39e40785871049) (w 0x7444a180ad01c5 0x2461ad8090815b 0x146a074c3151019 0x15c42fd81cd0b66)) (q (w 0x20942c1881f0cb6 0x12bc25a86a90746 0x11c42b984f909fe 0x44e3f6839281ff) (w 0x4ce56182b3113d 0x1ff20b4c6650da9 0x12bc210416182c2 0x10fa0bac40308e6))) (q (q (w 0x1d543a4883310aa 0xcfa0d4c0410ea6 0x1a9457e8ac10642 0x219441c87f10eae) (w 0x20dc5c6819e835f 0x1fac19f833d0d0e 0x67e33986a30ea6 0x31c0ee84830175)) (q (w 0x2acc5558687106e 0x215418082e305c2 0x1d4c3aa87491066 0x2ee33986a313ae) (w 0x31e41b83b30ef1 0x6c625b83170459 0x1c20daca7f0d09 0x24241d1812d0ca6)))) (q (q (q (w 0x1d1423883610b32 0x1641bc41c98cb6 0x7a613487e880b3 0x1d520f7c2610619) (w 0xdf20f9c43905de 0x1ff20fcc5a10866 0x14d4143420d862e 0xbcc14881928457)) (q (w 0x8c618f82f2845b 0x8de26485f10cb9 0x4b632d839f0259 0x28ac06e81d70191) (w 0x61c06288468193 0xdf406483a3037a 0x41c27a85a1025a 0x15cc113865d0992))) (q (q (w 0x1fc40b940c98cb6 0x1dd443986a51072 0x11fc1c186070b12 0x185c30e8aa081bb) (w 0x7c0128113084a 0x74410386770806 0x41e33b84030cb2 0x12442f981cf01d1)) (q (w 0xcac05b87b7092e 0xc7407787fb1502 0x1cc442489950536 0xd8432d840d10e6) (w 0x19a440b809b0806 0x37204dc6770c96 0x16fc04dc09b020e 0x4b41b883c10746))))) (q (q (q (q (w 0x89c11b88af07aa 0x24240e4840d0a3a 0x196c2b980c906c2 0x16fc04d83de81bb) (w 0x4b41b886510746 0x24240e4851d044e 0x196c2b980c906c2 0x2a943aa88208137)) (q (w 0x3743fd80c90392 0x1ff2074c3df03ce 0x109440b84b30112 0x89c1038a8f0a32) (w 0x3743fd81c90cb6 0x76c04d85130ca6 0xd842b980e90a92 0x12cc21240898192))) (q (q (w 0x2a40bc40ef9286 0x205a083c51908ce 0x3bc3fe810704aa 0x152404482050016) (w 0x72432d857301d2 0x3743fd80c906c2 0x144c26486530c8e 0x2a445a40898136)) (q (w 0x113422b8b69102e 0x1ff431281970d1a 0x14404883e705a6 0xb400f800b040e) (w 0xf84498811303b6 0x144c04483a3037a 0x1fec04d86530992 0x7241b0890901ba)))) (w 0x196c2b982270192 0xa3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,397495664957959652514263631040191796518916),(1,222653386473476),(2,534850550051423522048869294224),(4,604187585622912031222219997286),(6,696345),(7,422001316263686841921728822604929628864536),(9,16174063712),(12,18777455066106590926831337683099590681),(13,38689611161288901661032477),(14,119),(16,65289410679057909309145233),(19,327705),(20,66499000599488435621961876),(21,9224227823599723126931),(23,576520132911472676),(24,9003069581441411350572),(25,89464347776934416151158801),(26,604185469781294710348062105748),(29,827488),(30,66196547783655892404306060),(31,62870636594534725597626501),(32,175928370511897),(34,7933059328927998353510),(35,70376327716889),(37,72846340893919642593206417),(38,77380144830940816575168608),(40,1085493418572718121),(41,175930450763821),(42,64383085321290403569279108),(43,132501352521824),(44,93091420401700629914001424),(45,20669898757),(46,108203214755541697383669795),(47,1080994218402095149),(48,8707894651364685422636),(49,79724056453164),(50,86321394720812),(51,71032841479536254284660832),(52,86321126219820),(53,112710479093804),(55,77380144844447759246532633),(56,8449581680390569566304),(62,972894630655189140),(65,99135754527523827993550865),(66,56628808589348),(67,53171716242298208383424656793992921112),(70,121510733455388),(71,124836238977180750427496485),(73,16846110924),(74,20804526111),(78,27985092637),(85,9224227824150619791507),(86,959365137994809493),(87,14362566807),(88,75566645439072129009385639),(89,132503030800428),(92,999919528094965914),(93,508940846713085977),(94,170431215001641),(98,40047821170884083536197619750427467873),(99,7707632594077768231984404034445340),(101,402911604487639947782685136774993968955396),(108,64382236712511820130312236),(113,743179710624866450),(115,131954817966121),(117,65289890294399977131229320),(118,9003096604688443056292),(119,73752555629778846946181277),(122,170432221863967),(124,959369535638675603),(127,2743299311569360726100668396574844645966348329),(128,117112149622935),(130,77380144817418470874751020),(132,218273728340013),(133,1058450378654703779),(134,46524947402198865567689710114502287380),(135,26599061458841128805802004),(139,70374918676500),(148,114859759216472500931502113),(149,93703114745955203905011736),(150,8892375604550803562701),(151,126940605539701241411772432),(153,6490688017858704886517218026962960),(160,1441222256012689437),(169,30224768984009643862933508),(172,230906032693277),(174,102815277228076),(176,8117414157133011845148),(177,316946806196390563222672080920),(179,7969952814325564186717),(180,1896082519909654610),(181,6368978705862759486646085520424983),(183,14611532744612224180300),(184,9003042552144851132460),(186,9002997513396912554080),(191,1279075622433538068),(192,576520130092335126),(193,122609909063777),(195,72846340952480183121256612),(196,8449626716386238996633),(199,4103511359879034376757658048343591570592989208),(201,215510788980769),(204,208914793373773),(206,10920940922625304371208),(207,124523528663723077856886808),(210,140753260494950),(212,33853501896815531786469401),(213,88521357598816),(215,454916892638126112),(216,7859155236502054371372),(217,88520954880096),(218,4722915986902619013202),(219,88521156264033),(220,725166411895406689),(221,725166411626971233),(222,132507057823962),(225,8782842961082180524514406608388155),(227,27984633881),(228,1085493418573504608),(229,15237451980739866558499),(233,468430989316956201),(234,11476992167),(236,8338770590665645785251),(239,9224444023324233981996),(241,6510043165),(244,75566645439072126391599148),(247,9224218816401005469740),(249,576522881220288541),(251,11807303386232047083545),(252,9224457530272476086368),(254,125905155678252),(255,92919806599212),(256,4237628893340371859489468526179313075270238252),(258,125905155432492),(259,756695457980252205),(261,207986319528567087866688217092),(262,103916398542876),(263,576525631073148969),(264,7933005268139209949286),(267,436895897058877470),(269,218259836411922),(270,9003096601385545547820),(271,96218610196582),(273,95668787273831),(274,95668720124007),(276,7583637533),(277,71333117363368374190268460),(278,118486167835037445548023841),(279,54504919585414888494128214616442478662),(280,170432221634598),(281,11400304032877155483656),(282,2596405948604126034305824772898884),(284,4990039803419352042758830176764051),(286,8449581680390569140357),(287,33853649628396307981074448),(288,65288230010875998232559764),(292,534845714089895152849112998036),(294,33854018590319170944221200),(297,122610110759111),(301,73752924564655371119755308),(302,562166743273900483512545607453928759443472),(303,31435871735624143573663766),(304,102816082649132),(305,129204361715756),(306,102815814148140),(307,129204093214764),(308,129205167022124),(309,62129319551017),(310,8892393618948440531107),(311,609136625364710828609026965549),(312,1053937981793255469),(313,9113777069680456179756),(317,12483174445),(320,103915325792300),(321,6936768498718703976492),(322,8707709976289287110700),(323,8707655929794820931628),(324,8707709976289286914092),(325,8707709972990349377580),(326,8707709976288884260908),(329,11678236689),(330,108203214755541699262816303),(332,576485494066774036),(333,20804059158),(336,13134982559787215790165),(337,102762273749972779681857604),(338,93702007941310781130473490),(339,131403116462125),(342,1080995317913477223),(344,217706591002654),(348,12684853293),(349,111225898279992691584770089),(357,132503030849580),(359,132507057733676),(360,9076770979995400216723),(361,132503030603820),(362,8707894637617837539461),(363,1108005919353659590),(367,8892285521561193054304),(370,169331569369093),(371,4722803378767308029972),(373,73753035317191155001884716),(374,1783634368238624813),(376,9003074083387744747622),(379,10920940922624901521416),(381,65289927079805032363884680),(382,229254953181209),(385,436974733800050848195837528010571202633749),(386,584365431650461091719334166572),(387,14020966718275271893033),(389,855787295844155546),(392,4722803356775263477780),(395,103916399468588),(396,66498779238544706290884652),(397,132507057872940),(401,1441222256012779551),(404,9003042556543233237125),(410,619044377583625475740392505476),(411,70371764412448),(416,62870636617056572025176197),(420,1711438234393518171),(423,7261382443689337159571317329534994),(424,6509928489),(426,32039855012065095822385156),(428,576522881220288537),(431,217706389577757),(433,64382716224268346938425477),(445,8892299027960149778534),(447,13423403111),(448,14362927207),(450,633898146086073738915277381728),(453,8560320691627646812204),(454,31133418946813750225215517),(461,222658218901580),(467,316946805753614654560593543196),(468,441406095501180987),(469,99135939067030405934293062),(474,121510329843740),(476,633899053481513820926045339853),(479,25388696716618210167922692),(480,4949504700516090256064512454238252),(481,116561655931021),(483,8154384221869138329644),(486,106390194929467784553898016),(487,48384216547357),(491,13577312604388730871825),(492,402911604345648235855822955621033229688860),(494,33853465088905123471802384),(495,132507057823788),(498,8892402624498562048102),(500,132505178546272),(501,114912455172192),(504,14611262528633977552912),(506,9003002018100078125204),(508,70372905189398),(509,50583441154067),(510,1878071420941672489),(511,70126146939164004134969480),(517,9224371956933029175443),(520,12544200349122673844244),(521,9445818464106740031689),(522,11400664348888046010388),(523,454914145805574149),(525,8707894648615906992292),(526,70374918676516),(527,990910679573102740),(534,1441214009675423769),(535,1126035162745528383),(536,117108257234972),(538,3911164656671913189394),(542,8449568162991865798759),(545,8191327264457341788313),(547,1711438233655222331),(548,34155733486843122967511072),(549,576511335744577556),(558,129205905178726),(559,175929444229161),(560,83569393999945),(562,119311441764448),(565,75565981279714385457750214),(566,119311441272928),(568,119311307448416),(569,119311307055200),(571,119310501748832),(572,977398781112287329),(573,1783634368238755937),(574,175929444253741),(576,77380144844453266335596646),(578,414379549934632989),(580,1080992017096704103),(585,534850550051423518200377278596),(590,132506789388390),(592,53332153114653),(597,1080992018976014439),(599,121510733455456),(600,121510732996704),(602,121510330736736),(603,121510330343520),(604,121509793472608),(606,995415378645057633),(607,995415378107793505),(608,995415378645057565),(612,15369789542),(615,14967070816),(616,14967038048),(617,14966579296),(621,1004422578033639521),(622,1085493417432391724),(624,208913719533627),(625,72846230087334067254165548),(626,15772442726),(627,479138842422789521373637206837029404786720),(628,122610379333728),(629,122610379268192),(632,141302076940384),(633,121510061940832),(634,16175194214),(635,9445732885817342951520),(636,8191345279406278180960),(637,9445732885817342558304),(639,9445732883617782431840),(644,3726688208735562776580),(647,9076870068534930620518),(650,9076843043636752203878),(651,15235047526),(652,1031442526463664276),(653,9076870068534930358374),(661,8117553796211868409952),(663,576520132709875748),(666,11476983911),(668,103367511405016790553763859),(673,130870942546954602802298909),(676,1062977070777794724),(681,128108474212454),(685,89620734230572),(686,131407277252710),(687,8449581680390569533588),(688,72846488526425624830746772),(689,128108473950310),(690,1711429988056309845),(691,2023526),(692,77380144857964063808102558),(693,16040943718),(694,16040452198),(695,117108861247637),(696,1031441426146426982),(703,1245269),(710,102263172071460),(711,454916891899887641),(712,129208187142246),(713,129758144053350),(714,9003074083389892231270),(715,9003074083390160969830),(720,132506520698982),(721,69218936178205659461886054),(722,508960090381197348),(725,1153058957990281312),(726,14056950456204459819032),(727,33549388792942766262992900),(728,527419283148977895300878458924),(740,1396180758221234195),(744,8449577170191053504614),(746,33853944816854227697106988),(748,130307497500716),(749,130307900350508),(750,14611262528635051712571),(751,968391031967105120),(753,1080994218401955885),(754,8560077473055694192684),(756,9224335910541676855447),(758,842266049990410284),(760,1031449123533430937),(761,59379802398740),(763,1153054010455670880),(764,8892362084954149797932),(765,9003074083390697840742),(767,9003096601385881092140),(768,9076870066881837711462),(769,9076870068531105128550),(770,9076883580983482826854),(772,114860497135799237289353236),(773,97318054715554),(775,13577312605487772540969),(776,75566866754954021261688934),(777,75565907353110007013204012),(778,88520954478620),(780,71637488919836350890975380),(784,95668317429856),(789,77380144848955214816215136),(792,29017208250474767954706456),(795,132506520436838),(796,125909316288644),(802,229256765022253),(814,109958210052137),(815,71032841357924768278478892),(821,72845197051658138817953945),(833,7584129065),(839,8670771446647633502252),(840,1112507869512106132),(844,140753462083774),(845,1031442522436280413),(851,69218419556781605782618156),(852,17248952416),(853,17248944225),(854,30224768984008544149979140),(855,3383639),(856,216056316706820),(857,77380144785897670455730272),(858,218255339962372),(859,220454363217924),(860,220459195646028),(861,217706389553168),(862,224852409729028),(863,224856637816865),(864,3449173),(865,3481897),(866,20670226461),(867,8892362069009083990060),(870,224307687669805),(871,215507366297616),(872,1878068122742440018),(873,220455168622608),(875,224853215133712),(876,1576312652513886231),(877,25388696716618210033680388),(878,3252501),(879,93699942347398217106112574),(880,3252503),(882,277331515939624789599697805330),(884,3449113),(885,4722834881972655095816),(886,3514649),(888,4722915975352914518041),(889,117112149655684),(891,3350811),(892,1044961022464073892),(894,3514653),(895,3547421),(896,29015916919841163728584720),(897,229255758389289),(899,75566940623001156505100451),(900,2892105),(901,1153054011530338400),(902,75566940623001157109244051),(903,3252517),(904,3252519),(906,8892375604548789895212),(908,38689463366630789695668232),(911,3547433),(912,1062975420436652134),(917,3481901),(918,14019962379821019103248),(919,111225344855152483302449200),(921,604181238061297186483876298888),(925,3547445),(928,3449143),(930,1031444725486919776),(931,3547447),(932,3383611),(933,3416379),(935,8892235975916099149920),(936,77380144857966262831267884),(940,118211795796064),(942,3547457),(943,216061149134924),(944,9445732883617581105248),(945,3252549),(946,3252551),(950,3449161),(951,4058752127206894845993),(952,3514697),(953,25389102585522427514757138),(954,3252585),(955,217710416576588),(957,3481969),(958,224307486343244),(960,8707894651364685938725),(961,9445858998151981875296),(962,132503030710316),(964,15301156901),(966,125905424130092),(969,125905155538988),(971,1031441426414854188),(973,70372703911968),(978,8671001142324062609452),(981,3514721),(982,96718788413088096477347885),(983,95668317397088),(985,3449189),(987,89070710726740),(988,3383655),(990,3449191),(991,12550824068),(994,990909029164671124),(995,1950129014979731485),(1001,114859759356107181137436704),(1003,4169450606599229538352),(1004,4722915986901947875410),(1005,1396180758221201427),(1007,8707894651364685938852),(1008,1711438234393518109),(1009,9003078578194030895252),(1010,7859114700806605160595),(1011,29319845722927822000390203),(1015,4746650890291373614996737110458412),(1020,8191345281055680061594),(1026,9076798001594171441305),(1032,9003002018100078477408),(1036,26576117836),(1037,767606852080992924791906435090),(1038,4722803380417850818591),(1040,1441205210092740633),(1041,8670816494189718749228),(1043,1441222257086545965),(1044,70375522926637),(1045,990910679572963476),(1046,576522881690558511),(1047,72241545960741646885978208),(1049,3416373),(1050,8154420250115126222892),(1051,208915800096827),(1052,3449141),(1053,3911115109376611991556),(1054,47193313717680913458562447735689224204),(1055,3416405),(1056,75566940623002805772705955),(1059,132506923491424),(1060,3383607),(1061,9003002018100078084192),(1062,12987084341976450596893),(1063,26295833830207998751014916),(1065,576520132441276445),(1066,3416445),(1067,1711438233655156781),(1068,8670825501388973514796),(1070,3514709),(1071,97318121750572),(1074,20670357545),(1077,208923115077724),(1079,20670357549),(1081,20669898793),(1085,33853944816848729199157285),(1087,9003002018649833939091),(1089,38689500498837758402011218),(1091,279801047939936766108719325204),(1092,9076798002144061595846),(1093,73753035317191151713132653),(1100,576520132105732128),(1103,3911115109377417396240),(1107,119310501748822),(1111,119310501748820),(1117,10478187500625012621324),(1119,9003002020299303198868),(1126,4160929812),(1128,208915799965755),(1129,175925820260384),(1131,576494839580041241),(1138,106390194929469434022330395),(1142,9224218816401005355167),(1143,169327810912276),(1147,172631513325594),(1150,468429893160960036),(1151,553999935549767716),(1153,93695551441260199662452740),(1155,208915799957589),(1156,9003096604688644874436),(1157,132503030800542),(1158,3121463),(1159,12618036868861838139465),(1162,92366024007753),(1164,8560320698775009304709),(1167,97318457319579),(1173,7583785005),(1174,170431215026217),(1176,8892375604549394178212),(1178,62129319518244),(1184,10330613570576129957913),(1185,117108861280405),(1192,886400735277397600363541504038),(1194,38689795678274732484591664),(1195,886458764233252442975060344870),(1199,3800475185030400983044),(1200,1966209),(1203,396334361072533512),(1207,144128933447761928),(1209,4103511359879034376755540657262827694165557272),(1212,414379549934632980),(1213,92369782481033),(1218,38689980096168726585073734),(1225,20670226451),(1226,20804255782),(1227,9003096601389707141321),(1230,103367511405016791560798230),(1233,9076793500193768792262),(1235,20804255766),(1236,9076798002144061104275),(1241,70376932155421),(1245,1080989266169692197),(1247,1153056760712224958),(1252,767588112586946646435689562230),(1256,175930451304495),(1259,175929444253737),(1260,8449410519962276364451),(1261,1523775),(1266,11400664348888247476244),(1267,3959603220),(1269,175929444540433),(1274,74659729681894429093560452),(1282,175928370511901),(1287,109953914445833),(1289,1441222253462544425),(1290,1441222253462413337),(1291,216059739389973),(1292,1837529677976879150),(1293,1441222256012804125),(1294,10330573020586223763473),(1305,1441222252254404625),(1310,11807330407834039312415),(1314,576510785988763716),(1318,943342954769967045938242035780),(1319,131402915176610),(1321,3121188),(1326,1022435876964696212),(1330,1058448727910678691),(1334,8449599696438547390597),(1335,8449599696438547464345),(1342,175930451173407),(1344,73752334255334215747051668),(1352,1391679362986426450),(1353,15385134061506068127763),(1354,2629652),(1355,604186074354943536047022768328),(1356,9003096604688644874404),(1357,14020034452260276019230),(1359,103367511432038939215175750),(1361,812122821726039217393512292360),(1362,3416100),(1365,208915800137835),(1376,1441222256012632081),(1377,96718788413088096477347888),(1381,208915800006747),(1391,175928370397209),(1392,208915800088621),(1404,8032705751522923705994622194294816),(1405,7969822189595405746312),(1406,208915800088677),(1408,84628386370159656816549908),(1411,125905424130194),(1414,1788098379876810756),(1433,106390194929469984315351057),(1434,3911142141423495249950),(1437,1711438232849850413),(1438,1112518865903722660),(1439,111225898279995991998603281),(1441,14160674900),(1443,3416084),(1445,463918595274252313),(1449,1711429988056309852),(1453,3547172),(1460,71335183677956398759051412),(1462,8744815141316914987162),(1463,130307497607212),(1473,1711438233923756109),(1479,1058449279075770522),(1485,17247895648),(1504,8449599696438547783828),(1505,747653619948109896),(1507,70371965698080),(1513,1053968221517553861),(1523,102816351010948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2484971 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x109423884970b49 0xd84412865b0abe 0xd643fd408996de 0x1692048c8250d42) (w 0x103404888af02ce 0x15c40ed8b6f06c2 0x20942be865b0bf6 0x1a4a048c05101ce)) (q (w 0x2f042b584f109d6 0xd8423886190732 0x24432d85fb0ace 0x7c01280890c9e) (w 0x76c2b98227040e 0x15f42fd8b6f0ae2 0x144073865b104a 0x25ec41780fe803f))) (q (q (w 0x24423883991782 0x15ac2f1805f077a 0x2dbc00f81cd0a36 0x13241b08573044e) (w 0x15c432d85fb0ace 0x14407388250afa 0x10343db80ac803f 0x1efc406408983a2)) (q (w 0x81435080c3022e 0x2a0424b805f0ff6 0x3bc3fe8089084a 0x19dc3a2865903a2) (w 0x15c400f83a10806 0xd8426485670bf6 0x14441280e70afa 0x2fc41d401f8cb6)))) (q (q (q (w 0x2b2c0994051819a 0x31410e40899706 0x13d424e83df0bf2 0xb6c2d840918c6e) (w 0x194c20c87de8137 0x2b606388d08153 0x43c4438b6f0f01 0x20542018653004e)) (q (w 0xdd400c40c7801a 0x11e35180468033 0x79c13f83ad07b1 0x2b2064c5cd0576) (w 0x5740b8880d08fe 0x275c1a18aab0192 0x1cac3bd87570fe2 0xb8c39b88390d86))) (q (q (w 0x7c02387fd1286 0x1a8c40f83590cb6 0x3440a86830586 0xf72056c0b7004e) (w 0x6441c383890696 0x28741ba819d0196 0x11642d081150222 0x205c407837d0072)) (q (w 0x207c408801f0392 0x20540818057096e 0x1bb44128027001a 0x1cdc36187390ee2) (w 0x203c1ef826c8193 0x6bc5808821103e 0x1bb43ab80c90342 0x9c17187391072))))) (q (q (q (q (w 0x6fc0568825016e 0x32e00688151286 0x20e4064875715bd 0x20340ae82b711de) (w 0x2b405b80270196 0x3440a8943037e 0x6bc14c855a8193 0x207c02b86a50342)) (q (w 0x40c4a180c90cb6 0x2dc013800d102a 0x227a064c0ad104a 0x1fc40bf8b8302da) (w 0xacc33786710dfa 0x1ce441c88d70582 0xba4352858f0de2 0x40c40f878900ae))) (q (q (w 0xa0405540cb804e 0x16642a480e30056 0x203418e880f0cf2 0x1b9c08b80411282) (w 0x71c25283df0eaa 0x9c08186a50622 0x209406487fd0196 0x205a015c0b7015a)) (q (w 0x2d0c2ef40ab9696 0x25bc22c80e5102e 0x724407803912ce 0x1ff40ca80cb0056) (w 0x3440a88250192 0xae05680b7004e 0x1b9c0d0810d004d 0x71c3aa804115be)))) (q (q (q (w 0x172409a817e815b 0x84c37a8acb0dfa 0x16436987f70e72 0x28cc15980ad0a86) (w 0x71c3aa873f15be 0x6843528027003a 0x9c54a842c80b3 0x222064c825015b)) (q (w 0x37657e808994fa 0xa3410280e3903e 0x1fc456f8a33055e 0x39e35280270eae) (w 0xb3c073883905c5 0x26c0058069007a 0x1643fe831702ba 0xa64406800d102a))) (q (q (w 0xf601381a10d4a 0x203c0ed85710f11 0x1ba441c8b0105d2 0x684013800d102a) (w 0x203c2fc80e280b3 0xb8c39c86ed1602 0x1643ab87f11466 0xa6405680c9007a)) (q (w 0x3440a86a50342 0x2aa01ec02b004e 0x7e402cc37f0eb2 0x15c40f81c9101e) (w 0x2b633c8103104a 0x8ec0c681e70361 0x1cdc01c80c70d86 0x113423882e3101e)))))) (q (q (q (q (q (w 0x196c00f841f084a 0xb0c3fe881f096e 0xf405680470d06 0xac013800d102a) (w 0x7bc310403d901a 0x31e33c83170362 0x1a8c06381e7074d 0x12dc05687c50586)) (q (w 0xac013800d102a 0xf406187fd101a 0x1a9419b8026815b 0x21641d140c78342) (w 0x2092064c3050792 0x2641ac80c9059e 0x57c48f88ed0376 0xa400580690632))) (q (q (w 0xc5c0ae81ef0136 0x205408187c5018e 0x19e40158027001a 0xf406187fd101a) (w 0x2d6a014c0ad0d4a 0x1a2c16187f71376 0x16fc5b7831b1132 0x2f1a04dc027044e)) (q (w 0xa2414582af03b6 0x9a400580690136 0x1a9418b815d106a 0x12ec1d184970342) (w 0x26e00688150966 0x1a940d08029066e 0xf406187fd015a 0x7da014c027101a)))) (q (q (q (w 0x9c3fb875d0e76 0xc7c020403d8d4a 0xd6418140418052 0x1d543a4883305c6) (w 0x2b2c33980270ea6 0xf446884a3106e 0x10601480410d4a 0xecc256848311ed)) (q (w 0x1d243f888d1106e 0x1b5c39888390f32 0x104339800d03ee 0x9c5098a151466) (w 0x283c4b340ad8052 0x125c20f844d08e2 0x20540618195022e 0xa40158027001a))) (q (q (w 0x2a421240c98082 0x1e242df80a98cb6 0x2154170883703b6 0x12dc3aa841f1066) (w 0x205406487fd015a 0xa40158027001a 0xf7c05440ad8082 0x12dc20f89610f12)) (q (w 0x21cc06181db0ffa 0x3440a82e305c2 0x2b4020802b004e 0x207c05e85a08153) (w 0x11944b0837d00ae 0x2054081841f08e2 0xa40158027001a 0x1cc442480ad0082))))) (q (q (q (q (w 0x1bc40b40c98152 0x1a7c23284e912c2 0xe8c25b87fd015a 0x10406484af096a) (w 0x4ba037c00d102a 0x175400f831d0066 0x258402b80cb137e 0x21ec39b86c30d3e)) (q (w 0x2b4351814b0262 0x40c25a83a30b4e 0x6540a783b7095e 0x10425b87fd0186) (w 0x125c34487390dfa 0x2a441c87f10192 0x1a4401380290ce6 0x3440a802b00de))) (q (q (w 0x203c02c85f68053 0x2ac0fc402b8392 0xac5e98675108e 0xae40f81c9101e) (w 0x40c34f896100ae 0xa4013800d102a 0x15c354802a8067 0x9c00688150206)) (q (w 0x7542c9402b8052 0x10622e85910a6e 0x1bac38c81db0061 0xdf402084890032) (w 0x89c0818067102e 0x7c32d88250586 0x207c1b0880f0072 0x66013800d102a)))) (q (q (q (w 0x14ac406831f0175 0x12dc00c8bd30806 0x1a0c023881f0ffa 0x9c0068815104a) (w 0x6601580330052 0x20e42e187f10111 0xbf4432852f0eaa 0x1a940f68029068a)) (q (w 0x207c015c0270032 0x40c0dd807b0067 0xd6401340418032 0x205a023c0190d4a) (w 0xdfc5a5803508d6 0xcdc4b38091016e 0x209440784610072 0x1a9401382270206))) (q (q (w 0xd9c32d80190342 0x2f4c25986770806 0x3440a8361008e 0x40c0db80410052) (w 0x1e6c40640358032 0xcdc24e82690426 0x175c2fa86250b7a 0x6843528027104a)) (q (w 0x11c28886750032 0x40c0dd8099012e 0x1ec01980350032 0xce00c81030376) (w 0x7b42c782c10055 0xc2a015c019004e 0x6201ac31704d2 0x128c2ea4039818e))))))) (q (q (q (q (q (q (w 0xf456588d1106e 0x169c01c8035101a 0xac40f8bd3008e 0x5ec0be81770172) (w 0x205408181b70066 0x643528029001a 0x11c18f81a88057 0xce0a48019004e)) (q (w 0x26c18c80d90015 0xcc406831702ba 0xac00c800d102a 0x203c1b080ca8057) (w 0x1b9c2168941104a 0x1ff406181c70eaa 0xa400c80390056 0x66013800d102a))) (q (q (w 0x2b0a013c9d107e1 0x241c0cc8aab1536 0x2014c6a314fa 0xb8436e870f002e) (w 0x1d7439d85dd05c6 0xa5c2d740018032 0x7040e28950802f 0xce01b82f68057)) (q (w 0x4aa01ac01d0b59 0xde00e873b0e8e 0x85c3fb875d0645 0x20e40ac4039888e) (w 0x54a01ec6a30d8a 0x5aa020c2311256 0x20dc17a84830b96 0xc7c339841d11ee)))) (q (q (q (w 0x1d2442486a3003a 0xb8441c87f10e62 0x1fc0948700808f 0x11f413f8bc7064e) (w 0x1cdc3958019057e 0x20e43ab89d10fe2 0x23da02bc6a305c2 0x1d2402082f5014e)) (q (w 0x19cc18f801d1092 0x1d343a082f48083 0x67c19f8a3d02ca 0xc7c33980410ea6) (w 0x1063518019003a 0x191417a83bf05c5 0x1d4c3aa88491066 0x6400e81e108fa))) (q (q (w 0x1cbc4b940598d46 0x17cc067881480cf 0x622037c497095e 0x80c16a407f8be2) (w 0x2461ef82728113 0x41204bc5991261 0x127424040998166 0x29e16c86128137)) (q (w 0x7a2054c65b04b5 0x19f438640ab8cf6 0x2e60fe82ea815b 0xe1205dc6a51099) (w 0x199407a40c388ee 0x32620287ee818f 0xf02004c49d0011 0x101411c40cb8cb6))))) (q (q (q (q (w 0x38e22a838c81b3 0xc1a073c6a302b1 0x4ec3fe40e98d4a 0x3d609e87fc81df) (w 0x1ff207fc1370ff9 0x5443fe41058272 0x43609f87fc820f 0x1ff2087c4bb0ff9)) (q (w 0x3543fe406b80d6 0x4460d687fc81ab 0x1ff2070c0e10ff9 0x1a43fe40db81b6) (w 0x44e0aa87fc80d3 0x1ff2032c0650ff9 0x12c43fe4115834e 0x4ae25c87fc8253))) (q (q (w 0x1ff2097c15b0ff9 0x55c3fe413182be 0x4d60a481448267 0x1b209bc149028d) (w 0x52425f406d8292 0x4ee0a481b88273 0x1d4209ec1490571 0x3fc0c5413f8636)) (q (w 0x51e2698078828b 0x52634982ad0d2d 0xa8a0a5c4c30d2d 0x3bc411414f87ee) (w 0x54e26d869282a3 0x994053810d0625 0xed420f4155841a 0x23445f41578862)))) (q (q (q (w 0x56e25788be82b3 0x1a3a0aec32d0441 0x10820afc1df0aba 0x5962398431076a) (w 0x1c1a0b6c46f0701 0x19dc04941718a2e 0x205c22987fa8127 0x24c3c183a282e7)) (q (w 0x13cc2b441798d52 0x1eec4ab417b8356 0x30c407417d8e7e 0x12144068451065a) (w 0x16fc24b857f00de 0xfdc094848b0d52 0x207a037c4af102a 0x1ebc0b940138026))) (q (q (w 0x17f41e7844d09fe 0x4a424586a90c2e 0x12bc40a83f70852 0x5cc037869882e7) (w 0x1822037c48b0d52 0x21743f88445089a 0x233439c883901ca 0x1a5c18e80cf0d8a)) (q (w 0x125c03788170cd2 0x123c24586a90b7e 0x12bc40a8129091a 0x1bc0de801280df) (w 0x134433486928027 0x188c278862480df 0x168c10841738026 0xeec1a0828c82ff)))))) (q (q (q (q (q (w 0xdf2031c063078a 0x4c2037c50f00de 0xc6c18483a3011a 0x2cc14682830fc6) (w 0x38432b864303fe 0x17d42de40e180d2 0x11b426984428313 0x65603280788323)) (q (w 0x65e10680ff061d 0x65a0cec67903dd 0x5520cbc679065e 0x1c0c3aa415585b2) (w 0x1d240b5419f93ae 0x279c08b87310936 0x1042e580d105c6 0x19cc0cf804702c6))) (q (q (w 0x10618f86a30032 0xf1c03182650015 0x4cc08680ef097a 0x48a031c06502c2) (w 0x134c06141638bd2 0x5ae16587850187 0x50450282bd0e59 0x5820d0c7570fe2)) (q (w 0x6560cb819d032a 0x20320d3c67902a9 0x643fd41a9841a 0x1de03b80c28357) (w 0x17d426984eb027d 0x65c0ce80788187 0x241c21a413f841a 0x65e170899315fa)))) (q (q (q (w 0x207a0cec1b30d65 0x4d424a403b8076 0x12bc201815b0816 0x2b0406e41358cee) (w 0x219441c87570fe2 0x207c01d88070d4a 0x56e088813e81bb 0x1b6c05280a304b9)) (q (w 0x1cec51e89eb05c6 0x1fac3fb87490eba 0x743528673106e 0x6b60fa81e5014b) (w 0x860ad8021027d 0x2aa0cac15b0329 0x13d41f240ab8ad6 0x6c6472814c835f))) (q (q (w 0x264c0d9c21b004d 0x1cec3ae86a5005e 0x1fcc3bd83d70fee 0x6de2e388150aca) (w 0x86c0c980f10301 0x2bf4396875f1536 0x1a941a4819908f6 0x3c616282b50b8e)) (q (w 0x2c255804304a1 0x1f6c04f82090432 0x9c17187110436 0x1fdc424875d0e76) (w 0xad416280f10fd6 0x181c11387d7055e 0xbc0f281db003a 0xe0c40f86a50b8e))))) (q (q (q (q (w 0x9e01d81a707a2 0x9c052c0a51019 0xbc0f281f5081a 0x207c01d86a50b8e) (w 0x10c44158194804f 0x1a41b140f1841a 0x27ac0d9809f0016 0x125c5a987f70eba)) (q (w 0x203c23a804f01e2 0xbc0ed80dd034e 0x207c01d86a50b8e 0x7d420680a50862) (w 0x1a942e3802f03ca 0x207c01d81b7004e 0x1f1a013c7fb01ba 0x12945a987f70d4a))) (q (q (w 0x207c01d80270b8e 0x264c0d982e0804f 0x1fdc3ae873b13d6 0x2962e386a50aca) (w 0x6942b5832f02a5 0x3c4087808d0746 0x11a0a9c5670cf2 0x1140a9880d035a)) (q (w 0x2054355880f08ea 0x1162e38607014a 0x12945a987c70fed 0xec2e386a5008a) (w 0x9c2ba858101ba 0x1a2a013c7fb103e 0x142447e4045949a 0x1142e185cf0dca)))) (q (q (q (w 0xd3420b83fb148a 0x11624f86a508b6 0xa9444c844f15f1 0x1ac419286e30326) (w 0x264c4ca821b0d6e 0x212439d87ab0412 0x1fac3fb87f504a2 0x1a2c0ed81f503ca)) (q (w 0x127c00e86a5005e 0x154414a85ee814b 0x209440b837706f6 0x8b20a9c80f003a) (w 0xc9427341818666 0x54c2278181067e 0x1eac3ab87cd1586 0x18cc3b288490f72))) (q (q (w 0x1ce441c839b0ebe 0x2b2c343847b0e62 0x127c00e86a5032e 0x1b8c10482a4832f) (w 0x149c35b8251029e 0x264c17281db03ca 0x212439d86c105c2 0x65c3f587f70fe2)) (q (w 0x167c05285c30b9e 0x2cc022880f009e 0x127c00e87fb104a 0x13c1508218808b) (w 0x8244d38251064a 0x1c4c37182a501ee 0x149400186b7029e 0x264c17281db03ca)))))))) (q (q (q (q (q (q (q (w 0x1b043d98a7d05c2 0x1fc4424875d0e76 0x1a9434587eb0fee 0x15cc24f801d044e) (w 0x116c10a858a8007 0x1b843ba8883054a 0x1a1c23d883b0c6a 0x21743f8814f1596)) (q (w 0x20e406880c11092 0xb8417387310e72 0x170c2e785210a46 0x1a9424f80450006) (w 0x89c3fd88250166 0x186c01f4003803a 0xa34128815b027e 0x2c034804301c2))) (q (q (w 0xc7c40681a7041a 0x1f6c0508209134e 0x209405986db013e 0x132a01fc01d0ff6) (w 0x115405d814d090e 0x2ccc1e980810f3a 0x286c05f823f0436 0xb8c01f819b10a6)) (q (w 0x1cec37f87ab14fa 0x1fdc3fa88490eba 0x89c352868b0fd6 0x1160f281f503b6) (w 0x27c00580e10329 0x203410d81a7041a 0x10c424b883708f6 0xfc17140a1894a)))) (q (q (q (w 0x1fac3fb88490e76 0x209435284a50142 0x7940fa81db0ff6 0x2ec21584628143) (w 0x1af40458af90f2a 0x2fc14d823f0436 0x8240cd88531436 0xb8c052c251007e)) (q (w 0x1cec3d5804f0b3e 0x1fd440788490eba 0x1a2c02287eb0fee 0x76c0fa81e50142) (w 0x209405986a5005e 0x1f2017c2270ff6 0x1ec599813f089a 0x2b0c0c0833f0e5a))) (q (q (w 0xd143aa873f0f4e 0x1d7c00e88fd154a 0x1a9434386331596 0x27c034800a80fb) (w 0x1f40ed86e5051a 0x16fc21881a7041a 0x203456585cf0b86 0x2ea03ec6a511a2)) (q (w 0x2ccc1e984550996 0x29f45618a1b0e5a 0x1ae43cf87550f4e 0x14207bc6a51596) (w 0x3dc5a38aa503ca 0x170c3528acb00fa 0x2040d8407d8b9e 0x14411f83d301ef))))) (q (q (q (q (w 0xfc0cd81411436 0xb8c0ed81f503ca 0x1cec37f87ab05c2 0x1fdc3fa88490eba) (w 0x2cc352807d0fd6 0x170c11387fb104a 0x1efa03ec02f0b9e 0x203409f820d01c2)) (q (w 0xcfc396831f00f6 0x1d5439f8ac30302 0x3863af86a5044e 0xb8c28f8a930dc9) (w 0x170c00e8833154a 0x23c170414d8b9e 0x3843f587f70e76 0x12643408777029a))) (q (q (w 0x74412807d094a 0x1f601785cf0b86 0x189432a83ed027d 0xe8c2fa82690b7a) (w 0x11d4078810f011a 0x33400a88ba811b 0x23fc39c83550dfa 0x3cc0a9401585c2)) (q (w 0x1cfc3dd8ac30536 0x1441048b470eaa 0x76c0f286e504a2 0x1f34046819b002a) (w 0xe6c33686330eca 0x2b2c343847b101a 0x205405986a511a2 0x13c2e785c30b7e)))) (q (q (q (w 0x56412880f0b3e 0x14411f808b01ed 0xfc0cd81411436 0xb8c0ed81f503ca) (w 0x1cec37f87ab05c2 0x1fdc3fa88490eba 0x1fec35280150fd6 0xbc2e785c3044e)) (q (w 0x56001881500fa 0xb8c47b80a30dc9 0xfe419874b05c2 0x1cfc5618181067d) (w 0x203418f803f0eaa 0x126434080f10ebe 0x11d400a8497094a 0x170c2e7807d101e))) (q (q (w 0x743fd86a5005e 0x294a00ac003102a 0xbe352868b008a 0x20cc3f88afd01c1) (w 0x126405082e11072 0x1a9401784a3094a 0x292017c01d104a 0xb8c0ed81f503ca)) (q (w 0x1d7439d87ab05c2 0x1fac3fb87f51092 0x209405986a50d16 0x1fec407804f044e) (w 0x59c1a2852e807f 0x203c23a803f0142 0x15cc3fd86a5005e 0x130c05d80e0805f)))))) (q (q (q (q (q (w 0x15dc2b384f50d3a 0xfe33c86a51596 0x234252883d1175 0x20433c803f101e) (w 0xc7c396880d0116 0x1bdc0c0833f063a 0x2b2c3be875f1586 0x1eac3ab87f114fa)) (q (w 0x20e441988490dfa 0x148c17087310e72 0xbc2df85c30b9e 0xc40a80150ae6) (w 0x1a9411387fb003a 0x1f82001c8250166 0x9c00140158d4a 0x6406e803b103e))) (q (q (w 0x9e23782fa8007 0xbe088811500f1 0x65409880690f7d 0x354005403f821a) (w 0xb6c0a8404581b6 0x1a4a03ec00b00a3 0xa342dc885f09b2 0x19a403481ff0516)) (q (w 0x69c022803e8103 0x126457e87ac807f 0x20a43ab87f10946 0x22e352886f1072) (w 0xc4c19685bb04e1 0x19e40778659061e 0xec045881e811b 0x31c48140038006)))) (q (q (q (w 0xe640b683928077 0x265410589a68117 0x13942b5851a811f 0x1d403640a18ace) (w 0x1d6079884e80db 0xe8c005867b014d 0x1ac03480ef021a 0x114051c161025e)) (q (w 0x147400140a582aa 0x4b43028178814f 0xc2b384c9093a 0x4b4062851a8177) (w 0x12741ef84f5043a 0xc2b384c90cb6 0x36e1da80f081ab 0x1c8423a89090c31))) (q (q (w 0xc24e865b06c2 0x38632d800281bb 0xa078c59d0005 0x166c00140f786c2) (w 0x4be1ef80028223 0xa098c5110005 0x1524001414d8a26 0x54e2a0800282a3)) (q (w 0xa0aac53f0005 0x14ec001416186d6 0x5b61b3800282cf 0xd5a0c0c5d90005) (w 0xd940014195814e 0x6962cc8002832f 0xa0d6c53d0005 0x151400141b183f6))))) (q (q (q (q (w 0x6de2ed80028367 0xa0dcc6a70005 0x246400141bb8d8e 0x73e3ef8002838f) (w 0x17520e8c7150005 0x265c00141d7814e 0x7a659e800283cb 0xa0f6cb690005)) (q (w 0x27d400141ef8f2e 0x7de3d2800283eb 0xa0fcc0a71785 0x106c00141fb97a6) (w 0x80e11e800283ff 0xa105c69b0005 0x138c00142118ac2 0x3260648002842f))) (q (q (w 0xa10cca6d0005 0x2a64001421b94de 0x88654b8002843b 0xa116c4dd0005) (w 0x104c00140318062 0x26604c8002846f 0xa100c0a70401 0x224001423996de)) (q (w 0x8ee2cb80028113 0xa11ec9d90005 0x17e4001423f893a 0x9565e080028497) (w 0xa12bc5d10005 0x154c001425b8ae2 0x9b62ca800284bb 0xa138c4c90005)))) (q (q (q (w 0x1804001427385e2 0x9de2b1800284eb 0xa13cc6f90005 0x10f4001427d9212) (w 0xa06194800284ff 0xa141c65f0005 0x29c35640098012 0x26e04d80028517)) (q (w 0xa0c3c1870005 0x2104001428f8772 0xa5658380028523 0xa14bc5ff0005) (w 0x186400142998abe 0x7f60fe8002853b 0xa05cc0b90005 0x184001429f8716))) (q (q (w 0xa86315800280c3 0x8ba048c0910005 0x1e4c001422f814e 0x6f60de80028547) (w 0xa155c78d0005 0xffc0014205840a 0x2a60548002855b 0xa15ac5190005)) (q (w 0x32c001404d809a 0x36606c80028197 0xa03fc07f0005 0x7c00140ed81da) (w 0x60538000803f 0xa0e4c1c90005 0x4b4001407180e2 0x25e04b8002825b))))))) (q (q (q (q (q (q (w 0xa020c0a70081 0x18e400140a782fe 0xe445800282ff 0xae603c84d30d39) (w 0x7ea15dc67d0521 0xc607081b30062 0x6cc2d9816d0bc5 0x9dc13880e104e6)) (q (w 0xc411c815e84e7 0x195c32786f30192 0x10c40b283b502ea 0x326239827101c2) (w 0x57e0e781b70745 0x19d42b580b10141 0x38411c815503f6 0xdf2050c2ab04e2))) (q (q (w 0x1aa405d81790e16 0x2092058c271025a 0xb6c04640bb8222 0x2600483a2811b) (w 0x22088c1c90161 0x384138823f025a 0x2c06b82988013 0x2840fe82050806)) (q (w 0x6ac23a825d04b6 0x1454527850e8143 0x2f9c308415584e2 0x133c25784fa8583) (w 0xa5c12580d4858b 0x2b400540d581c2 0x71c15585ed0062 0x92e070827104ee)))) (q (q (q (w 0x1cc0bb83f309f1 0x133c2578135092a 0xc406484030cee 0xaac14b824b053e) (w 0x9c403f8277038e 0x6ac239856701c2 0x1ce11f80b08063 0x2a058c47301b5)) (q (w 0x100c05682bb0406 0x18419a40ad81c2 0x8a43eb81a70b7e 0x203c00f83d10586) (w 0x19e412580a1100e 0x20942b380e104e2 0x1fdc41b40db81aa 0x89c13b80030002))) (q (q (w 0x1a84070840d04e2 0x20cc04782e28003 0x7ac3a987551092 0x11c000880708be) (w 0x36c40681e3063e 0x40c20680d5104a 0x8a405840018356 0x5840ed80c88007)) (q (w 0x20341148157008e 0x201c03988250006 0x423980310142 0x5b409c40018356) (w 0x180c160837c8007 0x6ac070807f038e 0x1a72018c2710a1e 0x2b40ae847504a6))))) (q (q (q (q (w 0xc400484030576 0x13d411f850f0a36 0x159c0d580e104e2 0x6c419a40098cf2) (w 0x9dc0e3803104e6 0x19e42b380e104e2 0xe8c0b385bc8063 0x26a421184d5030e)) (q (w 0x5c413782dd01ae 0xdf423484010c22 0x4b4287851b0126 0x38413884f5047e) (w 0x201a023c5670356 0x4004803106a2 0x734012820680e7 0x146c03f825b01ba))) (q (q (w 0x9c427a823f008e 0x2092012c5670356 0x1cc40680251256 0x8a402b40258002) (w 0x201c023c5cd03ce 0x40048031104a 0xc611f81108013 0x2039c21f04e9)) (q (w 0xc4412800904f6 0x1542494001804a 0x864070842101d6 0x7441e1828c8013) (w 0xc62e68564804b 0x1562b3856d00e5 0x1a72039c7630329 0x8ea03fc5670126)))) (q (q (q (w 0x1a7403f863d0302 0x8fc28d407f8ace 0x23e2b3827109ea 0x95a050c2790979) (w 0x1efc09f40ad834e 0x1244099806900ca 0x28610680a30142 0xea420e81c50515)) (q (w 0x2dc06880a1101a 0x128422583fb005e 0xaac40b83f7089e 0x127c1138055014e) (w 0x205400687fb0d4a 0x1fa051c25d0002 0x7540ae830b0306 0x69c10684f5011e))) (q (q (w 0x52c54f407f815a 0x1c0c0cf878f063a 0x113c03f88250d56 0x2b40aa881706e6) (w 0x159c0008815034e 0x19e4403825d003a 0x20940d7881680ff 0x205413882290942)) (q (w 0xe440640ad8002 0x28c40380ad00fe 0x1fe3528001102a 0xdcc4ca842f153d) (w 0x13d4047850f0412 0x28e00e856704e2 0x27ac0f08a170d9d 0x112c0298a7d0b4a)))))) (q (q (q (q (q (w 0x24a056c6a5093e 0x2094051863d03ca 0x974138844f015a 0x19143c7873f0eaa) (w 0x28e00088150d4a 0x824403803501d1 0x28c40b81f9014e 0xe0c03f86450eaa)) (q (w 0x205400687fb0d4a 0x704118407f8002 0x10743f5828b1092 0xbc050880d09c2) (w 0x89c13b80550556 0x343fd86a5093e 0x28e00e8001102a 0x94144806b0189))) (q (q (w 0x4bc04781d50c16 0x83400084f5047e 0x286430740a7834e 0x1f5c3e886bf0b82) (w 0x83c38182c30892 0x1a9424f858707a2 0x1382062c45b003a 0x8244068231121a)) (q (w 0x314412808f014e 0xfec00e80a3100e 0x112c06880cf016e 0x127c03f880f08b6) (w 0x28e00088150d4a 0x23c371881b0a1d 0x209436984f5047e 0x29f402980ad1666)))) (q (q (q (w 0x19143aa873f0f4e 0x203c22d83fb0146 0x127c138801d00fe 0x440a800d0ace) (w 0x179c15c407f8d4a 0x13d4354806e811f 0x24a037c56704e2 0x9c427a86a9051e)) (q (w 0x92037c06f0c7a 0x26c0bc4025825e 0x1aa403783e9046e 0x13ea037c4f5047e) (w 0x9b204dc4cf0252 0x17342f1805703b6 0x1fe432b8641027e 0x2094020880d021a))) (q (q (w 0xfac1d0839d00de 0x133c30a812909f2 0x205400687fb08ee 0x209401e807f0002) (w 0x440a807f00de 0xfe106803e8147 0x14c1a180c700cd 0x1d5439f87d10ae6)) (q (w 0xafc2f186450442 0x101c40b803f0b9a 0x203408687f90c82 0x258441282710082) (w 0x205400687fb00de 0x133c1d0839d0002 0x1fc09480a3101e 0x440a8825007a))))) (q (q (q (q (w 0x2aa01fc07f00de 0x1ec0a340678472 0x201c380869d00aa 0x14c1a1831d064e) (w 0x1d540f8805903ce 0x173415f864500ae 0x342b3856b00ce 0x203433c803f12c2)) (q (w 0x209400088150082 0x292033c07f00de 0x23c59f40a3841a 0x201c380805500f6) (w 0x14c1a1831d064e 0x1f440f8805903ce 0xafc32280570eaa 0xe8c09580a30b9a))) (q (q (w 0x104406867900ce 0x1bc4b088250ace 0x343fd8615007e 0xf403f8001102a) (w 0x1bc4128001102a 0x8140a8400180fe 0x1b644ce400d832e 0x65c10281b2807f)) (q (w 0x16620a82e280ab 0x112a01cc6a50071 0x19e352849f019e 0x57a037c1310745) (w 0x9f414e407f8546 0x3dc23a84310422 0x21ca047c1a501c2 0x40f382130466)))) (q (q (q (w 0x3dc0d280ca814b 0x4c403f40a788ea 0x2cec03982ec80ff 0x209405d802480e7) (w 0x7f40a940258556 0x7ec0a840ab829a 0x122c00140ad837a 0x19a41fa88050846)) (q (w 0x3160d881868007 0x11b4220864f0b55 0x2a7a064c4d10cd2 0x32440b403f807e) (w 0x21744968411063a 0x1b1439887391092 0x32600080cf0952 0x13ec3b089a30981))) (q (q (w 0x1d64268866908da 0x6dc040807c8197 0x1f610681a70cf2 0x1dca007c00f0001) (w 0x297403040818a72 0x19a4444406182c2 0x17d433a81de81ab 0x564211800b03f6)) (q (w 0x1004234820305a2 0xdfc09780e10cd2 0x36e00081ab014e 0x1f9408d811d0375) (w 0x2b432a815901ea 0x58407681530016 0x2ec11682ab0156 0x209409780e1100e))))))))) (q (q (q (q (q (q (q (q (w 0x12412840dd8356 0xc54130853500f2 0x36407283f9063a 0x2b432a80f90286) (w 0x54c406800b0126 0x2ac0b6816101da 0x24411682ab03c6 0x66c40380bb0166)) (q (w 0x2094070812f01ba 0x12600081ab0d4a 0x5640bf80c50015 0x1004234820305a2) (w 0x23c1bf80e10cd2 0x34a048c0010356 0xb8417181f10a72 0x1d4c3aa86af1066))) (q (q (w 0x26140b787ad0dba 0x643528ae1003a 0xb8a062c6a510ae 0x1abc39d82e10102) (w 0xdd406287eb0fee 0x7405d8091102e 0x10340478807101e 0x400c8049104a)) (q (w 0x25415840818356 0x11fc36688530036 0x2c3407686bd015a 0x33405f81db03c2) (w 0x20e43a082e305c2 0x66c40380bb0342 0x38435280490102 0xb5c09c401b904a)))) (q (q (q (w 0x108c334809102da 0x115440b8b4307ea 0x2ec13f837f101e 0x209400d844d100e) (w 0x40d580e1081a 0x18cc10985548037 0x126000801f0402 0x3e17081dd001d)) (q (w 0x1f0c39d87470e3e 0x7400f840d0092 0x3a024c0190d4a 0x1cec38f8019003a) (w 0x1243f587f71092 0x36c40b8375130a 0x1a9400e801f081a 0x441280a7101e))) (q (q (w 0x11a4001400f8356 0x38420688171686 0x1c241e640038356 0x1a1c33781d70756) (w 0x12940cd86a5002a 0x150c1598140802b 0x131c00a87f70eba 0xc0718375098a)) (q (w 0xdfc407800f0336 0x1a9400f8825014e 0x6c1a881ab0002 0x205c00180da801f) (w 0x29c1bf880f08aa 0x20941a881ab0002 0x4ba007c01b001e 0xb8c0a988390342))))) (q (q (q (q (w 0x209440380bb052a 0x1b414340158d4a 0x50411e82af0446 0x20343aa82d904ca) (w 0x2d1c09781ef03fa 0x541138311022e 0x5fc412856f0d4a 0x10c406f80d7094a)) (q (w 0x4070800f016e 0x44c143400f8356 0xe8c42f826703ee 0xb4426c800b0472) (w 0x3541018159021e 0x2d0c23483f50cd2 0xdfc070840d102e 0x40d582ab04fe))) (q (q (w 0x1d5c3b6822e802b 0x2a6c3bb8ac30ec6 0x15ec3508aab0332 0x1ac200dc00107a2) (w 0x1b3c29c801100ba 0x27ac17182e11546 0x1ee43ae873b0eda 0x1fac3fb87f10d5e)) (q (w 0x744c2881d0036 0x1a842bd882d07a2 0x4622a800106ea 0x6e2e682bf12a9) (w 0x82c00d80030029 0x15ec1e88011102e 0x201c13f837f101e 0x6ac00786a1081a)))) (q (q (q (w 0x2e400540038002 0x56408782d100de 0x19a4101837f0912 0x2d0c15a846907ea) (w 0x6ac070840d102e 0x1fc1d140158002 0xa640ac810f080a 0x103407b88af04aa)) (q (w 0x203a00dc1ab01c2 0x103400a801b0022 0x3c00182270c0e 0x1a84001835103e6) (w 0x20e40734003801e 0x2dc218801185c6 0xe0d5800f0006 0x3b40c381fb14b9))) (q (q (w 0xc070817508e6 0x212c004400f8356 0xc23980e110fe 0x922004c2f90356) (w 0x17d40b9817b048e 0x7b414a81fb10fe 0x2e6c23980bb001e 0x3840ba8825037a)) (q (w 0x12007c1ab0006 0x98c0ce800b0f5e 0x17d42de80c303be 0x12d404983a30262) (w 0x7245cd82f90012 0x6f42398061001e 0xc0708175104a 0xadc0e940058356)))))) (q (q (q (q (q (w 0x3c4038915000a 0xc41281c9101e 0xa2c17040058002 0x4441c80cd017e) (w 0x1f0c2ab400981ce 0x19cc18f81c30412 0x2c432b880d0d1e 0x179c1ba800902ca)) (q (w 0x1d640ef8227102e 0x24c1d185730912 0x7bc055837f101e 0x5fc0df80a903fa) (w 0x14303801d0016 0x5d411c847300c2 0x6ac000800301c2 0xb840158816801f))) (q (q (w 0x1ef400487590af6 0x8a41bf880f1072 0x10140b2829901ce 0xc23980e1001e) (w 0x6ac0008005003a 0x42c19781368013 0x4f41d1800b171e 0x3840b280710406)) (q (w 0x3e0d5800308e6 0x299412182450e65 0x54c0ff81cf03f6 0xc070817508e6) (w 0x107a00ac1ab0ca6 0x5d423981fb00be 0x6e0d5800301c2 0x2bc080818516d9)))) (q (q (q (w 0x5400d8a650482 0x1d6423981d90f5e 0x194c001827f06fe 0x5600081ab0cae) (w 0x4f42db818d02c5 0x7fc02f80431132 0x86c3798497076a 0x11cc14a800f002a)) (q (w 0x1a8c30380e102ea 0x203433c85cd057e 0x9fc1bf87591256 0x14004826b100e) (w 0x3e00081ab0006 0x20e40668b0d06bd 0x125c07380111132 0x27c202887f02ca))) (q (q (w 0x203c2bd882d001e 0x9ac2e6880704fe 0x11cc0708009057e 0x6ac00286a30006) (w 0xcc12640058002 0xc9419385570aaa 0x20cc0be87b90d86 0xb8c10987310e6e)) (q (w 0x1d6440b8375003a 0x20940e4880f06fe 0xab2004c0010006 0x13dc3d7811f0c3e) (w 0x54c25784cf058a 0x38405d8295030e 0x35c0bf856f08e6 0x20940018b9b01be))))) (q (q (q (q (w 0x2dc004400f8356 0x140078915100e 0xc41281c9101e 0x2dc21880110002) (w 0x2054001c1ab000a 0x8c1158250800b 0x6ac00082ab0086 0x4bc0d2800c8013)) (q (w 0x4bc0b582a0801b 0xe02007c1ab0d52 0x11dc3a784f709a2 0x6ac00086a907d2) (w 0x242c00982a08023 0x6ac35480770022 0x8b416f80988023 0xa0c1d140138006))) (q (q (w 0x1200ac20d00d2 0x12a4002401b819e 0x8e2bd8000803f 0x2015c3750001) (w 0xdfc00040338426 0x1262a780008087 0x6aa02ec5590001 0x49c0d5405f824a)) (q (w 0x1b609181aa80c3 0x12037c40f0009 0x304002407181a2 0x13e02781aa80ef) (w 0x6aa03fc4510009 0x11bc0d540818242 0x24622d8004811f 0x1204ac49f0009)))) (q (q (q (w 0x3ec0d54099889e 0x29e2a68000813f 0x6aa054c2150001 0x3f40d540ab8232) (w 0x2be1fb8004815b 0x12058c49b0009 0x143400040b9894e 0x3062858000817f)) (q (w 0x6aa061c3470009 0x105400240c5914e 0x33e4968000819b 0x346002834f0001) (w 0x12069c95f0001 0x27240d540d59366 0x3663b7800081af 0x1206dcafb0355))) (q (q (w 0x279400240dd92f2 0x38600181f481bf 0x6aa071c4a10009 0x6438040e79352) (w 0x4487800481d7 0x3d61fd800481db 0x1207bc0190c61 0x63c00040f99326)) (q (w 0x74c00040fb8032 0x40600c82a481fb 0x6aa081c25f0001 0x112c002410b85a2) (w 0x4461c08000821f 0x2089c5350001 0x89400041198cba 0x47633581aa8237))))))) (q (q (q (q (q (q (w 0x11e208fc4770355 0x1b1400241218006 0x49623681aa8247 0x205ec0bd0001) (w 0x10440024085810a 0x4b649a8000824f 0x12099c0030785 0x124c0d54135846a)) (q (w 0x4e63f38004826f 0x21a025c04b0355 0xff400240878032 0xa60148004827b) (w 0xd20a0c6450009 0x42400240358032 0x6600c80368213 0x6aa01bc03d0009))) (q (q (w 0x4540d5403d8c2a 0x50e0a48000822b 0x1204ec09d0009 0x53c00240418082) (w 0x18e0018062828f 0x20a4c1910355 0x22c000403b8076 0x9c0d540018356)) (q (w 0xc60188004804f 0x6aa022c0450355 0xbc0d5408b82b6 0x8601081aa805f) (w 0x6aa050c0030141 0x16400240a38146 0xe601c800480b3 0x12033c0670009)))) (q (q (q (w 0xc012407380e6 0x9601f80048007 0x160d580c90009 0x35a01fc0cb0355) (w 0x242c0a082510e7e 0x2c05580ad001a 0x101c26a80e7088a 0x7410e80970746)) (q (w 0x10a4062804f0cd2 0x8b405980088157 0x2a40804009825e 0x1b4c36786e30d62) (w 0x1e9c53e80531666 0x740a087550e7e 0x244087807101ea 0x622064c6a5012a))) (q (q (w 0x6f41d182510226 0x39c26c84d51216 0x13c31e863f0cd2 0x32e04b8429018a) (w 0x135430e86170d25 0x2240cb81bd0002 0x942000c04f0cd2 0xa1c08581130102)) (q (w 0x2cc00481330016 0x32409782ab045a 0x19a42148043101e 0xb6c08380b48103) (w 0x203403681a1011a 0x107404f84091072 0x76c155829505c2 0x89c04a86a50156))))) (q (q (q (q (w 0x10a4062804f0cd2 0x203409d80ee8113 0x76c0d6841d0096 0x32c03680b509b2) (w 0x4005809f01ce 0x224321863d0c82 0x1a94040804f018a 0x63348429012a)) (q (w 0x27c48582950239 0x13c062806101b6 0x44c143404b8852 0x8b40598133049e) (w 0x203c064812f0556 0x1b7a025c4290096 0x1cfc148865913b6 0x6f40a0840709aa))) (q (q (w 0x19a400e8153025e 0x24c21480c5029a 0x2740324061812e 0x2b414d80790e7e) (w 0xe8c26a844501ca 0x82408982870312 0x4bc05981b90bca 0x314027814d0cd2)) (q (w 0x1960d880970852 0xab4128802f01ad 0xbc01340818362 0x13c04082cd1216) (w 0x682013c429018a 0x1cfc01381231072 0x18432080650282 0x1a9400e80970126)))) (q (q (q (w 0x12c00081b1044e 0xa2c106858c804f 0x2cc00180710036 0x244064810f01ea) (w 0x40df8027101e 0x209404a86a50096 0x621480bb044e 0x8b433785d30f59)) (q (w 0xd1456586870d16 0x1d5441c80cd0fe2 0x2543528b4705c6 0x4e40d48284804f) (w 0x2cc0dc83450226 0x25409782ab045a 0xa043df404b809e 0x203408683150caa))) (q (q (w 0x44c08d82310552 0x2a414d40618412 0x64c0c586b101ca 0xbc08284d7063a) (w 0xb34485833d0686 0xe8c0308251055e 0x24c027801d043a 0x60c18a402f812e)) (q (w 0x17f4154880d0d3a 0x824089811b0462 0x1cc412c81ca80c3 0x2fc0f080a9062a) (w 0x1aec35880ff0212 0xc7c0d18193101a 0x242c19e8343063a 0x18ec0308251055e)))))) (q (q (q (q (q (w 0x25c049802f0c86 0xbe53e804f003a 0x21743f88073028d 0x76c17087391072) (w 0x1d5439f8053005e 0x1a941c1804b0282 0x1dc00d8071012a 0x205c04c80af004e)) (q (w 0x83409c880c805f 0x8b40598003068a 0x19bc2f74003812a 0x2a43e787d900ba) (w 0x2ccc03a86d7017e 0x1e3c3d38053086e 0xc0a087550f76 0x74407802b103a))) (q (q (w 0x6c03880950d4a 0x2640578825004e 0x64c15883428007 0x1ac435a8a7d00a6) (w 0xbc0a081bf0eaa 0x2bc04c80030096 0x6c03b8001102e 0x2ec01380b700e2)) (q (w 0x82000c8250d4a 0xb6c02c80b70036 0x340eb800b0762 0xe41280950d4a) (w 0xc0a0875501d1 0x2b2c343868b0cde 0x1a94214808f006a 0xe44068033012a)))) (q (q (q (w 0x22c16980628007 0x83400582db027e 0x205a006c045001a 0x2094001800d01c6) (w 0xe1a88039101a 0x48c0a883450199 0xc0d381fd0036 0x203404a86a5034a)) (q (w 0x20941a8812f0072 0x1bc06181d68007 0x1a2c3c586350cde 0xd400c8acb0d0e) (w 0xcc1a880950d4a 0x45410b400d8122 0x4dc02f820500d2 0x10a4081812101ca))) (q (q (w 0x19c05b820d001a 0x203c08c8091021e 0xe440683510006 0x440382f90066) (w 0x604a86a5104a 0x24c1d184d50285 0x2a414540038cd2 0x1c4424899500ee)) (q (w 0x45c20e831f0fd6 0x3604a86a511a2 0x190c16d80550015 0x114050808b0caa) (w 0xaac006880d034e 0x1aea00cc0f1044e 0x29f44e8873b0212 0xc43aa87f713d6))))) (q (q (q (q (w 0xa32010c6a50282 0x13640c0806b10be 0x19a403e81430006 0xe10686790556) (w 0x1eec3ae88550051 0x34409a40278f86 0x3d440b802b130a 0x8c1e880910006)) (q (w 0x64006880f101a 0x254352801d044e 0x8430386ab006e 0x1d401a4003804e) (w 0x7ac14d89eb0052 0x83c3aa873f03ba 0x201c09e812d0066 0x7435280010006))) (q (q (w 0xe00480128003 0x1c2c04d87610745 0x20945cd812509a2 0x17140da4009807a) (w 0x3600e80c10cde 0x4e05c80b1010d 0xa9c0de810d0629 0x1a5c34c864b03d2)) (q (w 0xa4c01d40198cf2 0x8618e832f065a 0xa9c14a80ef0629 0x1a5c34c80190c96) (w 0xcf200cc6790042 0x382013c03b057a 0x6434b80070362 0xc7c4068679000f)))) (q (q (q (w 0x43c0388027063a 0x3b4261800d0026 0x2440b80af00fe 0x4440780bb1736) (w 0x14c3c7873f104a 0xfa006c1410eaa 0x1fc3e98817031a 0x37c33880c30fe2)) (q (w 0x7c06a80cd1072 0x1d54006801b0246 0x203c0218b9b0282 0x34a006c8250022) (w 0x20cc36880f900b6 0x2a440844013803a 0x9459a879d0182 0x1cfc3c780c701da))) (q (q (w 0x2e4058867f0026 0xac03f80af003a 0x54440c886a8027 0x1bc0ed83450186) (w 0x20fc42a82e10212 0x8400340199066 0x1d3418040078cf2 0x94053848702d2)) (q (w 0x1af446987a30106 0x8c401d80a9057a 0x1c4068673063e 0x1e3c3b580ed0986) (w 0x1c400c87550e7e 0xac00980dd01ea 0x2440b80af00fe 0x203c05d8b9b003a)))))))) (q (q (q (q (w 0x132003c8250022 0x52416b83a31216 0x205c09286690e16 0x7c39c885d024e) (w 0x34003801b0246 0x44021880f0006 0x20940008b9b0176 0x4c413481888007)) (q (w 0x28c094812b0746 0x1e01e812f0cf2 0x7ac3a5801705fd 0x21439f80d903ba) (w 0x203433980bd063e 0xac08180f3000e 0x14004881700fe 0x3c021880f0232))) (q (q (w 0x1601988251736 0xc741cb85ab0221 0x33c33c83e9023e 0x20342b98119005a) (w 0x21407e80a51092 0x21cc0f382b70e62 0x20940018807000a 0x2a001c0011736)) (q (w 0xe8c02882a3002a 0x83405181290256 0x1633c803d034e 0x76403c84d30289) (w 0x3940368045029a 0x203c14d804f023e 0x183403d80230092 0xc9c07b80eb01f6)))) (q (w 0x27444138343063a 0x1d5439f87d103b6 0x17340a0880700ae 0x20340028047057e) (w 0xdc351803d0082 0x10006 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h60 h63 h90 h91 h124 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u26 := (R (R (R Z4031 u60 60) u90 90) u124 124)
  have u27 := (R (R (R Z4047 u60 60) u91 91) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u62 := (R (R (R Z4165 u60 60) u124 124) u126 126)
  have u127 := (R (R (R Z4166 u60 60) u63 63) u124 124)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u28 := (R u32 (R u27 (R u26 Z1395 26) 27) 32)
  have u30 := (R u62 (R u32 (R u26 Z1513 26) 32) 62)
  have u58 := (R u62 (R u57 (R u26 Z2953 26) 57) 62)
  have good : Claims4 f s2484971 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3993,(R u1 Z15 1),(R u1 Z15 1)⟩,Z903,(R u121 Z2093 121),(R u127 Z2847 127)⟩,⟨(R u7 Z337 7),Z1107,(R u37 Z2278 37),(R u62 Z3166 62)⟩,⟨(R (R Z545 u67 67) u91 91),(R (R Z1470 u25 25) u30 30),Z2487,Z3469⟩,⟨(R u71 Z745 71),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2659,Z3690⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4158,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z964 u67 67) u91 91),Z2166,Z2906⟩,⟨(R u1 Z389 1),(R u71 Z1165 71),Z2342,(R u62 Z3278 62)⟩,⟨Z592,(R u32 Z1555 32),Z2553,Z3519⟩,⟨(R u32 Z777 32),(R u101 Z1901 101),(R Z2694 u124 124),Z3756⟩⟩,⟨⟨Z179,Z1004,Z2217,(R u121 Z2933 121)⟩,⟨(R u26 Z450 26),(R u32 Z1199 32),(R Z2380 u126 126),Z3333⟩,⟨Z637,(R u32 (R Z1631 u28 28) 32),Z2589,Z3575⟩,⟨(R u1 Z814 1),(R u101 Z1937 101),(R u62 Z2755 62),Z3791⟩⟩,⟨⟨Z284,Z1051,Z2241,(R u57 Z3013 57)⟩,⟨Z484,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z2458,Z3425⟩,⟨Z704,Z1752,Z2632,Z3632⟩,⟨(R u26 Z869 26),Z2049,Z2795,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4014 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,Z917,(R u121 Z2106 121),Z2880⟩,⟨(R u7 Z343 7),Z1126,(R u37 Z2294 37),(R u62 (R (R Z3183 u30 30) u58 58) 62)⟩,⟨Z559,Z1490,(R u57 Z2497 57),Z3477⟩,⟨(R u71 Z751 71),Z1843,(R Z2668 u60 60),Z3713⟩⟩,⟨⟨(R u65 Z71 65),Z971,Z2170,Z2910⟩,⟨(R u65 Z415 65),(R u71 Z1172 71),(R u62 Z2348 62),(R u127 Z3298 127)⟩,⟨Z597,(R u27 Z1564 27),(R Z2562 u58 58),Z3528⟩,⟨Z788,(R u37 Z1907 37),(R u37 Z2703 37),Z3761⟩⟩,⟨⟨Z184,Z1008,Z2221,(R u121 Z2937 121)⟩,⟨Z455,Z1209,(R (R Z2406 u39 39) u63 63),Z3351⟩,⟨Z652,Z1724,Z2593,Z3589⟩,⟨(R u1 Z830 1),Z1957,Z2766,Z3820⟩⟩,⟨⟨Z290,Z1058,Z2253,(R u127 (R u121 Z3037 121) 127)⟩,⟨Z497,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2462,Z3434⟩,⟨(R u7 Z714 7),Z1756,Z2642,Z3652⟩,⟨Z877,Z2054,Z2807,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4132,(R u1 Z38 1),(R u1 Z38 1)⟩,Z924,(R Z2140 u58 58),Z2885⟩,⟨(R u71 Z365 71),(R u7 Z1135 7),(R u101 Z2311 101),(R u127 Z3257 127)⟩,⟨(R Z570 u28 28),Z1497,(R u121 Z2519 121),Z3501⟩,⟨(R u32 Z764 32),Z1866,Z2677,Z3722⟩⟩,⟨⟨Z156,Z982,Z2190,(R u57 Z2921 57)⟩,⟨(R u65 Z427 65),(R u32 Z1184 32),Z2359,Z3319⟩,⟨Z609,(R (R Z1600 u91 91) u96 96),(R Z2567 u58 58),Z3563⟩,⟨Z799,(R u37 Z1911 37),(R u37 Z2719 37),Z3776⟩⟩,⟨⟨(R Z188 u67 67),Z1019,Z2225,(R u121 Z2941 121)⟩,⟨(R u26 Z460 26),Z1221,(R u127 Z2414 127),Z3385⟩,⟨Z681,Z1728,Z2615,Z3613⟩,⟨(R u65 Z845 65),Z2028,(R u62 Z2771 62),Z3827⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1072 u69 69),Z2260,(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u27 Z505 27),(R (R u27 (R Z1362 u25 25) 27) u28 28),Z2475,Z3443⟩,⟨(R u7 Z722 7),(R Z1763 u97 97),Z2646,Z3658⟩,⟨(R u26 Z881 26),(R Z2059 u103 103),(R (R Z2832 u39 39) u63 63),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4150 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z940 u3 3),Z2145,Z2896⟩,⟨(R u71 Z369 71),(R u7 Z1146 7),(R u62 Z2332 62),(R u127 Z3261 127)⟩,⟨Z578,(R (R (R Z1548 u90 90) u96 96) u126 126),(R u121 Z2532 121),Z3510⟩,⟨(R u32 Z772 32),Z1870,Z2685,Z3749⟩⟩,⟨⟨Z161,(R Z995 u28 28),Z2195,(R (R u57 (R Z2929 u25 25) 57) u58 58)⟩,⟨Z441,Z1194,Z2370,Z3324⟩,⟨Z629,(R u32 Z1626 32),Z2584,Z3569⟩,⟨(R Z808 u96 96),(R u101 Z1932 101),(R u101 Z2742 101),Z3784⟩⟩,⟨⟨Z247,Z1023,Z2232,(R u121 Z2945 121)⟩,⟨Z473,(R u121 Z1279 121),(R u127 Z2427 127),Z3395⟩,⟨Z700,(R Z1737 u33 33),Z2620,Z3617⟩,⟨Z859,(R Z2033 u39 39),Z2783,Z3833⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z1097 u30 30),(R Z2270 u124 124),(R u127 (R u121 Z3144 121) 127)⟩,⟨Z520,(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124),Z2483,Z3452⟩,⟨(R u71 Z736 71),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2651,Z3666⟩,⟨Z891,(R u57 Z2070 57),(R u127 Z2837 127),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3994,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z906,(R u121 Z2096 121),(R u127 Z2850 127)⟩,⟨(R u7 Z339 7),Z1123,(R u37 Z2285 37),(R u62 (R Z3179 u58 58) 62)⟩,⟨Z546,(R (R Z1472 u25 25) u30 30),Z2488,Z3470⟩,⟨(R u71 Z746 71),Z1818,Z2660,Z3707⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4159 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z968 u67 67) u91 91),Z2167,Z2907⟩,⟨(R u1 Z392 1),(R u71 Z1167 71),(R u62 Z2343 62),(R u62 (R u32 Z3279 32) 62)⟩,⟨Z594,(R u32 Z1556 32),Z2554,Z3521⟩,⟨(R u32 Z778 32),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z2698 u124 124),Z3757⟩⟩,⟨⟨Z181,Z1005,Z2218,(R u121 Z2934 121)⟩,⟨(R u26 Z452 26),(R u32 Z1200 32),Z2382,Z3335⟩,⟨Z644,(R u32 (R (R Z1632 u28 28) u30 30) 32),Z2590,Z3577⟩,⟨(R u1 Z817 1),(R u101 Z1938 101),(R u62 Z2758 62),Z3792⟩⟩,⟨⟨Z285,Z1053,(R Z2247 u60 60),(R u57 (R u27 Z3014 27) 57)⟩,⟨(R Z487 u90 90),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z2459,Z3427⟩,⟨(R u7 Z707 7),Z1753,Z2636,Z3635⟩,⟨Z871,Z2051,Z2798,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4056,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u27 Z919 27),(R u121 Z2109 121),Z2881⟩,⟨(R u7 Z344 7),Z1127,(R u101 Z2304 101),(R u62 (R (R Z3184 u30 30) u58 58) 62)⟩,⟨Z561,Z1494,(R u57 Z2499 57),Z3488⟩,⟨Z754,Z1844,(R Z2672 u60 60),Z3715⟩⟩,⟨⟨Z87,Z974,Z2177,Z2911⟩,⟨(R u65 Z418 65),(R u71 Z1174 71),(R u62 Z2349 62),(R (R (R Z3316 u96 96) u124 124) u126 126)⟩,⟨Z598,(R u27 Z1565 27),(R Z2563 u58 58),Z3531⟩,⟨Z791,(R u37 Z1908 37),(R u37 Z2710 37),Z3762⟩⟩,⟨⟨Z185,Z1015,Z2222,(R u121 Z2938 121)⟩,⟨(R u26 Z456 26),Z1212,(R (R Z2408 u39 39) u63 63),Z3353⟩,⟨(R Z675 u30 30),Z1725,Z2594,Z3591⟩,⟨(R Z833 u25 25),Z2011,(R u62 Z2767 62),Z3823⟩⟩,⟨⟨Z293,Z1060,Z2254,(R u121 Z3039 121)⟩,⟨(R u27 Z499 27),(R u27 Z1358 27),Z2463,Z3436⟩,⟨(R u7 Z716 7),Z1758,Z2643,Z3653⟩,⟨(R u26 Z878 26),Z2055,Z2810,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4135,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u27 Z926 27),(R Z2141 u58 58),Z2886⟩,⟨(R u71 Z366 71),(R u7 Z1137 7),(R u101 Z2317 101),(R u127 Z3258 127)⟩,⟨(R Z571 u28 28),Z1498,(R u121 Z2523 121),Z3505⟩,⟨(R u32 Z768 32),Z1867,Z2679,Z3724⟩⟩,⟨⟨Z158,(R Z991 u28 28),Z2191,(R u57 Z2923 57)⟩,⟨(R u65 Z430 65),(R u32 Z1187 32),Z2362,Z3321⟩,⟨(R Z621 u5 5),(R u32 Z1614 32),Z2570,Z3564⟩,⟨Z802,(R u37 Z1913 37),(R u101 Z2729 101),Z3778⟩⟩,⟨⟨(R Z189 u67 67),Z1020,Z2227,(R u121 Z2942 121)⟩,⟨Z462,Z1224,(R u127 Z2418 127),Z3386⟩,⟨Z684,Z1732,Z2616,Z3614⟩,⟨(R u65 Z847 65),Z2029,(R u62 Z2773 62),Z3829⟩⟩,⟨⟨(R u71 Z320 71),Z1076,Z2262,(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u27 Z509 27),(R (R u27 (R Z1363 u25 25) 27) u28 28),Z2476,Z3445⟩,⟨(R u7 Z723 7),Z1765,Z2647,Z3661⟩,⟨(R u26 Z882 26),(R Z2060 u103 103),Z2833,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4153,(R u1 Z45 1),(R u1 Z45 1)⟩,Z944,Z2148,Z2897⟩,⟨(R u71 Z370 71),(R u7 Z1149 7),(R u62 Z2335 62),(R u127 Z3262 127)⟩,⟨Z581,(R (R (R Z1552 u90 90) u96 96) u126 126),(R Z2537 u97 97),Z3512⟩,⟨(R u32 Z774 32),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2686,Z3752⟩⟩,⟨⟨(R Z163 u3 3),(R Z996 u28 28),Z2196,(R u121 Z2930 121)⟩,⟨(R u26 Z443 26),Z1195,Z2373,Z3325⟩,⟨Z631,(R u32 (R (R Z1627 u28 28) u30 30) 32),Z2586,Z3570⟩,⟨(R Z809 u96 96),(R u101 Z1933 101),(R u101 Z2745 101),Z3786⟩⟩,⟨⟨Z261,Z1025,Z2234,(R u121 Z2980 121)⟩,⟨Z477,(R u121 Z1280 121),(R Z2430 u103 103),Z3412⟩,⟨Z701,Z1749,Z2626,Z3618⟩,⟨Z864,(R Z2034 u39 39),Z2786,Z3835⟩⟩,⟨⟨Z334,(R Z1098 u30 30),(R Z2273 u124 124),(R u121 Z3149 121)⟩,⟨Z523,(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124),Z2484,Z3454⟩,⟨(R u71 Z739 71),Z1799,Z2653,Z3668⟩,⟨Z894,(R u57 Z2074 57),Z2839,(R (R Z3957 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3995,(R u65 Z21 65),(R u65 Z21 65)⟩,Z909,(R u121 Z2100 121),(R Z2855 u103 103)⟩,⟨(R u7 Z340 7),Z1124,(R u37 Z2287 37),(R u62 (R (R Z3180 u30 30) u58 58) 62)⟩,⟨Z548,Z1487,(R u57 Z2490 57),Z3472⟩,⟨(R u71 Z748 71),Z1839,Z2663,Z3708⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4162 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z969 u67 67) u91 91),Z2168,Z2908⟩,⟨(R u1 Z396 1),(R u71 Z1169 71),(R u62 Z2345 62),(R u62 (R u32 Z3280 32) 62)⟩,⟨Z595,(R u32 (R u27 Z1558 27) 32),Z2557,Z3524⟩,⟨Z780,Z1905,(R Z2699 u124 124),Z3758⟩⟩,⟨⟨Z182,Z1006,Z2219,(R u121 Z2935 121)⟩,⟨Z453,(R u32 Z1202 32),Z2383,Z3337⟩,⟨(R Z646 u69 69),Z1712,Z2591,Z3578⟩,⟨(R u1 Z821 1),(R u101 Z1939 101),(R u62 Z2762 62),Z3795⟩⟩,⟨⟨Z287,Z1054,Z2250,(R u57 (R u27 Z3015 27) 57)⟩,⟨Z493,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z2460,Z3432⟩,⟨(R u7 Z710 7),Z1754,Z2639,Z3645⟩,⟨(R u26 Z873 26),Z2052,(R Z2803 u126 126),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4062 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,Z921,Z2117,Z2883⟩,⟨Z360,Z1128,(R u101 Z2307 101),(R u127 Z3245 127)⟩,⟨(R Z567 u28 28),Z1495,(R u57 Z2503 57),Z3489⟩,⟨Z758,Z1846,Z2674,Z3716⟩⟩,⟨⟨Z141,Z977,Z2187,(R u57 Z2919 57)⟩,⟨(R u65 Z421 65),(R u71 Z1175 71),Z2351,Z3317⟩,⟨Z599,(R u127 Z1594 127),(R Z2565 u58 58),Z3545⟩,⟨Z795,(R u37 Z1909 37),(R u37 Z2712 37),Z3763⟩⟩,⟨⟨Z186,Z1017,Z2223,(R u121 Z2939 121)⟩,⟨(R u26 Z457 26),Z1215,Z2409,Z3382⟩,⟨(R Z676 u30 30),Z1726,Z2598,Z3593⟩,⟨(R u65 Z840 65),Z2022,(R u62 Z2768 62),Z3824⟩⟩,⟨⟨(R Z295 u69 69),Z1067,Z2256,Z3105⟩,⟨Z500,(R u27 Z1359 27),Z2466,Z3437⟩,⟨(R u7 Z719 7),(R Z1760 u97 97),Z2644,Z3654⟩,⟨(R u26 Z879 26),Z2056,Z2813,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4137 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u27 Z932 27),(R Z2142 u58 58),Z2887⟩,⟨(R u71 Z367 71),(R u7 Z1139 7),Z2325,(R u127 Z3259 127)⟩,⟨(R Z572 u28 28),Z1499,(R u121 Z2525 121),Z3508⟩,⟨(R u32 Z770 32),Z1868,Z2680,Z3732⟩⟩,⟨⟨Z159,(R Z992 u28 28),Z2193,(R u57 Z2924 57)⟩,⟨Z436,(R u32 Z1191 32),Z2366,Z3322⟩,⟨(R Z625 u5 5),(R u32 Z1615 32),Z2573,Z3566⟩,⟨(R Z805 u96 96),(R u37 Z1914 37),(R u101 Z2732 101),Z3780⟩⟩,⟨⟨(R Z190 u67 67),Z1021,Z2228,(R u121 Z2943 121)⟩,⟨Z467,Z1227,(R u127 Z2420 127),Z3388⟩,⟨Z698,(R Z1734 u33 33),Z2618,Z3615⟩,⟨(R u65 Z849 65),Z2030,Z2776,Z3830⟩⟩,⟨⟨(R u71 Z321 71),Z1077,Z2264,(R u127 (R u121 Z3142 121) 127)⟩,⟨(R u27 Z512 27),(R (R u27 (R Z1364 u25 25) 27) u28 28),Z2480,Z3446⟩,⟨(R u7 Z725 7),Z1773,Z2648,Z3663⟩,⟨(R u26 Z884 26),Z2064,(R u127 Z2834 127),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4154,(R u65 Z63 65),(R u65 Z63 65)⟩,Z947,Z2164,Z2899⟩,⟨Z386,(R u71 Z1161 71),(R u62 Z2339 62),(R u127 Z3263 127)⟩,⟨Z582,Z1553,Z2541,Z3514⟩,⟨(R u32 Z775 32),(R u101 Z1891 101),Z2689,Z3753⟩⟩,⟨⟨(R Z164 u3 3),Z998,Z2201,(R u121 Z2931 121)⟩,⟨Z444,(R u32 Z1196 32),(R Z2376 u126 126),Z3327⟩,⟨Z632,(R u32 (R (R Z1628 u28 28) u30 30) 32),Z2587,Z3572⟩,⟨(R Z810 u96 96),(R u101 Z1934 101),Z2748,Z3787⟩⟩,⟨⟨Z263,(R Z1046 u5 5),Z2236,(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨Z479,(R (R Z1282 u90 90) u91 91),Z2435,Z3415⟩,⟨Z702,Z1750,Z2627,Z3619⟩,⟨(R u26 Z866 26),(R Z2035 u39 39),Z2791,Z3837⟩⟩,⟨⟨(R u7 Z335 7),(R Z1100 u30 30),(R Z2274 u124 124),(R u121 Z3150 121)⟩,⟨Z526,Z1447,Z2485,Z3456⟩,⟨(R u71 Z740 71),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2654,Z3670⟩,⟨Z897,(R u57 Z2076 57),(R u127 Z2841 127),(R (R Z3977 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3996 u60 60) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z911 u90 90),(R u121 Z2102 121),Z2859⟩,⟨(R u7 Z342 7),Z1125,(R u37 Z2291 37),(R u62 (R (R Z3181 u30 30) u58 58) 62)⟩,⟨Z551,Z1489,(R u57 Z2493 57),Z3475⟩,⟨(R u71 Z749 71),Z1842,Z2666,Z3710⟩⟩,⟨⟨(R u65 Z70 65),Z970,Z2169,Z2909⟩,⟨(R u1 Z398 1),(R u71 Z1171 71),(R u62 Z2346 62),(R u32 Z3284 32)⟩,⟨Z596,(R u32 (R u27 Z1559 27) 32),Z2560,Z3525⟩,⟨Z785,(R u37 Z1906 37),Z2700,Z3759⟩⟩,⟨⟨Z183,Z1007,Z2220,(R u121 Z2936 121)⟩,⟨(R u26 Z454 26),Z1205,Z2389,Z3339⟩,⟨(R Z647 u69 69),Z1723,Z2592,Z3579⟩,⟨(R u1 Z823 1),(R u101 Z1940 101),(R u62 Z2764 62),Z3816⟩⟩,⟨⟨Z288,Z1056,Z2251,(R u127 (R u121 Z3036 121) 127)⟩,⟨(R u27 Z496 27),(R (R (R u26 (R Z1313 u25 25) 26) u30 30) u58 58),Z2461,Z3433⟩,⟨(R u7 Z713 7),Z1755,Z2641,Z3651⟩,⟨(R u26 Z875 26),Z2053,Z2806,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4111 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u27 Z922 27),(R Z2138 u58 58),Z2884⟩,⟨(R u71 Z362 71),Z1129,(R u101 Z2310 101),(R u127 Z3247 127)⟩,⟨(R Z569 u28 28),Z1496,(R u121 Z2516 121),Z3491⟩,⟨(R u32 Z761 32),Z1865,Z2676,Z3718⟩⟩,⟨⟨Z155,Z980,Z2189,(R u57 Z2920 57)⟩,⟨(R u65 Z424 65),Z1182,Z2356,Z3318⟩,⟨Z602,(R u127 Z1595 127),(R Z2566 u58 58),Z3546⟩,⟨Z797,(R u37 Z1910 37),(R u37 Z2716 37),Z3764⟩⟩,⟨⟨Z187,Z1018,Z2224,(R u121 Z2940 121)⟩,⟨(R u26 Z459 26),Z1220,(R u127 Z2411 127),Z3384⟩,⟨(R Z678 u30 30),Z1727,Z2601,Z3596⟩,⟨(R u65 Z843 65),Z2023,(R u62 Z2770 62),Z3825⟩⟩,⟨⟨(R u7 Z305 7),(R Z1070 u69 69),Z2258,(R u62 (R u57 Z3110 57) 62)⟩,⟨(R u27 Z503 27),(R u27 Z1360 27),Z2468,Z3439⟩,⟨(R u7 Z720 7),(R Z1761 u97 97),Z2645,Z3656⟩,⟨Z880,Z2057,(R (R Z2830 u39 39) u63 63),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4144 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u27 Z935 27),(R Z2143 u58 58),Z2888⟩,⟨(R u71 Z368 71),(R u7 Z1145 7),Z2329,(R u127 Z3260 127)⟩,⟨Z577,Z1534,(R u121 Z2529 121),Z3509⟩,⟨Z771,Z1869,Z2683,Z3746⟩⟩,⟨⟨Z160,(R Z994 u28 28),Z2194,(R u57 Z2926 57)⟩,⟨Z440,(R u32 Z1193 32),Z2368,Z3323⟩,⟨Z628,(R u32 Z1616 32),Z2579,Z3568⟩,⟨(R Z807 u96 96),(R u37 Z1915 37),(R u101 Z2736 101),Z3783⟩⟩,⟨⟨(R Z191 u67 67),Z1022,Z2230,(R u121 Z2944 121)⟩,⟨Z470,(R Z1229 u96 96),(R u127 Z2424 127),Z3390⟩,⟨Z699,(R Z1735 u33 33),Z2619,Z3616⟩,⟨(R u65 Z851 65),Z2031,Z2780,Z3832⟩⟩,⟨⟨(R u71 Z330 71),Z1080,Z2267,(R u127 (R u121 Z3143 121) 127)⟩,⟨(R Z515 u3 3),(R (R u27 (R Z1365 u25 25) 27) u28 28),Z2482,Z3449⟩,⟨(R u71 Z733 71),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2650,Z3665⟩,⟨Z887,(R u57 Z2067 57),Z2836,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z4155 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,Z950,Z2165,Z2901⟩,⟨Z387,(R u71 Z1163 71),(R u62 Z2341 62),Z3264⟩,⟨Z583,(R u32 (R u27 Z1554 27) 32),Z2548,Z3515⟩,⟨Z776,(R u101 Z1892 101),Z2692,Z3754⟩⟩,⟨⟨Z178,Z999,Z2214,(R u121 Z2932 121)⟩,⟨(R u26 Z446 26),(R u32 Z1197 32),(R Z2379 u126 126),Z3328⟩,⟨Z635,(R u32 (R (R Z1629 u28 28) u30 30) 32),Z2588,Z3574⟩,⟨Z811,(R u101 Z1936 101),Z2753,Z3789⟩⟩,⟨⟨Z264,(R Z1049 u5 5),Z2238,Z2999⟩,⟨Z481,(R (R (R u26 (R Z1309 u25 25) 26) u28 28) u30 30),Z2456,Z3424⟩,⟨Z703,Z1751,Z2630,Z3620⟩,⟨Z868,Z2048,Z2792,Z3840⟩⟩,⟨⟨(R u7 Z336 7),(R Z1102 u30 30),Z2276,(R u62 Z3161 62)⟩,⟨(R (R Z540 u67 67) u91 91),(R (R Z1469 u25 25) u30 30),Z2486,Z3458⟩,⟨(R u71 Z742 71),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2657,Z3689⟩,⟨Z902,(R u57 Z2080 57),(R u127 Z2843 127),Z3990⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
