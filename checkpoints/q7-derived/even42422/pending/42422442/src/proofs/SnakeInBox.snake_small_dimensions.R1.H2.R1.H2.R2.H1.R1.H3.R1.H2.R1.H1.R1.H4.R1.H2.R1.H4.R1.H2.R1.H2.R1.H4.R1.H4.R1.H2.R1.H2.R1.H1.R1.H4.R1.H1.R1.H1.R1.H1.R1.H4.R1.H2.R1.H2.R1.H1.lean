import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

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
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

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
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s29094 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408255) (lf 57349) (lf 57349)) (node (lf 10773348923200854310916) (lf 9371810767442782191646) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259970569) (lf 1130538757407031332) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 127556637229126) (lf 15503777959) (lf 15503777959))) (node (node (lf 13356032135) (lf 13087637548) (lf 13356032135) (lf 13356032135)) (node (lf 8707709976289488486540) (lf 954862082686812212) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15034097864) (lf 1130538760359821392) (lf 15034097864) (lf 15034097864)) (node (lf 13798700558169410289718) (lf 8707800059272789360708) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 14161191059) (lf 1597516) (lf 14161191059) (lf 14161191059)) (node (lf 1107986125593821334) (lf 10402988040) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 778333) (lf 17181016076) (lf 778333) (lf 778333)) (lf 3326217)) (node (node (lf 7896026202252887867526) (lf 6641539521041959993372) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564831) (lf 1130538756333289492) (lf 1564831) (lf 1564831)) (node (lf 140752589652176) (lf 9076590800270807924758) (lf 140752589652176) (lf 140752589652176)) (lf 3375437))) (node (node (node (lf 1597575) (lf 83567984533528) (lf 1597575) (lf 1597575)) (node (lf 1324114368157466630) (lf 7379508371979579588652) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1044949476249747652) (lf 891809493645049904) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449960491) (lf 16509747288) (lf 7449960491) (lf 7449960491))) (node (node (lf 2885787659) (lf 12080144436) (lf 2885787659) (lf 2885787659)) (node (lf 4362477613) (lf 1008906378532192310) (lf 4362477613) (lf 4362477613)) (node (lf 102762974726248130400632852) (lf 6124994647185017716744) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896681) (lf 1044949469739286608) (lf 16577896681) (lf 16577896681))) (node (node (lf 117108257235091) (lf 15033172035) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564861) (lf 16845471756) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 91268994875406) (lf 1728667) (lf 1728667)) (lf 3473693)) (node (node (lf 84122774184073) (lf 6715425576528734748700) (lf 84122774184073) (lf 84122774184073)) (node (lf 565315) (lf 1130538756467507222) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 11006574628) (lf 1892547) (lf 1892547)) (lf 3391835))) (node (node (node (lf 4630683653) (lf 954852741669879836) (lf 4630683653) (lf 4630683653)) (node (lf 15637717129) (lf 7896071249239915102252) (lf 15637717129) (lf 15637717129)) (node (lf 100344237589254090412032012) (lf 138004547862584) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523735147) (lf 1153030367264423972) (lf 8523735147) (lf 8523735147))) (node (node (lf 95118293049477) (lf 1144021519950659638) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339638464533) (lf 8265105220901695832128) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254295) (lf 7305658325498614562824) (lf 65426915254295) (lf 65426915254295)) (lf 1711431637323710524)) (node (node (lf 7822230220957885309074) (lf 6715389545532692463640) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1548349) (lf 1130493675953225742) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 140747018534926) (lf 15101304989) (lf 15101304989)) (lf 3260711)) (node (node (lf 1286173) (lf 109961632350236) (lf 1286173) (lf 1286173)) (node (lf 1026937276696404162) (lf 16846028880) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7852564549) (lf 17181229094) (lf 7852564549) (lf 7852564549)) (lf 3309923))) (node (node (node (lf 4764803079) (lf 1008895937332641822) (lf 4764803079) (lf 4764803079)) (node (lf 59926403964965) (lf 9371909854331165917228) (lf 59926403964965) (lf 59926403964965)) (node (lf 12322920488879407054862) (lf 1130537660042870852) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7852679221) (lf 140749300236336) (lf 7852679221) (lf 7852679221))) (node (node (lf 5435940877) (lf 1144019866924638272) (lf 5435940877) (lf 5435940877)) (node (lf 1098977826827436180) (lf 15033172044) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1108007568553853078) (lf 1153055654153191432) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 17248821441)) (node (node (lf 87421443301511) (lf 7822284261949826400280) (lf 87421443301511) (lf 87421443301511)) (node (lf 12684992669) (lf 1130493676355878932) (lf 12684992669) (lf 12684992669)) (node (lf 15101321375) (lf 91269531746326) (lf 15101321375) (lf 15101321375)) (lf 3350935)) (node (node (lf 10551960982613777399822) (lf 9371720695450234617886) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1035945575395639430) (lf 2097307) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986815079) (lf 15570108472) (lf 7986815079) (lf 7986815079)) (lf 3211639)))) (node (node (node (node (lf 548871) (lf 734172511369134104) (lf 548871) (lf 548871)) (node (lf 11611185285) (lf 1008893184392658974) (lf 11611185285) (lf 11611185285)) (node (lf 57730333745161) (lf 891803996086911014) (lf 57730333745161) (lf 57730333745161)) (node (lf 1621353597059760200) (lf 135253218738246) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1677795333) (lf 900818886352863267) (lf 1677795333) (lf 1677795333)) (node (lf 11879637135) (lf 116560312827956) (lf 11879637135) (lf 11879637135)) (node (lf 14430150867) (lf 138005084799064) (lf 14430150867) (lf 14430150867)) (node (lf 16577880247) (lf 1044942872669519940) (lf 16577880247) (lf 16577880247))) (node (node (lf 7748434236364146507923) (lf 14227767363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813337) (lf 137997836550152) (lf 31339772813337) (lf 31339772813337)) (node (lf 12765570287955020955674) (lf 7674728317161321299980) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3522833)) (node (node (lf 13745439023113) (lf 8264852999531353325596) (lf 13745439023113) (lf 13745439023113)) (node (lf 11806208975238779568176) (lf 1130493676490096662) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 827427) (lf 7674737329858134196246) (lf 827427) (lf 827427)) (lf 3539277))) (node (node (node (lf 1335443) (lf 10939990040) (lf 1335443) (lf 1335443)) (node (lf 1892519) (lf 8264952087519248678956) (lf 1892519) (lf 1892519)) (node (lf 1044949476249731208) (lf 1130533260654116912) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9224444023324234301610) (lf 17181769832) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624254603) (lf 900819991971561526) (lf 13624254603) (lf 13624254603)) (node (lf 12953460909) (lf 9371900852629469298742) (lf 12953460909) (lf 12953460909)) (node (lf 134704470319253) (lf 96766150443016) (lf 134704470319253) (lf 134704470319253)) (node (lf 17181884660) (lf 140751447720016) (lf 17181884660) (lf 17181884660))) (node (node (lf 86321931657349) (lf 17046986878) (lf 86321931657349) (lf 86321931657349)) (node (lf 2056381) (lf 137998104985612) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 108861181181966) (lf 1810525) (lf 1810525)) (lf 3408159)) (node (node (lf 84122707067016) (lf 7084369465202851627036) (lf 84122707067016) (lf 84122707067016)) (node (lf 1614019) (lf 11141341222) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 134151425392676) (lf 1925283) (lf 1925283)) (lf 3539291))) (node (node (node (lf 11074084997) (lf 10469531676) (lf 11074084997) (lf 11074084997)) (node (lf 127554490237064) (lf 8265042159511796252716) (lf 127554490237064) (lf 127554490237064)) (node (lf 100344827939109294114897932) (lf 135250333057080) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718439) (lf 1153018272770555942) (lf 17114718439) (lf 17114718439))) (node (node (lf 94568470126730) (lf 105558217089088) (lf 94568470126730) (lf 94568470126730)) (node (lf 93089501971846011145191444) (lf 139650862661696) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426780905495) (lf 882780299661443080) (lf 65426780905495) (lf 65426780905495)) (lf 1720444884026638398)) (node (node (lf 1237015) (lf 9371720692151699734552) (lf 1237015) (lf 1237015)) (node (lf 532541) (lf 137998239203342) (lf 532541) (lf 532541)) (node (lf 6510338135) (lf 107762072190996) (lf 6510338135) (lf 6510338135)) (lf 3309867)) (node (node (lf 10478164998020038606860) (lf 8265096193911231774748) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1026937276495052932) (lf 15570526312) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443580645) (lf 114361021104176) (lf 16443580645) (lf 16443580645)) (lf 3260777))) (node (node (node (lf 2617434119) (lf 13087522846) (lf 2617434119) (lf 2617434119)) (node (lf 59926672416781) (lf 7379517383576880857140) (lf 59926672416781) (lf 59926672416781)) (node (lf 6510223437) (lf 108862053744710) (lf 6510223437) (lf 6510223437)) (node (lf 16443662549) (lf 936856480001851448) (lf 16443662549) (lf 16443662549))) (node (node (lf 3288440841) (lf 13422362691) (lf 3288440841) (lf 3288440841)) (node (lf 31339772698647) (lf 123159530176596) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106603545) (lf 90169349013516) (lf 48934106603545) (lf 48934106603545)) (lf 3260675)) (node (node (lf 118207768879239) (lf 109961363914776) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362592287) (lf 1130500273425743892) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 108861718052886) (lf 1843297) (lf 1843297)) (lf 3473729)) (node (node (lf 999903581552459918) (lf 98966650126366) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57729259987013) (lf 792723704772952100) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 2097208) (lf 7449927751) (lf 7449927751)) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 810731499300347928) (lf 1106053) (lf 1106053)) (node (lf 15369281669) (lf 9371900839435329765406) (lf 15369281669) (lf 15369281669)) (node (lf 110514274869385) (lf 1130531060959739942) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257865) (lf 129756331606096) (lf 15638257865) (lf 15638257865))) (node (node (lf 110511187370119) (lf 98961147322420) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040386703) (lf 123157382692916) (lf 16040386703) (lf 16040386703)) (node (lf 14430134419) (lf 1130537662727225452) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 1153055658179723332) (lf 16577781975) (lf 16577781975))) (node (node (lf 29139004497941) (lf 14362632278) (lf 29139004497941) (lf 29139004497941)) (node (lf 1405158271937314840) (lf 1130531058946473992) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 2056413) (lf 8707800028486463782924) (lf 2056413) (lf 2056413)) (lf 3162391)) (node (node (lf 48929945346057) (lf 6715389547731715719196) (lf 48929945346057) (lf 48929945346057)) (node (lf 1441187619047669808) (lf 1130511268676403222) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 106994141370981130044981282) (lf 9076734915458884042774) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424597))) (node (node (node (lf 872488965) (lf 1143997876692082712) (lf 872488965) (lf 872488965)) (node (lf 11879637157) (lf 819749695282135084) (lf 11879637157) (lf 11879637157)) (node (lf 614411) (lf 107762541953080) (lf 614411) (lf 614411)) (node (lf 13429720636300764741676) (lf 135255903092846) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1946263563) (lf 954863187500105782) (lf 1946263563) (lf 1946263563)) (node (lf 12282405043) (lf 139650191573046) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364932) (lf 114358336749576) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2089211) (lf 140753863868504) (lf 2089211) (lf 2089211))) (node (node (lf 117108257235077) (lf 7379400274593406222360) (lf 117108257235077) (lf 117108257235077)) (node (lf 2056383) (lf 1130537656284774412) (lf 2056383) (lf 2056383)) (node (lf 6510321693) (lf 129751902421006) (lf 6510321693) (lf 6510321693)) (lf 3522847)) (node (node (lf 237595) (lf 100066027552796) (lf 237595) (lf 237595)) (node (lf 1613893) (lf 1269816) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 107763280150566) (lf 1876069) (lf 1876069)) (lf 3473761))) (node (node (node (lf 13221601413) (lf 810734798842003486) (lf 13221601413) (lf 13221601413)) (node (lf 10994736873683535806474) (lf 963864884029259820) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7449747471) (lf 936856485035114564) (lf 7449747471) (lf 7449747471)) (node (lf 16443662547) (lf 936839987864404006) (lf 16443662547) (lf 16443662547))) (node (node (lf 2080497675) (lf 954870336271843392) (lf 2080497675) (lf 2080497675)) (node (lf 134702322573461) (lf 117661166649416) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215052822) (lf 891787498916200456) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 9445881521099734106334)) (node (node (lf 47830836387863) (lf 7084369463003828371480) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094009373) (lf 137998239465486) (lf 4094009373) (lf 4094009373)) (node (lf 778327) (lf 127553281785876) (lf 778327) (lf 778327)) (lf 3359031)) (node (node (lf 846763051944411276) (lf 9371909845535072895004) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5839052807) (lf 16846274670) (lf 5839052807) (lf 5839052807)) (node (lf 15906676933) (lf 130853695766576) (lf 15906676933) (lf 15906676933)) (lf 3342701))) (node (node (node (lf 10134560903) (lf 819749701120606252) (lf 10134560903) (lf 10134560903)) (node (lf 90673421238059478307602444) (lf 7822284277342989189172) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 794705) (lf 1071965573368102982) (lf 794705) (lf 794705)) (node (lf 16443416757) (lf 108857557303352) (lf 16443416757) (lf 16443416757))) (node (node (lf 1225005487863463944) (lf 1144024269602144328) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 93694038668630720082395158) (lf 139652339056726) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287332425) (lf 107761535320076) (lf 53332287332425) (lf 53332287332425)) (lf 3416479)) (node (node (lf 118209782145171) (lf 116558433779736) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341855) (lf 1130512368053829652) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457348688) (lf 129752439291926) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3195205)) (node (node (lf 352291) (lf 8264961087021922041886) (lf 352291) (lf 352291)) (node (lf 57730333745223) (lf 882795697320525860) (lf 57730333745223) (lf 57730333745223)) (node (lf 6912794663) (lf 127556503011396) (lf 6912794663) (lf 6912794663)) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 864780748853870616) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 123155906297886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107132035269) (lf 1130538757541249062) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908937) (lf 15570108504) (lf 1908937) (lf 1908937))) (node (node (lf 13490004101) (lf 963869282075697204) (lf 13490004101) (lf 13490004101)) (node (lf 1071961176731369614) (lf 105565330604086) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 64327403610181) (lf 9076428662987640897544) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204310323383) (lf 1153035867104346182) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 83417800140907063963435012) (lf 1144031961552699459) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 516147) (lf 140754333794312) (lf 516147) (lf 516147)) (node (lf 2056415) (lf 82472901722126) (lf 2056415) (lf 2056415)) (lf 3424537)) (node (node (lf 48932092846101) (lf 7822194192156302082076) (lf 48932092846101) (lf 48932092846101)) (node (lf 140750441922748) (lf 1130531059885998102) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876163) (lf 96768029491236) (lf 1876163) (lf 1876163)) (lf 3490135))) (node (node (node (lf 1409392645) (lf 878307490923020316) (lf 1409392645) (lf 1409392645)) (node (lf 15637815463) (lf 100067101294636) (lf 15637815463) (lf 15637815463)) (node (lf 44535388872717) (lf 10402594872) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906717868) (lf 9002803831672416895012) (lf 15906717868) (lf 15906717868))) (node (node (lf 5167620109) (lf 12214362166) (lf 5167620109) (lf 5167620109)) (node (lf 16308953267) (lf 12885524544) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269653250196) (lf 134149546344456) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 208914994790492)) (node (node (lf 117110136348821) (lf 9371648634557661675544) (lf 117110136348821) (lf 117110136348821)) (node (lf 1400987) (lf 698140415144149006) (lf 1400987) (lf 1400987)) (node (lf 761933) (lf 7674728318260832927758) (lf 761933) (lf 761933)) (lf 3309861)) (node (node (lf 1286299) (lf 8265006121918684200988) (lf 1286299) (lf 1286299)) (node (lf 97926681115941660810297348) (lf 16845930564) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 127554489745446) (lf 7047258149) (lf 7047258149)) (lf 3162467))) (node (node (node (lf 1105927) (lf 86866519416862) (lf 1105927) (lf 1105927)) (node (lf 1400971) (lf 116559775957036) (lf 1400971) (lf 1400971)) (node (lf 7449862215) (lf 1130531062973005892) (lf 7449862215) (lf 7449862215)) (node (lf 16309182643) (lf 140749299974192) (lf 16309182643) (lf 16309182643))) (node (node (lf 10671480967) (lf 12886237248) (lf 10671480967) (lf 10671480967)) (node (lf 134702322458773) (lf 14227767372) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553951430) (lf 1153035862943596552) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9408965512754617893054)) (node (node (lf 84023517546404981246148614) (lf 7896026202248525037592) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953559213) (lf 1130485979774369812) (lf 12953559213) (lf 12953559213)) (node (lf 778271) (lf 17181081620) (lf 778271) (lf 778271)) (lf 3277113)) (node (node (lf 8117414155484147122316) (lf 7084324430306089467934) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035945575462789314) (lf 16509747227) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15369543845) (lf 13153894456) (lf 15369543845) (lf 15369543845)) (lf 3195253))) (node (node (node (lf 11208351879) (lf 954857684640038947) (lf 11208351879) (lf 11208351879)) (node (lf 130303739076749) (lf 7822320306140008218676) (lf 130303739076749) (lf 130303739076749)) (node (lf 15034097864) (lf 140754334302278) (lf 15034097864) (lf 15034097864)) (node (lf 69826975162423) (lf 891820484265033796) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1225023082331226120) (lf 117660831105100) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 135801968320663) (lf 2056219) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691792317210438565960) (lf 127552744914956) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3547567)) (node (node (lf 118209782145159) (lf 123155503644696) (lf 118209782145159) (lf 118209782145159)) (node (lf 17114341567) (lf 1130533258775068692) (lf 17114341567) (lf 17114341567)) (node (lf 141302345474257) (lf 6494001593950499291158) (lf 141302345474257) (lf 141302345474257)) (lf 3211591)) (node (node (lf 1400995) (lf 7822284265248361283614) (lf 1400995) (lf 1400995)) (node (lf 57729796874309) (lf 137999715860516) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 135253084520516) (lf 16040911047) (lf 16040911047)) (lf 3506557))))) (node (node (node (node (node (lf 155653) (lf 3441023) (lf 155653) (lf 155653)) (node (lf 10773348927598900822020) (lf 900806791993557022) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57730333810761) (lf 91269867438118) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908841) (lf 129755660517446) (lf 1908841) (lf 1908841))) (node (node (lf 1122313) (lf 819754099167117364) (lf 1122313) (lf 1122313)) (node (lf 8707709974640019669132) (lf 12080218164) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839167571) (lf 127553751547992) (lf 5839167571) (lf 5839167571)) (node (lf 13798732086115580952630) (lf 8781587035567761784900) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 12013723795) (lf 139646433067075) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220062870) (lf 16845438984) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 761931) (lf 9002749775282748817420) (lf 761931) (lf 761931)) (lf 3391755)) (node (node (lf 7896026205551489900678) (lf 6715326497336932417564) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2089151) (lf 10403102742) (lf 2089151) (lf 2089151)) (node (lf 843877) (lf 891795194289520662) (lf 843877) (lf 843877)) (lf 3391821))) (node (node (node (lf 1204363) (lf 954852741401444376) (lf 1204363) (lf 1204363)) (node (lf 10847144912192639614982) (lf 810742496027377708) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8560226109437932765320) (lf 1130512369932877872) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 2097240) (lf 16040960235) (lf 16040960235))) (node (node (lf 80396297311661228071944203) (lf 13087703092) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1450157) (lf 12214435894) (lf 1450157) (lf 1450157)) (node (lf 102762974726246480931749908) (lf 7305586267904576503816) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17249001705) (lf 1062963868517204048) (lf 17249001705) (lf 17249001705))) (node (node (lf 99516339626131) (lf 15033983072) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548467) (lf 1130493675819008012) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 96766553096206) (lf 2056395) (lf 2056395)) (lf 3490077)) (node (node (lf 84122707067016) (lf 7379508363183486566428) (lf 84122707067016) (lf 84122707067016)) (node (lf 581699) (lf 11006148635) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 127554355527716) (lf 1892515) (lf 1892515)) (lf 3440987))) (node (node (node (lf 4630814725) (lf 1008913529384468508) (lf 4630814725) (lf 4630814725)) (node (lf 15637815433) (lf 8265006130714777223212) (lf 15637815433) (lf 15637815433)) (node (lf 100344827885064449117683724) (lf 130852286480440) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523735143) (lf 140748494929956) (lf 8523735143) (lf 8523735143))) (node (node (lf 774704907278172292) (lf 900825489529700416) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64325255864357) (lf 117660629778496) (lf 64325255864357) (lf 64325255864357)) (node (lf 47834326425623) (lf 1153012773199069192) (lf 47834326425623) (lf 47834326425623)) (lf 2089087)) (node (node (lf 7822230218758660702340) (lf 774702703892070424) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362575925) (lf 1130494775464869902) (lf 4362575925) (lf 4362575925)) (node (lf 14832803997) (lf 82473304375316) (lf 14832803997) (lf 14832803997)) (lf 3309863)) (node (node (lf 10478020865789331144716) (lf 954848888547278876) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 954873085387358340) (lf 720923) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7852564517) (lf 11811618864) (lf 7852564517) (lf 7852564517)) (lf 3342691))) (node (node (node (lf 1543626759) (lf 10603487262) (lf 1543626759) (lf 1543626759)) (node (lf 59926403964941) (lf 123156845821996) (lf 59926403964941) (lf 59926403964941)) (node (lf 12322920488879407022094) (lf 1130538759554515012) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 7852564533) (lf 1153055656837546032) (lf 7852564533) (lf 7852564533))) (node (node (lf 3288457225) (lf 1144021520621748288) (lf 3288457225) (lf 3288457225)) (node (lf 9002857884217955877012) (lf 17046683724) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 78074720927756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304291655872)) (node (node (lf 100615985504407) (lf 105563317338136) (lf 100615985504407) (lf 100615985504407)) (node (lf 864795044384964764) (lf 747682760227078164) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 17114587351) (lf 96767089967126) (lf 17114587351) (lf 17114587351)) (lf 3375425)) (node (node (lf 855771350710796430) (lf 6715425577628246376478) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1646665) (lf 2097403) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 15838576696) (lf 7047274567) (lf 7047274567)) (lf 3252619)))) (node (node (node (node (lf 286739) (lf 734173610880778264) (lf 286739) (lf 286739)) (node (lf 15369347237) (lf 10603823134) (lf 15369347237) (lf 15369347237)) (node (lf 99135754527523827993837576) (lf 1130512369261789222) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1621353597059760200) (lf 17181491270) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 4899151881) (lf 900818892459933748) (lf 4899151881) (lf 4899151881)) (node (lf 16040468647) (lf 9371900851529957670964) (lf 16040468647) (lf 16040468647)) (node (lf 16309199059) (lf 138005219033176) (lf 16309199059) (lf 16309199059)) (node (lf 17114783975) (lf 1062957271447437380) (lf 17114783975) (lf 17114783975))) (node (node (lf 1220629) (lf 14228676692) (lf 1220629) (lf 1220629)) (node (lf 35737953558553) (lf 1130511267736879112) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827037) (lf 882782498684698636) (lf 1827037) (lf 1827037)) (lf 3178773)) (node (node (lf 31337759301653) (lf 86871887822876) (lf 31337759301653) (lf 31337759301653)) (node (lf 11806208975238779568176) (lf 1130494776001740822) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 942183) (lf 891795195497594902) (lf 942183) (lf 942183)) (lf 3359055))) (node (node (node (lf 1597587) (lf 10201096216) (lf 1597587) (lf 1597587)) (node (lf 12282290311) (lf 98967589650476) (lf 12282290311) (lf 12282290311)) (node (lf 1663051) (lf 1071953478740197424) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 134156257230956) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 900819985864613942) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 8265105215404137693238) (lf 1466419) (lf 1466419)) (node (lf 134705007206597) (lf 9127264264) (lf 134705007206597) (lf 134705007206597)) (node (lf 16510779624) (lf 8707908152260916215888) (lf 16510779624) (lf 16510779624))) (node (node (lf 99516339658901) (lf 17046683715) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564851) (lf 85221547114508) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 114358739402766) (lf 6510321749) (lf 6510321749)) (lf 3440927)) (node (node (lf 10268885128) (lf 819740899189112860) (lf 10268885128) (lf 10268885128)) (node (lf 1630403) (lf 16845684774) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 135250937036836) (lf 1990851) (lf 1990851)) (lf 3318163))) (node (node (node (lf 13221568645) (lf 13087506460) (lf 13221568645) (lf 13221568645)) (node (lf 127555161342088) (lf 109962706092076) (lf 127555161342088) (lf 127555161342088)) (node (lf 5436432455) (lf 138005219033144) (lf 5436432455) (lf 5436432455)) (node (lf 139654017663206) (lf 7674728331454972461094) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 774704907278172292) (lf 954868679756480547) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93091568025198314593337364) (lf 13422395464) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151174) (lf 8560172030501967134728) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 141304358953199)) (node (node (lf 17044108140563) (lf 7379508360984463310872) (lf 17044108140563) (lf 17044108140563)) (node (lf 4094074925) (lf 882790748645785614) (lf 4094074925) (lf 4094074925)) (node (lf 794719) (lf 108861583835156) (lf 794719) (lf 794719)) (lf 3326251)) (node (node (lf 85837127663780156267462668) (lf 116558702215196) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630279) (lf 16846225512) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 11811881008) (lf 15638241477) (lf 15638241477)) (lf 3309929))) (node (node (node (lf 4764917767) (lf 1144003926154002462) (lf 4764917767) (lf 4764917767)) (node (lf 59926403915789) (lf 819754093328646196) (lf 59926403915789) (lf 59926403915789)) (node (lf 663629) (lf 138001997561926) (lf 663629) (lf 663629)) (node (lf 16443662517) (lf 107758045659192) (lf 16443662517) (lf 16443662517))) (node (node (lf 5435924489) (lf 13423370312) (lf 5435924489) (lf 5435924489)) (node (lf 65424767508519) (lf 139652204838996) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348809) (lf 91268860657676) (lf 53332287348809) (lf 53332287348809)) (lf 3285391)) (node (node (lf 118209782161559) (lf 1008889885857775640) (lf 118209782161559) (lf 118209782161559)) (node (lf 8523358271) (lf 85222083723284) (lf 8523358271) (lf 8523358271)) (node (lf 53332690018385) (lf 114359276273686) (lf 53332690018385) (lf 53332690018385)) (lf 3506497)) (node (node (lf 8191210140077751713934) (lf 7084369466302363254814) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 40136939708425) (lf 1130500274499485732) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 108864805060676) (lf 7449927719) (lf 7449927719)) (lf 3187075)))) (node (node (node (node (lf 1138821) (lf 810737553325326360) (lf 1138821) (lf 1138821)) (node (lf 99517413499013) (lf 8265105202209998159902) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107132035271) (lf 1130533259983028262) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908967) (lf 134154378182736) (lf 1908967) (lf 1908967))) (node (node (lf 13490004103) (lf 954862082686615587) (lf 13490004103) (lf 13490004103)) (node (lf 855780697633505422) (lf 139650057355316) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8929188018558074372242) (lf 1130537662861443182) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781943) (lf 936857580050448454) (lf 16577781943) (lf 16577781943))) (node (node (lf 46731190542357) (lf 14362001475) (lf 46731190542357) (lf 46731190542357)) (node (lf 516157) (lf 1130533257969762312) (lf 516157) (lf 516157)) (node (lf 1810587) (lf 1062926485121859596) (lf 1810587) (lf 1810587)) (lf 3277079)) (node (node (lf 48932092846103) (lf 7084324429206577840156) (lf 48932092846103) (lf 48932092846103)) (node (lf 1441187618913452080) (lf 1130512368188047382) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1892581) (lf 1153035863883120662) (lf 1892581) (lf 1892581)) (lf 3359063))) (node (node (node (lf 1409359877) (lf 734173611149213724) (lf 1409359877) (lf 1409359877)) (node (lf 11208532105) (lf 7822239236948668891180) (lf 11208532105) (lf 11208532105)) (node (lf 15772246155) (lf 138001863180344) (lf 15772246155) (lf 15772246155)) (node (lf 15906717924) (lf 17181818990) (lf 15906717924) (lf 15906717924))) (node (node (lf 5167489035) (lf 963870386754863158) (lf 5167489035) (lf 5167489035)) (node (lf 12148170899) (lf 109964048269376) (lf 12148170899) (lf 12148170899)) (node (lf 990909030104334484) (lf 9127526408) (lf 990909030104334484) (lf 990909030104334484)) (lf 2056435)) (node (node (lf 117110136316053) (lf 702645109854011416) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466539) (lf 1130538755796418572) (lf 1466539) (lf 1466539)) (node (lf 6241820749) (lf 130851414065166) (lf 6241820749) (lf 6241820749)) (lf 3178789)) (node (node (lf 253979) (lf 864776895462899740) (lf 253979) (lf 253979)) (node (lf 46734412161093) (lf 2056248) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 108862791794726) (lf 7315726437) (lf 7315726437)) (lf 3490145))) (node (node (node (lf 11074183301) (lf 819744752982736926) (lf 11074183301) (lf 11074183301)) (node (lf 1417387) (lf 11543347244) (lf 1417387) (lf 1417387)) (node (lf 7449698375) (lf 107762542116932) (lf 7449698375) (lf 7449698375)) (node (lf 16443662515) (lf 8560226090190170095654) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080497671) (lf 963875879145463872) (lf 2080497671) (lf 2080497671)) (node (lf 103915996881045) (lf 123158724870216) (lf 103915996881045) (lf 103915996881045)) (node (lf 118211661586583) (lf 1153030365385375752) (lf 118211661586583) (lf 118211661586583)) (lf 9445881521099734106302)) (node (node (lf 47832447000599) (lf 7379517368183718068248) (lf 47832447000599) (lf 47832447000599)) (node (lf 499757) (lf 1071941932995690510) (lf 499757) (lf 499757)) (node (lf 8523604055) (lf 129752305074196) (lf 8523604055) (lf 8523604055)) (lf 3424567)) (node (node (lf 990878240020267148) (lf 123155772080156) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217821732469624815622) (lf 16375513115) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 134152230699056) (lf 15906676901) (lf 15906676901)) (lf 3244399))) (node (node (node (lf 11208302727) (lf 900814488306475052) (lf 11208302727) (lf 11208302727)) (node (lf 97318390243469) (lf 7896071253637961613364) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448841) (lf 1130534361642156102) (lf 5436448841) (lf 5436448841)) (node (lf 1103514964915290292) (lf 114355115524152) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1225023080049508360) (lf 116559171977292) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 93696104730989123407855638) (lf 139653010145376) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287332377) (lf 108861046964236) (lf 53332287332377) (lf 53332287332377)) (lf 3449251)) (node (node (lf 100615985488007) (lf 8265105198911463276568) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953575607) (lf 936833944576983060) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457315920) (lf 134150485868566) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3293509)) (node (node (lf 417827) (lf 100066161770526) (lf 417827) (lf 417827)) (node (lf 48933166964745) (lf 1130511269615927332) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577798375) (lf 129755526299716) (lf 16577798375) (lf 16577798375)) (lf 3416479)))) (node (node (node (node (lf 1138823) (lf 864774695835664408) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 139648580960286) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 96767425577008) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925227) (lf 15838576728) (lf 1925227) (lf 1925227))) (node (node (lf 13490135177) (lf 1008905283517022260) (lf 13490135177) (lf 13490135177)) (node (lf 1071961176731336846) (lf 7896107283534492270646) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 48933972254741) (lf 78074452492296) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310192311) (lf 1044943972181147718) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 83418980840614172431630340) (lf 1144031966183538774) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 516139) (lf 1130484879725854732) (lf 516139) (lf 516139)) (node (lf 1826971) (lf 675618015336906766) (lf 1826971) (lf 1826971)) (lf 3375389)) (node (node (lf 48932092846089) (lf 7895981168451274506268) (lf 48932092846089) (lf 48932092846089)) (node (lf 1153027620231151792) (lf 1130533258909286422) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1876131) (lf 11006312484) (lf 1876131) (lf 1876131)) (lf 3211609))) (node (node (node (lf 2483134469) (lf 89620667269148) (lf 2483134469) (lf 2483134469)) (node (lf 15637733513) (lf 9371765739143089799212) (lf 15637733513) (lf 15637733513)) (node (lf 59928820162573) (lf 16845045816) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307833233580) (lf 1153018272636338212) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 5167751181) (lf 13087719478) (lf 5167751181) (lf 5167751181)) (node (lf 8929043885775664726162) (lf 1144019866924712000) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 135249057988616) (lf 1761367) (lf 1761367)) (lf 208914994790460)) (node (node (lf 117110136283269) (lf 711652309108768792) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056363) (lf 1130485979371716622) (lf 2056363) (lf 2056363)) (node (lf 6241755165) (lf 1153029266276384782) (lf 6241755165) (lf 6241755165)) (lf 3326245)) (node (node (lf 1302683) (lf 105563585773596) (lf 1302683) (lf 1302683)) (node (lf 125908377215173) (lf 13288824902) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852630117) (lf 129753513033766) (lf 7852630117) (lf 7852630117)) (lf 3195235))) (node (node (node (lf 1006706695) (lf 107212987531294) (lf 1006706695) (lf 1006706695)) (node (lf 1925291) (lf 9371900847131911159852) (lf 1925291) (lf 1925291)) (node (lf 7449665551) (lf 1130533261996294212) (lf 7449665551) (lf 7449665551)) (node (lf 9224480056519836713138) (lf 1153029268558086192) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86871016292486) (lf 12885450816) (lf 86871016292486) (lf 86871016292486)) (node (lf 846776247694688404) (lf 1144030862041055308) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 999917328870719638) (lf 1044909887320686600) (lf 999917328870719638) (lf 999917328870719638)) (lf 17249067233)) (node (node (lf 87421443301523) (lf 100065759117336) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953559197) (lf 9932333076) (lf 12953559197) (lf 12953559197)) (node (lf 8523603999) (lf 747678907909849108) (lf 8523603999) (lf 8523603999)) (lf 3359035)) (node (node (lf 1302559) (lf 774706002426953758) (lf 1302559) (lf 1302559)) (node (lf 963880284776317062) (lf 16510050422) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9003074085041038983332) (lf 13288128568) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3228021))) (node (node (node (lf 13355835527) (lf 954857689941966892) (lf 13355835527) (lf 13355835527)) (node (lf 6936768500368374268044) (lf 7896107282434980642868) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712328) (lf 114359611883600) (lf 1712328) (lf 1712328)) (node (lf 69826975031351) (lf 1153030369411907652) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1225023082331209736) (lf 622627) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 855784546461073558) (lf 137999849668635) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12691792317210438565912) (lf 129751768203276) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3178761)) (node (node (lf 6715326495144419672198) (lf 9371954879332323426328) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564855) (lf 1071941933398343700) (lf 1564855) (lf 1564855)) (node (lf 123709958095056) (lf 7231871356900223533078) (lf 123709958095056) (lf 123709958095056)) (lf 3260743)) (node (node (lf 1466531) (lf 7896071241543333707806) (lf 1466531) (lf 1466531)) (node (lf 44535120437257) (lf 1130533259848810532) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 17181474884) (lf 16040911015) (lf 16040911015)) (lf 3539325))))) (node (node (node (node (node (lf 548869) (lf 3506559) (lf 548869) (lf 548869)) (node (lf 88255274414894044026257412) (lf 109961766567966) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933703852041) (lf 137999849816102) (lf 48933703852041) (lf 48933703852041)) (node (lf 1621353597059760200) (lf 130855172161606) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1677795335) (lf 864790095440904244) (lf 1677795335) (lf 1677795335)) (node (lf 8707709976289488437388) (lf 1144013269854945332) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7718232147) (lf 138004279394392) (lf 7718232147) (lf 7718232147)) (node (lf 17114783987) (lf 9076734940747651481668) (lf 17114783987) (lf 17114783987))) (node (node (lf 14161207443) (lf 139651063988300) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 1130493675550572552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778323) (lf 7674638245168773726220) (lf 778323) (lf 778323)) (lf 3408145)) (node (node (lf 7896026205551422750854) (lf 7084261378811794538524) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17114325151) (lf 16845553686) (lf 17114325151) (lf 17114325151)) (node (lf 942181) (lf 882787996242837526) (lf 942181) (lf 942181)) (lf 3457357))) (node (node (node (lf 1335435) (lf 963859940656201752) (lf 1335435) (lf 1335435)) (node (lf 1499303) (lf 7822230229749414133804) (lf 1499303) (lf 1499303)) (node (lf 1044945627757707400) (lf 96767425839152) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726091) (lf 134155988795496) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597722763) (lf 1144013272338382900) (lf 9597722763) (lf 9597722763)) (node (lf 12953460909) (lf 1144014369366573110) (lf 12953460909) (lf 12953460909)) (node (lf 134704470319301) (lf 675614716802023432) (lf 134704470319301) (lf 134704470319301)) (node (lf 17248985321) (lf 1071971067906162768) (lf 17248985321) (lf 17248985321))) (node (node (lf 117108525670547) (lf 1144037461594194016) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548459) (lf 1130494775330652172) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 9529917454) (lf 1663131) (lf 1663131)) (lf 3522845)) (node (node (lf 84122707067016) (lf 98966515908636) (lf 84122707067016) (lf 84122707067016)) (node (lf 614467) (lf 11007123492) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 129753378816036) (lf 1990891) (lf 1990891)) (lf 3473755))) (node (node (node (lf 9463472261) (lf 10469269532) (lf 9463472261) (lf 9463472261)) (node (lf 96768164659336) (lf 105564659515436) (lf 96768164659336) (lf 96768164659336)) (node (lf 100344827939109294114947084) (lf 134150821412920) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1648386740300103782) (lf 792724797640802342) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 85771370446980) (lf 900825483422752832) (lf 85771370446980) (lf 85771370446980)) (node (lf 64325255864341) (lf 123158187999296) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426781003799) (lf 891787497708126216) (lf 65426781003799) (lf 65426781003799)) (lf 1720444884563640414)) (node (node (lf 7822230220957683957892) (lf 8264916047727113371672) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362575917) (lf 792718756098211854) (lf 4362575917) (lf 4362575917)) (node (lf 123160135106716) (lf 90169885884436) (lf 123160135106716) (lf 123160135106716)) (lf 3326247)) (node (node (lf 10478164980977407000588) (lf 10469605404) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1026930679425286276) (lf 1269848) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6778560549) (lf 107763951239216) (lf 6778560549) (lf 6778560549)) (lf 3178857))) (node (node (node (lf 2617368583) (lf 10940039198) (lf 2617368583) (lf 2617368583)) (node (lf 26941055082509) (lf 139649520484396) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 140754334285892) (lf 1712209) (lf 1712209)) (node (lf 7852433461) (lf 1153056756349190192) (lf 7852433461) (lf 7852433461))) (node (node (lf 5435940873) (lf 963880282359513160) (lf 5435940873) (lf 5435940873)) (node (lf 1098981675319459988) (lf 8265105231896812109908) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 53332287348821) (lf 81373255860236) (lf 53332287348821) (lf 53332287348821)) (lf 3187075)) (node (node (lf 118208171548823) (lf 9371810764144247308312) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564735) (lf 1130494775867523092) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 10066788374) (lf 14967038111) (lf 14967038111)) (lf 3408193)) (node (node (lf 999886538786652302) (lf 7084360459103108497438) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 44535120453701) (lf 747687708499165220) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 16375513144) (lf 7047274535) (lf 7047274535)) (lf 3277175)))) (node (node (node (node (lf 548883) (lf 711652308504789016) (lf 548883) (lf 548883)) (node (lf 12148056197) (lf 1144001175227039774) (lf 12148056197) (lf 12148056197)) (node (lf 114912455614661) (lf 936839992360697894) (lf 114912455614661) (lf 114912455614661)) (node (lf 197919140266056) (lf 13959364688) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 9740205143286557491204) (lf 900818886352986164) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16040468623) (lf 8265105214304626065460) (lf 16040468623) (lf 16040468623)) (node (lf 14295916691) (lf 1130537662458789992) (lf 14295916691) (lf 14295916691)) (node (lf 17114783959) (lf 1107993268392230980) (lf 17114783959) (lf 17114783959))) (node (node (lf 29139004465171) (lf 1144030864524427348) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737953542169) (lf 1130512367248523272) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810643) (lf 936825694213242892) (lf 1810643) (lf 1810643)) (lf 3195157)) (node (node (lf 48929945346069) (lf 9371657643955939688476) (lf 48929945346069) (lf 48929945346069)) (node (lf 1441187619047702584) (lf 85222217941014) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843843) (lf 1153030366324899862) (lf 843843) (lf 843843)) (lf 3408207))) (node (node (node (lf 7158066364012550996100) (lf 13087473688) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282290311) (lf 9371756731943835041836) (lf 12282290311) (lf 12282290311)) (node (lf 630859) (lf 1130537658700693552) (lf 630859) (lf 630859)) (node (lf 7315742765) (lf 135255768875116) (lf 7315742765) (lf 7315742765))) (node (node (lf 7453250302387237781643) (lf 900827140072210486) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 117659958689846) (lf 3691421747) (lf 3691421747)) (node (lf 121510330671253) (lf 107761266884616) (lf 121510330671253) (lf 121510330671253)) (node (lf 17181884648) (lf 8781695128555888640080) (lf 17181884648) (lf 17181884648))) (node (node (lf 117108525703317) (lf 17047249022) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564843) (lf 137998105247756) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 9530179598) (lf 6510321741) (lf 6510321741)) (lf 3473695)) (node (node (lf 10268868744) (lf 7896026204447548293148) (lf 10268868744) (lf 10268868744)) (node (lf 1663171) (lf 11812429872) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 17181212708) (lf 1990819) (lf 1990819)) (lf 3375457))) (node (node (node (lf 10000375941) (lf 774706001822973982) (lf 10000375941) (lf 10000375941)) (node (lf 127555161325704) (lf 9371846803936382615596) (lf 127555161325704) (lf 127555161325704)) (node (lf 7449747527) (lf 891820488761327684) (lf 7449747527) (lf 7449747527)) (node (lf 7986913395) (lf 882796792335859750) (lf 7986913395) (lf 7986913395))) (node (node (lf 94568470126724) (lf 954868685058244672) (lf 94568470126724) (lf 94568470126724)) (node (lf 99517816152213) (lf 1144024264971223112) (lf 99517816152213) (lf 99517816152213)) (node (lf 103366625961301253300994070) (lf 1153029265873731592) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 141304358887647)) (node (node (lf 17044108140551) (lf 98966247473176) (lf 17044108140551) (lf 17044108140551)) (node (lf 4094074909) (lf 891797947900542990) (lf 4094074909) (lf 4094074909)) (node (lf 8523620447) (lf 114359142055956) (lf 8523620447) (lf 8523620447)) (lf 3457325)) (node (node (lf 103914386137229) (lf 8265105201110486532124) (lf 103914386137229) (lf 103914386137229)) (node (lf 5839069255) (lf 15838961772) (lf 5839069255) (lf 5839069255)) (node (lf 15638241445) (lf 127555160834096) (lf 15638241445) (lf 15638241445)) (lf 3342697))) (node (node (node (lf 4765048839) (lf 1144001175226966046) (lf 4765048839) (lf 4765048839)) (node (lf 90673421184014633310388236) (lf 100067638165556) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6510223433) (lf 1130531063107223622) (lf 6510223433) (lf 6510223433)) (node (lf 16443547861) (lf 140750642249784) (lf 16443547861) (lf 16443547861))) (node (node (lf 5436219405) (lf 1144024267454660680) (lf 5436219405) (lf 5436219405)) (node (lf 65424767508503) (lf 123159664394326) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287348761) (lf 96766418878476) (lf 53332287348761) (lf 53332287348761)) (lf 3293443)) (node (node (lf 100615985488019) (lf 10201169944) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309023) (lf 137998641856532) (lf 4228309023) (lf 4228309023)) (node (lf 12986944728738600517712) (lf 10067050518) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522881)) (node (node (lf 303139) (lf 819741998700740638) (lf 303139) (lf 303139)) (node (lf 48933703852103) (lf 90170355810340) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798663) (lf 114362363281476) (lf 7986798663) (lf 7986798663)) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 819744752580083736) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 117658348077086) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614601) (lf 1130534359494672422) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241481) (lf 135253889826896) (lf 15638241481) (lf 15638241481))) (node (node (lf 10268778629) (lf 954862087988478004) (lf 10268778629) (lf 10268778629)) (node (lf 1071961176731369638) (lf 864791189114060854) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1744981) (lf 1130538762775740532) (lf 1744981) (lf 1744981)) (node (lf 16577650871) (lf 8560226107782356140102) (lf 16577650871) (lf 16577650871))) (node (node (lf 46732801155093) (lf 14362894422) (lf 46732801155093) (lf 46732801155093)) (node (lf 499755) (lf 1130537656016338952) (lf 499755) (lf 499755)) (node (lf 1827027) (lf 140746884317196) (lf 1827027) (lf 1827027)) (lf 3326231)) (node (node (lf 31337759285257) (lf 7379472334386467536924) (lf 31337759285257) (lf 31337759285257)) (node (lf 141300197744817) (lf 1130517865746268182) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925349) (lf 140747555405846) (lf 1925349) (lf 1925349)) (lf 3408215))) (node (node (node (lf 2483101701) (lf 810737553593761820) (lf 2483101701) (lf 2483101701)) (node (lf 15637733541) (lf 7896026213243641315372) (lf 15637733541) (lf 15637733541)) (node (lf 128656485138570) (lf 138001997414456) (lf 128656485138570) (lf 128656485138570)) (node (lf 130307833233580) (lf 135256305746036) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1946263557) (lf 963870381587324982) (lf 1946263557) (lf 1946263557)) (node (lf 16308936883) (lf 954868679756578880) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269653364884) (lf 127552476479496) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2056427)) (node (node (lf 99516339626117) (lf 8264843990133075312664) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466523) (lf 698139315632504846) (lf 1466523) (lf 1466523)) (node (lf 761941) (lf 135249460641806) (lf 761941) (lf 761941)) (lf 3195173)) (node (node (lf 221203) (lf 7822284264148849655836) (lf 221203) (lf 221203)) (node (lf 97926681115943860034904130) (lf 13153894427) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852597349) (lf 114360350015526) (lf 7852597349) (lf 7852597349)) (lf 3514795))) (node (node (node (lf 13221666949) (lf 864777994370547742) (lf 13221666949) (lf 13221666949)) (node (lf 11611234443) (lf 1144008871808434220) (lf 11611234443) (lf 11611234443)) (node (lf 5033746447) (lf 138001863344196) (lf 5033746447) (lf 5033746447)) (node (lf 16577880275) (lf 140748629147686) (lf 16577880275) (lf 16577880275))) (node (node (lf 253967) (lf 963877535526600768) (lf 253967) (lf 253967)) (node (lf 134702859460773) (lf 139651399532616) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804116164759) (lf 936823495189987336) (lf 135804116164759) (lf 135804116164759)) (lf 9445881521099733975230)) (node (node (lf 30238650327059) (lf 819738700165857304) (lf 30238650327059) (lf 30238650327059)) (node (lf 499741) (lf 1130534357884059662) (lf 499741) (lf 499741)) (node (lf 6376054815) (lf 134150351650836) (lf 6376054815) (lf 6376054815)) (lf 3178809)) (node (node (lf 990895282651873428) (lf 139648446742556) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 127008023060679) (lf 16375832692) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547845) (lf 135251742343216) (lf 16443547845) (lf 16443547845)) (lf 3285391))) (node (node (node (lf 13355786375) (lf 94568939356204) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577765) (lf 105565196386356) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510223437) (lf 1130537660177088582) (lf 6510223437) (lf 6510223437)) (node (lf 2023543) (lf 140751447654456) (lf 2023543) (lf 2023543))) (node (node (lf 10035389090457404407816) (lf 116553870311491) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 93696104730988573316399126) (lf 137998641618964) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48933972287513) (lf 114358605185036) (lf 48933972287513) (lf 48933972287513)) (lf 3482023)) (node (node (lf 118208171532423) (lf 117657945423896) (lf 118208171532423) (lf 118208171532423)) (node (lf 1581247) (lf 137998642118676) (lf 1581247) (lf 1581247)) (node (lf 1585320401323098192) (lf 135249997512726) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3342661)) (node (node (lf 1351843) (lf 9371765731446508404766) (lf 1351843) (lf 1351843)) (node (lf 57729259986953) (lf 891802896575283236) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 130855037943876) (lf 15638257863) (lf 15638257863)) (lf 3441021)))) (node (node (node (node (lf 1204359) (lf 878307490654584856) (lf 1204359) (lf 1204359)) (node (lf 1324087979878400006) (lf 6715425585324827770924) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 128106595131529) (lf 138000520904752) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 15972810840) (lf 7449976939) (lf 7449976939))) (node (node (lf 900803497552822404) (lf 1008913530995081268) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1071961176328683662) (lf 109963377180726) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 64327403610133) (lf 81372987424776) (lf 64327403610133) (lf 64327403610133)) (node (lf 9372058511608756486326) (lf 140750776631366) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 86321931657363) (lf 15033172003) (lf 86321931657363) (lf 86321931657363)) (node (lf 516123) (lf 1130485979237498892) (lf 516123) (lf 516123)) (node (lf 1728715) (lf 1153003977508569102) (lf 1728715) (lf 1728715)) (lf 3391773)) (node (node (lf 10330573011789929414664) (lf 94568469331996) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140750441922736) (lf 1130534358420930582) (lf 140750441922736) (lf 140750441922736)) (node (lf 1925351) (lf 108862657576996) (lf 1925351) (lf 1925351)) (lf 3277145))) (node (node (node (lf 4630618117) (lf 85767007789084) (lf 4630618117) (lf 4630618117)) (node (lf 11879620745) (lf 864785691555921964) (lf 11879620745) (lf 11879620745)) (node (lf 59928551661581) (lf 127553751547960) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906668716) (lf 140748494667812) (lf 15906668716) (lf 15906668716))) (node (node (lf 42334217805837) (lf 1144014371850010678) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 116561118134336) (lf 1482805) (lf 1482805)) (node (lf 65426915254343) (lf 17180983304) (lf 65426915254343) (lf 65426915254343)) (lf 208914994659388)) (node (node (lf 6641530511650192507012) (lf 8264852997332330070040) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2056347) (lf 10403037198) (lf 2056347) (lf 2056347)) (node (lf 761885) (lf 936826793724870670) (lf 761885) (lf 761885)) (lf 3162407)) (node (node (lf 1269907) (lf 9371810766343270563868) (lf 1269907) (lf 1269907)) (node (lf 117111478853765) (lf 16845946950) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 130853024677926) (lf 7315693637) (lf 7315693637)) (lf 3228003))) (node (node (node (lf 1543577607) (lf 963859941058854942) (lf 1543577607) (lf 1543577607)) (node (lf 15771984011) (lf 8265105209906579554348) (lf 15771984011) (lf 15771984011)) (node (lf 12322920488879407054918) (lf 1071964473856475204) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 2007157) (lf 936845485422542896) (lf 2007157) (lf 2007157))) (node (node (lf 1006739465) (lf 13087801408) (lf 1006739465) (lf 1006739465)) (node (lf 1098981675319574692) (lf 1008923970718318668) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1108007568553951382) (lf 1107960283043397640) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17249067201)) (node (node (lf 100615582834835) (lf 9371765728147973521432) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685058221) (lf 10403086356) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 1153035863748902932) (lf 15101321431) (lf 15101321431)) (lf 3391803)) (node (node (lf 10551960965571011592206) (lf 8264916051025648255006) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1035937878814244998) (lf 16846340214) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892455) (lf 13959299128) (lf 1892455) (lf 1892455)) (lf 3277173))) (node (node (node (lf 11208417415) (lf 11544059948) (lf 11208417415) (lf 11208417415)) (node (lf 8707709976289488486564) (lf 109963242962996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1835217) (lf 138002668650576) (lf 1835217) (lf 1835217)) (node (lf 13798732086116386390102) (lf 936856480538820676) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1543675923) (lf 1335372) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974220161190) (lf 138005084799003) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12691760790363645214744) (lf 134149814779916) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3211529)) (node (node (lf 7895918115861830975622) (lf 139648178307096) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819292319) (lf 1130534358286712852) (lf 12819292319) (lf 12819292319)) (node (lf 140752589668572) (lf 7305658333195195957270) (lf 140752589668572) (lf 140752589668572)) (lf 3293511)) (node (node (lf 1351717) (lf 8265006123018195828766) (lf 1351717) (lf 1351717)) (node (lf 57730333745221) (lf 1071946881670430756) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781959) (lf 114362497499206) (lf 16577781959) (lf 16577781959)) (lf 3359103))))) (node (node (node (node (node (lf 286727) (lf 3539327) (lf 286727) (lf 286727)) (node (lf 12148121765) (lf 954849988058906654) (lf 12148121765) (lf 12148121765)) (node (lf 57729796874249) (lf 1130511269750145062) (lf 57729796874249) (lf 57729796874249)) (node (lf 197919140266084) (lf 134153707094086) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 4899020807) (lf 878307492533633076) (lf 4899020807) (lf 4899020807)) (node (lf 11879669903) (lf 7896161325630509187124) (lf 11879669903) (lf 11879669903)) (node (lf 5839151123) (lf 138004547862616) (lf 5839151123) (lf 5839151123)) (node (lf 16577880279) (lf 1153035866970128452) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161436819) (lf 14228414548) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558581) (lf 1130494775062216712) (lf 35737953558581) (lf 35737953558581)) (node (lf 778315) (lf 9002803818478277361676) (lf 778315) (lf 778315)) (lf 3457297)) (node (node (lf 1253401) (lf 711654508132024348) (lf 1253401) (lf 1253401)) (node (lf 1581121) (lf 738675561106538518) (lf 1581121) (lf 1581121)) (node (lf 827459) (lf 1153029266813255702) (lf 827459) (lf 827459)) (lf 3490125))) (node (node (node (lf 1597579) (lf 963853888912908312) (lf 1597579) (lf 1597579)) (node (lf 1368199) (lf 7896017206044386557996) (lf 1368199) (lf 1368199)) (node (lf 1044949476249747592) (lf 138000521166896) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943819) (lf 135255500439656) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476770955) (lf 1144013269854871604) (lf 11476770955) (lf 11476770955)) (node (lf 1581233) (lf 116560447045686) (lf 1581233) (lf 1581233)) (node (lf 117112149942421) (lf 91268592222216) (lf 117112149942421) (lf 117112149942421)) (node (lf 140753999134952) (lf 1107999865461997648) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 117110136283283) (lf 17046683683) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548443) (lf 1130500272888872972) (lf 1548443) (lf 1548443)) (node (lf 9224371956932425629850) (lf 107761669537806) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3359007)) (node (node (lf 10268885140) (lf 9371756723147742019612) (lf 10268885140) (lf 10268885140)) (node (lf 680003) (lf 16845668388) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 130852890460196) (lf 1925315) (lf 1925315)) (lf 3490139))) (node (node (node (lf 10000343173) (lf 10940022812) (lf 10000343173) (lf 10000343173)) (node (lf 127555161342116) (lf 9371810775139363586092) (lf 127555161342116) (lf 127555161342116)) (node (lf 100344827939107644646129676) (lf 138005084799032) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114718443) (lf 9076590809066900946982) (lf 17114718443) (lf 17114718443))) (node (node (lf 94567463469188) (lf 105564055633984) (lf 94567463469188) (lf 94567463469188)) (node (lf 64324987297813) (lf 9371954901322555981888) (lf 64324987297813) (lf 64324987297813)) (node (lf 52232641372183) (lf 7674728314962298044424) (lf 52232641372183) (lf 52232641372183)) (lf 1720444884563509310)) (node (node (lf 7822230220957885309060) (lf 94568200896536) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362575901) (lf 85221681070094) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 9932570644) (lf 1826911) (lf 1826911)) (lf 3244331)) (node (node (lf 10478164998020038606868) (lf 1144000075715411996) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8412670170696942895236) (lf 2056280) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 108863462883376) (lf 15906709733) (lf 15906709733)) (lf 3211625))) (node (node (node (lf 4764852231) (lf 10603749406) (lf 4764852231) (lf 4764852231)) (node (lf 59926672416805) (lf 7084369478396991160372) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436448841) (lf 1130517868967493702) (lf 5436448841) (lf 5436448841)) (node (lf 13724904574675183108148) (lf 891820483057057848) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 5436219407) (lf 963880284506996808) (lf 5436219407) (lf 5436219407)) (node (lf 1499191) (lf 117661971955796) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 82472767504396) (lf 48934106603593) (lf 48934106603593)) (lf 3227907)) (node (node (lf 100615582834823) (lf 7822320290746845429784) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362592311) (lf 792718756500865044) (lf 4362592311) (lf 4362592311)) (node (lf 17114587295) (lf 107762206408726) (lf 17114587295) (lf 17114587295)) (lf 3440961)) (node (node (lf 999903581552459926) (lf 810734799445983262) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 48933166964805) (lf 1130494776941264932) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986864231) (lf 16509747256) (lf 7986864231) (lf 7986864231)) (lf 3342711)))) (node (node (node (node (lf 77978150488493595035746308) (lf 774708756306296856) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369412773) (lf 116558836432926) (lf 15369412773) (lf 15369412773)) (node (lf 128106595147973) (lf 137999850078246) (lf 128106595147973) (lf 128106595147973)) (node (lf 197919140249672) (lf 127557308317776) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 10268778631) (lf 98966985867316) (lf 10268778631) (lf 10268778631)) (node (lf 16040419471) (lf 117659824472116) (lf 16040419471) (lf 16040419471)) (node (lf 16309215443) (lf 1130538761970434152) (lf 16309215443) (lf 16309215443)) (node (lf 17114783927) (lf 140750642413636) (lf 17114783927) (lf 17114783927))) (node (node (lf 46732801122323) (lf 1008923970718318627) (lf 46732801122323) (lf 46732801122323)) (node (lf 1405154423445291032) (lf 137997836812296) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1810635) (lf 8560226075896518934540) (lf 1810635) (lf 1810635)) (lf 3277077)) (node (node (lf 31337759301641) (lf 6641602571436743295004) (lf 31337759301641) (lf 31337759301641)) (node (lf 1441187619047702576) (lf 137998776074262) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 942147) (lf 936831191771381782) (lf 942147) (lf 942147)) (lf 3457359))) (node (node (node (lf 1089541) (lf 1144003925751349272) (lf 1089541) (lf 1089541)) (node (lf 15503646887) (lf 7084369473998944649260) (lf 15503646887) (lf 15503646887)) (node (lf 876619) (lf 1130538758212337712) (lf 876619) (lf 876619)) (node (lf 7315497005) (lf 17181802604) (lf 7315497005) (lf 7315497005))) (node (node (lf 1155085) (lf 100060658950198) (lf 1155085) (lf 1155085)) (node (lf 7717969971) (lf 123157516910646) (lf 7717969971) (lf 7717969971)) (node (lf 134704470204565) (lf 108860778528776) (lf 134704470204565) (lf 134704470204565)) (node (lf 17181868264) (lf 1153055658985029712) (lf 17181868264) (lf 17181868264))) (node (node (lf 99516071190661) (lf 6346382606463792283672) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564827) (lf 1130533258238197772) (lf 1564827) (lf 1564827)) (node (lf 794717) (lf 127552879132686) (lf 794717) (lf 794717)) (lf 3490079)) (node (node (lf 1269787) (lf 8264961085922410414108) (lf 1269787) (lf 1269787)) (node (lf 1728707) (lf 16845766704) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 96768163708966) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408225))) (node (node (node (lf 11074117765) (lf 810737553727979550) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 954857684640301100) (lf 1400875) (lf 1400875)) (node (lf 5436399631) (lf 1130512371275055172) (lf 5436399631) (lf 5436399631)) (node (lf 16577896691) (lf 1153029267886997542) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171471) (lf 954868679756505152) (lf 1171471) (lf 1171471)) (node (lf 134702322573477) (lf 116561655005256) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038939215151126) (lf 7674737322161552801800) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140204310388959)) (node (node (lf 30238650343447) (lf 9371756720948718764056) (lf 30238650343447) (lf 30238650343447)) (node (lf 499765) (lf 85221681332238) (lf 499765) (lf 499765)) (node (lf 6510338079) (lf 9932832788) (lf 6510338079) (lf 6510338079)) (lf 3424565)) (node (node (lf 121506572181645) (lf 117658213859356) (lf 121506572181645) (lf 121506572181645)) (node (lf 6912925767) (lf 16846258284) (lf 6912925767) (lf 6912925767)) (node (lf 16443613413) (lf 129754184122416) (lf 16443613413) (lf 16443613413)) (lf 3244397))) (node (node (node (lf 9597689991) (lf 810742501865848876) (lf 9597689991) (lf 9597689991)) (node (lf 90673421238059478307651596) (lf 7379562419573154644020) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 663625) (lf 1130533262130511942) (lf 663625) (lf 663625)) (node (lf 16443547829) (lf 936857579513495608) (lf 16443547829) (lf 16443547829))) (node (node (lf 5436219401) (lf 1144024264971190339) (lf 5436219401) (lf 5436219401)) (node (lf 65424633159703) (lf 9371954913417183887446) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106505241) (lf 9395699724) (lf 48934106505241) (lf 48934106505241)) (lf 3350935)) (node (node (lf 118208171532435) (lf 1143997876692156440) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341879) (lf 882790749048438804) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457348696) (lf 127553416003606) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3547567)) (node (node (lf 319523) (lf 7896026205547059920926) (lf 319523) (lf 319523)) (node (lf 57729796874311) (lf 137999715598372) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798631) (lf 13154058308) (lf 7986798631) (lf 7986798631)) (lf 3375485)))) (node (node (node (node (lf 1335429) (lf 819738699561877528) (lf 1335429) (lf 1335429)) (node (lf 125906229436549) (lf 9371909846634584522782) (lf 125906229436549) (lf 125906229436549)) (node (lf 128106595147913) (lf 1130537658029604902) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908965) (lf 17181573200) (lf 1908965) (lf 1908965))) (node (node (lf 110511187370117) (lf 963869287243235380) (lf 110511187370117) (lf 110511187370117)) (node (lf 1071953479747289230) (lf 7822284278442500816950) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 64327135158341) (lf 76974940848136) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204310421687) (lf 9076734941847163109446) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 46732801187861) (lf 1144031964036055126) (lf 46732801187861) (lf 46732801187861)) (node (lf 499739) (lf 1130538755527983112) (lf 499739) (lf 499739)) (node (lf 1827019) (lf 81373390077966) (lf 1827019) (lf 1827019)) (lf 3408153)) (node (node (lf 48929945329673) (lf 774704902915325980) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115624304816) (lf 137998776336406) (lf 106115624304816) (lf 106115624304816)) (node (lf 1990885) (lf 91270471270436) (lf 1990885) (lf 1990885)) (lf 3424599))) (node (node (node (lf 4630585349) (lf 819744752848519196) (lf 4630585349) (lf 4630585349)) (node (lf 11879637129) (lf 8264961094718503436332) (lf 11879637129) (lf 11879637129)) (node (lf 59928820162629) (lf 114359611818040) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307833233580) (lf 17181884534) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 3020136461) (lf 12215148598) (lf 3020136461) (lf 3020136461)) (node (lf 12282388627) (lf 1008911876090331200) (lf 12282388627) (lf 12282388627)) (node (lf 1098995421161226388) (lf 129751499767816) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 7852630109)) (node (node (lf 117108525670533) (lf 85772107743256) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056371) (lf 1130484879860072462) (lf 2056371) (lf 2056371)) (node (lf 6241820701) (lf 17181032462) (lf 6241820701) (lf 6241820701)) (lf 3260709)) (node (node (lf 221195) (lf 7896071240443822080028) (lf 221195) (lf 221195)) (node (lf 97926681079912863791333380) (lf 13154607172) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 11140792358) (lf 7047258181) (lf 7047258181)) (lf 3539297))) (node (node (node (lf 13221798021) (lf 900806791725080606) (lf 13221798021) (lf 13221798021)) (node (lf 15772000427) (lf 8265096202707324796972) (lf 15772000427) (lf 15772000427)) (node (lf 7449698319) (lf 1044942876092203076) (lf 7449698319) (lf 7449698319)) (node (lf 16577880243) (lf 1107982273275691056) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671480971) (lf 1008911880586788928) (lf 10671480971) (lf 10671480971)) (node (lf 134702859460757) (lf 1008922871206674508) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116066455) (lf 8560226073697495678984) (lf 135804116066455) (lf 135804116066455)) (lf 9445881521099197104318)) (node (node (lf 47832447049751) (lf 7822239225953552613400) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953559221) (lf 698140415546802196) (lf 12953559221) (lf 12953559221)) (node (lf 1040479) (lf 135249863294996) (lf 1040479) (lf 1040479)) (lf 3211577)) (node (node (lf 990895282651873420) (lf 6641602572536254922782) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 118210990497927) (lf 16846323828) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547813) (lf 17181311024) (lf 16443547813) (lf 16443547813)) (lf 3482023))) (node (node (node (lf 10134610055) (lf 94563100811308) (lf 10134610055) (lf 10134610055)) (node (lf 130304007577741) (lf 9371810779537410097204) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510223433) (lf 1130538759688732742) (lf 6510223433) (lf 6510223433)) (node (lf 69826975260759) (lf 7674737355146901635140) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1225023082331226124) (lf 116561319460940) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 135801968418967) (lf 137998775836694) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287234073) (lf 9395961868) (lf 53332287234073) (lf 53332287234073)) (lf 3514795)) (node (node (lf 118209782210711) (lf 9371909843336049639448) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953575583) (lf 1130531059751780372) (lf 12953575583) (lf 12953575583)) (node (lf 141302345490641) (lf 17181098006) (lf 141302345490641) (lf 141302345490641)) (lf 3162439)) (node (node (lf 1368227) (lf 864777994974527518) (lf 1368227) (lf 1368227)) (node (lf 48933703852101) (lf 1130512369127571492) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577847527) (lf 134153572876356) (lf 16577847527) (lf 16577847527)) (lf 3473789)))) (node (node (node (node (lf 1335431) (lf 89620398833688) (lf 1335431) (lf 1335431)) (node (lf 1324114369164140578) (lf 7084360466799689891884) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 128107132035209) (lf 882802294390292528) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742763) (lf 16375513176) (lf 7315742763) (lf 7315742763))) (node (node (lf 1138699) (lf 12080930868) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 954863182198439990) (lf 1450033) (lf 1450033)) (node (lf 64327135043605) (lf 82472499068936) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249001717) (lf 1153055658313941062) (lf 17249001717) (lf 17249001717))) (node (node (lf 99516071190675) (lf 15033720928) (lf 99516071190675) (lf 99516071190675)) (node (lf 11584834534455200006170) (lf 10403020812) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056403) (lf 90169483231246) (lf 2056403) (lf 2056403)) (lf 3440925)) (node (node (lf 10330573028832560988180) (lf 9371720694350722990108) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 140750441906352) (lf 1130537656955863062) (lf 140750441906352) (lf 140750441906352)) (node (lf 1990887) (lf 114360215797796) (lf 1990887) (lf 1990887)) (lf 3359067))) (node (node (node (lf 2483200005) (lf 107212853313564) (lf 2483200005) (lf 2483200005)) (node (lf 15637815461) (lf 7822284272944942678060) (lf 15637815461) (lf 15637815461)) (node (lf 100344827939109294114947140) (lf 138004279394360) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 1153029267752779812) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049483) (lf 1144014369366499382) (lf 95118293049483) (lf 95118293049483)) (node (lf 64324987412501) (lf 9371900858127027437632) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106488855) (lf 1153011673687425032) (lf 48934106488855) (lf 48934106488855)) (lf 208914457788476)) (node (node (lf 7822122132367603810436) (lf 86871619387416) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9224227824150015983770) (lf 738675560569667598) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305045) (lf 8560226076996030562318) (lf 15101305045) (lf 15101305045)) (lf 3211559)) (node (node (lf 1269899) (lf 7822320292945868685340) (lf 1269899) (lf 1269899)) (node (lf 125907571875973) (lf 13959913552) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693605) (lf 135251071254566) (lf 7315693605) (lf 7315693605)) (lf 3260771))) (node (node (node (lf 2617319431) (lf 963857187447791646) (lf 2617319431) (lf 2617319431)) (node (lf 1417261) (lf 117659287601196) (lf 1417261) (lf 1417261)) (node (lf 12322848423588385046542) (lf 1130534361507938372) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 7852679253) (lf 8707800048277673082928) (lf 7852679253) (lf 7852679253))) (node (node (lf 3288457229) (lf 1144019869408149568) (lf 3288457229) (lf 3288457229)) (node (lf 1098981675319574676) (lf 14362001484) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1108003719927611542) (lf 140746615881736) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141304358772929)) (node (node (lf 118207768879251) (lf 864774696439644184) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685058205) (lf 16845537300) (lf 12685058205) (lf 12685058205)) (node (lf 17114603743) (lf 90170020102166) (lf 17114603743) (lf 17114603743)) (lf 3506491)) (node (node (lf 10551960982613777399830) (lf 94568603549726) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8486466154191170060422) (lf 2097179) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449944167) (lf 720952) (lf 7449944167) (lf 7449944167)) (lf 3162487))) (node (node (node (lf 13355901063) (lf 11543273516) (lf 13355901063) (lf 13355901063)) (node (lf 8707655931444491223180) (lf 9371846808334429126708) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15034097864) (lf 1130537660848177232) (lf 15034097864) (lf 15034097864)) (node (lf 13798732086116386258998) (lf 8560226106682844512324) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 10134659219) (lf 622659) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220161174) (lf 1130485978969063432) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12691792317210438467608) (lf 135249326424076) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3293449)) (node (node (lf 7896026205551489900690) (lf 6346391615862070296604) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 17114325175) (lf 1130537656821645332) (lf 17114325175) (lf 17114325175)) (node (lf 140752589668560) (lf 792716001547780118) (lf 140752589668560) (lf 140752589668560)) (lf 3424585)) (node (node (lf 10773348927599370608674) (lf 105563719991326) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 48933166948361) (lf 1130537657895387172) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781927) (lf 13288276038) (lf 16577781927) (lf 16577781927)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p29094 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fc0be4fdd8ec21f327edc46b15c108060f6803b04d608027ecc0ff02853f5e09c82de9fab02940634105837604142934fc9824a3f227e9c6e10afd3f461d4853f07911606154839c8aff1604285857e9f9f0bcc7e6c8030ea71fa43a94fcb875217541e48543095e0e4a7e4c5430725075e0dc81d69f8f15842bd4fc5814a03127e1c1bf03720312245c48b0cb53f063e387d98fda1f627dfc0a501b53ef60fc825500593eee17582229f730dd41cb4fb7803e16ba7dac3a300da0f4a7d9c7370fbb1f543ee4fb185620cfa2fdc1f70bf616ba7d7cee10df5326607680ef19313eb60fa85ae8e6b1cd47d5c7ed0df93ea630482211f4f3b843e24fa58eee1fac37d4fa3803a008c06d4fa1988e0b045bf47f18fea1e463f487908cab16bc35986550a4d1bc63f886f10f5e15ba35cc52f0d710ede1d083b69f3f1fac3bb4f9d83da08027cdc07101393e66123824d044e02727cac6b31f293e5e1d085b707f20eda7cac6510a4d3e4e16085b9007e080a7c8c5b707fa182a7c7c30f0e7a1fac3aa4f8d9f1a03b406f8d2a9f1b338c0738cf49f1703fc09f4f898702079a7c3c42d0a5a11027c2c1650aca07aa066c567070a1b5a064c0c900260332773c37d1dcd37466e8856e9f0706cc1b6814f03bd3e061a9862f0d7d3d4e1a4852f0a923c3e2b88dd1871e140e3d987b50ed5079e0dd81e68893157c6e844438886140c2244dd18d621b7c1bc86d6873f133c379872a83d3144c28581e8828f06c42b7849d038d05060a08015028d0e761cf83210739372e02a83c29b7b189c21a4dbb8152031a1f0c07f07c136e62b88d618d9234be3fe87ac9a430a9478747198fd21c621f0c3ab09ae17f41f044ff87061b62043c5cb0781001e02f806100b603a40038dba810b16e4100400781d2017402f805b1ac2001c074805f00b602140438d21051a36f2043c28b051234ca042cd231b5e0a446e8400781d203ac02f805b000e372469582891b69001e02f805b00b2372c00380851ed236e2042c289047234ba003cdcb01d20214043805f00b6001c27f8f53081a11ea003c2890c0201647a8840d1a4e001c1188d1e9b9703a402f80591b5e18047a8840d1b963712255c37f0da5129625284ab0a4d3d962ef860c801300240008f649eff19c43554f7d85620bf27bdc05502853c9e7b587569b8f008c0be479d8fd61f12375c6eb0f3a13f236cc6b10db11d663ea87589ac334646b082891ac536ee6948dc7051236ca27fc0591b6e3da46dc83ab1b7636f42fc83e109ae13fc2f08dbe9b7701647b48db90bbe0eac27f83e10b2616742fe8dbf1e4e10f40038dbb1b2e09d431b44ff80b23da46dc85b7097613fa7bcc40d1ea1372e30083ab01d20214043805b00b2348c1488f6907c237446e684bb0b6e177c6e584ff89fe182a7bbc56908f93dd61d481f500ae00b27b9c40f1ecd3dc62e883c896ab3dbc305470d8fda1c325a9cb5516a6149a7b7cf6b0f8d3db62ec805707891dce3d587728f371e6c7b5c7ed0e6913fe3e486eb08fa1e742b484fe9ed3104c7b3c5f51ea13cee24d89668e77014c16c8142800f177c2db800700023cec30580bb0f9a0804377c6ef0e7502b60df80ac9ecb16dc3058f2307713d8e05c80bb13393d863ea879c9ebf02ac06d4f5d87560f6a7a8c3ab07b92d161d58f508ca73c845a242cf859e175c32986729e93082401646f98e6215c437c87b68e4f3d243934f5b8c7e0a627acc45f1eaf1bd43964f558c46192a793c5e11e4d3d4e6938dc5051236c27a8c60107b93d3e07f817a8e4715043914f4d84a60a8c14c4f4b86c207527a4c7ff0f593d1e09b812500593d160908131005907562a181d49e8717f47a0c3ab07c13cfe1d5860107c13cf61ac83989e77177c7934f3383723cca3c5c7ff0f151c3e3ea870e8f9f1f8c3e74f398fda1dc279bc7ad0f271ffc3c9478f8e3a1eba37ac6f50f1d3cd676987ae8f331ed43cc46f38de61e5a799c35b03ad3cc63b987ab0e713cbe1ac8f089e5b18642144f2b8ee21fb43cd4f298e9e1fa438f46d38d621b4a793c009000216dc1db8f258c163c8e3b887ed0f8d3c860dd81bf01b53c7e15383969e3b1d3c3f487f49e37094c14a4f198b3e16943254f178b2616543254f158dee1fe2789c0af0c563c22788c7fd0fdd3c3e1ac83969e1b0c14199829c9e1707e40fd833e9e13094c1404eeb86ce3baa783cef307193c163b2871d8fe61c72781c20706ba09ea780c0d903d1041608281e69dff0eb41d785269dfb120c2674efb8216197425a4ef985623bde129835d067d3bd60d8853d038d3bce76987649de30d7c777c12b07253bb60eb81d306be050a775c2ad05e53ba629e86bc9dcf06ec0b181e69dcb17541e34ee38e663b863f5873c9dbf201c1c5876d8df21db23dcc5570d911b9637287b90b213b760478edb82ce06aa76cc0ff00593b5e0dd81e89dab122425a4ed38fe61fc2768c06f01b53b3e3b18ecd8ffe1c9a765c8050e5f1ed439747fd8ffe1ff2764c0af05013b1e1ae827c9d8b0e3c761c7fd0ffe1d8a391c36103ad1bde37b87229d8306c405b81c91d7f03dc75ec71d0fe61c1275dc54b0ae107560dc812d03a90e4e0dc81d487230e4c18983909d7306c42988347038d3ade0d9854f06d2077a2bac09b035915ce2ba85010ae53ad6185836707213ace31483390a4d) (ReplayFast.packedGroup 6 0x16dc02087c71e720ee2826c06520c541062db8608a0434084381501988723e5a808c44f1b39403e0328eeca013158476b50038dc20e727f5c439007a16dc7928f969fcf15040e94f878a2a12d2387c5b30c0d003e387800e9e0317d41ef41478a62051a776c5e520113bae02f90029d830fd48074eb383723f9a3ffc1b91dd91fce1a88ec08fd317947d447e58bca41b23f1c05f20a11f5e03690408fab0d4c7f547c38d6a3aca3e0c07d20e91efe1f8905a82b30bac0ac458980d216223dec3a920311ed61d1901083db01b4826408583da02123d9c4691f0d071e0d881c683c306cc0f041ff83da07fa102c1ed0409080e0f68202839306c40e441cb8362072a0e1c1b1038507160d881c4876b0e841da47ab860e3baa0efc1b303bd07760d981dc843b07bc10e43d387460f4a10fc1ef043d1dbe1c08f008e631dbc39847258ede1c92384c76f0e111d763da875c8f0f1ed43d947618f6a1e1a374c7610dd11c063b087008ddb1eac376477d8f561df23c2c7d70f091c1e3eb87068eff1fa43bf474f8fd21d3a3a5c7f30e951d263f9874881471fcc05147838fe61e0a3afc7ff0ebd1d463ff87508f531f543f247478fc61d1a2c8c7c30b211e9e3e085908f4b1efc2c847a38f7a1642284c7a90a111e863d185088f3f1e94284475f8f3e14223aec7a70a111d2e3d08508863f1d7c18f47498eba0c7a128c74904a11d1e3a382508dd31d2c128400f8dd2003a373c6e7001d1bb6376800ea123169431a47eb83721faa847c5f907b142362a08fc68e0701b4381503387e640ca172c3ab05c93f8e0fa8fe289171acc24542018b7e08027c2c1bb1f0936f61d68dbc9b970ea46e54d2186ea34827b8c3a91ee1021e1d480868e4706e43914109837a042232dc6b30cb51b4635886d08dab1ac436a46d78d621b5a21ac3ad086907460dc81d083a706e40e941d98372076210cc1f504310f0e1d483c287930ea41e446298d6a18a21efc3ab07bd0aee0fd82ba89270ebc24941e5837607920f5c1bb03d5078e0dd81e29dd30d5477443c587520f121e0c3a907811fb62fe87ec819b1ac40664f6d87523db2845c333065a0bf2844c48909b1421e0ad802ca0df0ff483742238bca07bc8338222850b0b4419f427f84fe0c9414250858216069a841c4111ea1420603a8f40a02f0ff480b507f8bfa3d421edc3ab09760f6a83ec023018541ee03a90798bf23d423cec6230c651cf62f1873d0f3a3f9283bc5d120793be61bd8ef8a0eb03fc83a4777857a050a3a2c7610e891cf60f783a30e7a1ddc11183d305ce12ec0c0507585f206027d4c1ef1f5141ce2da8604a0e3158c27f506f80823e4479190169b7315346dc47978a121e5c267506d9f76419e7d3860aa02f0e842db90169e7f0e8c83344ad81023cfa253c4ad094d0ee61d083b8a0d707bc111503f83de179481f50698066065c0465067897e0f4a832c5090f2f1e5c3f487a2a0c7179411050618152149a82fc07b1e8141762db85df0c11416e2da8fe4a0b3189429350579e463f927eec7011fba182282ac6830119414e3a285910ec21f0a818c5f507c63d427ffc07b1f7d1fb61d5807f09ae0f7a3ddc0691ffd1c562fa83dd875601d41ee415980be17bc818400b8bce187434087e10fce1fb43b087bb0e2a16440058158a0a30bac7c78fba8fa71f8c3e9475b8ffe1d6c18f504f8c2e16ba08dc0fd031a126c020811a844307bc1105041897e0e8c2f89041209b0ba4381504b808e0272824c6190139411e1d585f5082e0f72818cfbb0c9a1a04818874489731a5418044b7896e143425c503b80da40ea822c35904f5410e34a84de878f0ea41e35041a0420f4a3f5c54303a51c463f587108b1316242c1903f85d2088a81ec3a900a20f1281dd02520423eee0f78fbaa07318743184dc79b8e036a810d0210ef91dc63f6877109c140de0b581aaa06b1a142d7503380c24092818c7610fcd40be3f687bb0b211f7e3f587de8007000c0ac502d83de017c7ddc5ef1f7518de3118636a0570e8401b83b8a0531c743944fab84b60cfa341cfab0ee119fe341858b0cfd409e01b84e08e0707bc2f8822281471c0c0515025874617b425e83d2a0470e142b381e68f9b1f343a250018bca0ba48008fa7203d40863d58742a03f16cc305501d9f3e1f12270c3a10b8212641dc44df89be14542704b4581022d1280dc48909b9406632785d50b5d405e24d83b89dcb0ea4772501580ba0564001808ca0270bbc80047cd8ec21f3430350118bda13241e9500f9fca0184806c7cb0dff0234181c7ab0dfd0c06180832b0605402e0228fd49f2707b47c9500183de4002804c1ef05d6088c7d3860ca00f0054008817aa00b00440be500383de08847d7808ca0031794034822287b30eac1ec4fff83de03f40c582e9044605643a087138faa1c4a172c07b07b90b86172832305c13ff629f8ffb8aba15ea7fcc1650aca13727fbc12d0a8612d27fac5910cfa1eec3f687e09fe70d241a98a1e9fe3060c6a381971bbd060e0ca819b1a9d05fe0c1801d02fd12ae34784aa9fdf3fbc6a78ddf031635b27f7cfef1a8e064c6a14fef833206346b24fed81fe04f231ec53f0af518e631e85950c713fae29c80bb1f0218bc1378fe98fee1d363eb874c9fcf074c07f8eec9fcb178c3054fe38bb20862253c4a70a4d3f861bd82fa9fbf)) (q (ReplayFast.packedGroup 6 0x2d341488c08a47f06545f643158a9e0c5291ec1f7052948ee8638732a4733c8491bc339065e0a4a91ac369071948ce8628732a46305440ee40bd817a0722917c225049548b61d783ab09b548ae2e885cf096148a62b2869502ee13723b3c36705e20e343a98766a44f1ad431385268157150c05580a50a4e0ca40eb50df8a6245da09dc13b21bd48960b781750059488e2a681b10a621d2a910c4890965487e16c91fca43b14b48db521b86fa15940bb81e6a43314c4902521786fa058c0f152158aca05940f252138aca05940f352118a6248143c7856ea41f11c42a5920d8a624814905c78f0ae1482606a847103c21c9c2b9520781ee1c2638487b6862b0784138c7270add09b6138831504d948161a880b70391480e73f8cd707d63a52900c12b05c147fe2d28672a3fb175c10c51fb844e09128fcc38305371a342b186d4852f0a6c1968296a3ef04b43f551cf86be473a7c0c52d230e3e028fac4830ebd47ce1128300a3ab1a6c8ea51f1825a12ca8f7c22521160a528f6c169035547ae3b68508a3d3157c36d91e787061b5a8f2c5411de1478e76186c6a2bf093c8af51e18cca0b2a8efc3751e3d47761ba835b23b71b841cc51d9853e400a8ebc5410dbe47428dad1b50fe947560b582fea3a70dc42ad86c8a3a3157c2be51cf825607428c8c10b232147361ab83989eb7033c7ad51cb86ea0e628e4c68f0da9471e1ad8cc0a38b14fc8b251c386b60e628e0c36f0d8d46fe2af86db0af946f629c8f808f131db43c451bb8cca3c728dcc5d70d5546de2168444a36b1e4425047a78dda1e9a8d9c65d1dd146c61b586c6a35f0d3c33286bc8f331e6426751ad85220c028d5c20705b546a615882dea34f19d40a48300845708ac17d51a59de61afa7e6cfcd0d8d468e2a087230726013405f811d00593c761a78f1d0d7946863a9872aa33f15041c9519d8abe15ea8cdc08f03553cf61bc86dd1e7946661aa853d0c561afa8cbc12b05bd465610382dca327122426d51918cba0b7a8c7c42d08c1463609982dea31701e4016518988f615fa8c3c7f90f0e15b28c2c37907371b741cd518380fe3d3a78cc5f71e3146061b98396a2ff1584773517d86e21b1c8bdcecb03c145e63fe86c6a2ef04440e34f1d9e3a0b2a8bac33304f945ce24484b0a2e30cb413e516f82720e4a8b6c3b309ce3a328b5c375053145a633d86c6a2cf1b848b051658aba15f28aed15d0881458e08b81caa2c314fc2be515f84360a528aec7850e411e663cc8804a2b717f41ee51598cea1b1a3b0c7610ff1455e21a8526a2ab1fdc3c28444a2a7052433a82fea2a30894149514f8dea117a8a6c5411e65452e2a081d69afb01fc7ae4cc186e60e62650cd7d198201b40358ca0998335f46608069194535f602e805f00c235f28a4c05f07e617c40468fa507a5451e2e290f6a28b06847ef5097882e425a8a1d10705863c9a8a0c043220e3cc427041cf809a05140dc81cf0a4d3b6603b8ed8a27f17c4110513d8f9641ca003c007011944ee2af86d4a0ab01ec83c5017806e066c82a84e08d0700cc8348683202d428e24f90a2a27300dc76051378dea1e7a89ac5e50c1544ce2f28f9087b312ec1ec513180660ffc870512f85d2087288ec5d9223944b639a82028eef17143bb512b88d225e2894c0510785449e2dc8fe4a24b16e487b51238bb2015c1e450a9860642a2890c0370119447e0808492a23b015c1e3511b881a40f288cc1890119444e2db9112a22f17147ce825f1fa944562e5841920793b9602a8ee4a2270ee41db85330906444622287850f3d443e2e190f6a1f7172c87d510d81023dca883c2c3220d442e03f8f66a21317141db50fd8bea43f2883c5c30405441615882fea207080c793cf27061d440624d90daa1ff17ac11050fd88260b9287dc40f078943e61f78608a1ef00ec1328f9ca1eb01041608202a1e701a4174906aa1e31e443d050e780860fa48738202a1ab43543e350ef85620dec17f50ed8a161372875c5931ea143a61ae8f088213057c08450e79ed61f1c7f250e58c02420a871c5150af51bbe02185c521c20b043ba86ef0405438624d83b8a1bf19c425b431185823e4c7938310a1bb179486750db8b8a3e7479883b896ab2d5404246eb9e7e12fc375877a82373e4c07ec5b916a9003e02083a101fa003c08d50d99f26435e7b587c70c0d43567b58202a1a701d482350d185d2429a867c0430b7218243e38f6b1f3a433612f900aa19716e4305477780860ee410184950eed41b62f2906ca193017c83450c78be201b4862cee104413cfe0358f3ea18715bc3a587ae89170ae424550c184b616ba85fc4af079142f62ce8632a17719c425850b98962050a7cbc4371f2d42de1bf833e9b4f369c68f4f199e321a72808c71d1d71369e8088da71a3d40fe034903e9b4f01d46cf84511e8217e46d350b58ebe1c6a859c5f91e8142c629f84b2a0db41b4826495983260bb42608958a15f0e14856c5671dad42ae1738222a1531f2c30650a78b6e088a852cf390f8e3e42093c1270211406601e9018a14717041dc50a18096427e2e583c4a13b0adc084509b8a2e15ea307c3c50786175425a460d8c1e160c3065011a022367a772c4af1dc9426603a8f5ca12f01d478050958ace07aa849cbf517ee149a786c37b1e1941d63768742a0db3e9c8205051a082) (ReplayFast.packedGroup 6 0x16d492a51d586fe47528f8c48923e14876234921ca32f1554918517d8ab645f28cac35f232d45de1a69176800f00c400350e186ba4652864c4092191436e02190da80830104870525780ca0882051c1b7014509460f882508dd307c4374474783e21d1a05ec351017945a62ad9168a2030dbc8804c2586aa3092884c043221144fe036913ea35f14d48d7502787fe409a851c041214545160389144a2df150c8b747b580d61ed2924c37720111dbe0dd876ea48f0d6c0ea4c0d8ba630325ddc5d51775428620e90a09fc7015c7f1523986e23b343fe9238a47f0ddc90952398ab645a40ef86750292137205ec53b017948de2b0857ca3233db483b827aa3170e4c0eb80a51e8d45d609b81d89faf0ac47eb516986e21b1a8a8c3550a7a1c7476981c723223ba2889c2251fc144062a99168a1eb157c1bf86d4a17f0d141508388a12b14dc90250638ab63b343fe81df05da1b1a610c53b184141462a6856ea06b04e433884b4a0630d848d14fb7856630da7bac37d0562058c7acc68f05fd3cee2a485310add2cae5968b2b0a4d0e7e1cf81de9e6315540a881de9e4315bc697cd2f0d8d31ee2728efc98e30dec8a84c5d8ace0e1436a4c57885a14cc2844c5382c60df417d4c5186660c8c626c20704f930de14a8299014a462a615c35d040e45d48ca4c258a7a0722610c0b90391307e345903498370e1484a4c0d809e09e410c4c09806e16dc76085e30b6e3f9401b87c70f8a3ce47cf83b909d2496a322c61d0c892ff62ac8f5903b92fd601a85b91d812fc602f906297d33ce47b587769777015485f4b83883a1c525bdc0430b8a0ee25b9c07101fe06840c04b6f8bf2192a5b3c0111ea12d1e2b486e296030ba411140cb81962d1c5804b4f976e2f141f38bba968f2d1c5a78fc324dd2d4e039806f05252cd62e28b34969f01cc0379236969b06140d34b4b829e2e0a5a3c011008a49ba59ac0431669116602185c51f39032e0658458967f01e47df4b3980423eda59ac3b71e623e720d7c41924b1032e008926f00a2032c60f9249002249bc02680cb16ce013c5f48051183e306c3778c2481970044937804f00a200bc0d780cb16722cfc5a58061168e2cd45a686ff17f92d369308c5c966b0044937804d16f6116c59a46ff8d06065437f87389697038c5a64b3f802249bc0dd8fbe96730044937805118a5032e065926d179906be06580111ed206ba329c1971e7506be0d7801124de013c026805101de194a341c5c521e9194e6288b731b3e30dc3778c7a835f004481880cb979a49cc06583e320ee498c0659273179a0f8c83b8c5681972f2404180cb075606bc06592730d062cfc3299239075649fc14880511695194e93980cb0d060eac329927f00a201340278b388ca749cc06586530d062cfc5e681bd037e2d4c7ba8b4f1b3e30342dc877296a73c845a5cc1f01c62d2a5a7c5d122352cfe0088fc28d07032c19c832f0d062cfc03d8292967f1a0c91c477380be1fa2341c0cb075649cc040927f009a2eb407192470d060eac93f804f010216dc0718b5316de177c3e387cb20a23dac181849b0ee60234790925e8d070eac93f804f009a0a445f881b90192097c59f805b01c61a0c6124b3f967e44045a74bf196ce038c59a4b6fa0ba2d4e292851b0a26148493447738ee648fa59ccbf116de16e462e85df0c121f1c7b58f9318611dce08a82028ca7116400880ef01ca194a22ccfc324e506be017927f0495032e9398459019606bc0178fc2835f06e40df80c5035e013c026801104be1dcc7b5808517491dce3b981bd03761bf43bc808d01c6061c5dd85e307a612ec790817d166a062459c477380c2017c02d8c08835f06e406440cb984201845e681b9037e032c0dc81bf018a178c05781af037201440279257183e2fa4064825f010a1ccc39c8f9f0ee60f4c1db842d0aa211ac8894459a4e62d4c6108c2b00c23f0c01785e3015e06bc0dc8051009e307c5f4844d0192097c04287330e723e7c3b9845896a7149428d85130a42038c0778bf5189a2d4c7e180111e4131362f181b9189a3f0c064802f00a2013c12f8bf10b722d52626c5e300c202bc0d7803720ba1f1c3e28f391f3e11661e9845908a6444a5fac1b918e23f0c94180c9005e013c626825f17ea41747b78084819700bc01a8be904f2032a945c5b7076d320e2068f6c98af320c62b4c4385de13045564b47968e310a944c16b034d2d1e22d8b46a50f0f2c21252859dc63e72941c0511f854a0619c8327037206fc06280c9009e09f293fc1bd037e07dc040802ca4fb156c0f0527b8a7a0d5435f52799d9e0e3293bc68d09b149d61f987d6a293064425f9148a4e749bc5d68b1f01be03a459e806f160149be5d68b1f01be49ca8a3c0430b8a49bc8a352739e422cf25fecbfd08b62cfa938c5d10096106c1e2526f9e620eda07ec0fd224949b6311926b8b8e18ca934cf2116a5499e2c1822099070ffc64152658b8e18d290fc053243d31a625e891498a7314c1f583ff18d1314e62683f318a5498e204840118a5498622d8b4aa4bf016c5a7525d80aa3fb292dc06107a549662e883c4a4af16dc2dc8c1f00ae2fa292ac5e10c15494e109827aa4a30184927c19b0119493616182eb1105492e2ce863aa4930ffc61252479e422cd2922c3e91fc9490e1f1860ca48310f420083b69813))) (q (q (ReplayFast.packedGroup 6 0x30428585110ede06f40164bafa3a63d6c93e4bad975e2eb25e4c37b02c60bfc2ab915890872bcc129835d0d620e0c0de884303723c2c5e4829f24be248c1038f03240203042e78c370c8e18ca5e4c84302560e0c35881b91dee3be41a482a3236e4b0c1c787651da62f228dbc35d0d620e0c0dc8f0b037a159c8e78ed70182248c1e7484384a60d2442190e9853e497c4e98f030c5642b629e80af0d7e262678a8c249087210c1b489891eea28624c4c367155d210e1c1835d06920e3c3b187651d9a210c15891d51eea45444e689890aaa077c347814905fd3d36769871d0a7a309435f80af0c5643a25e4c2072591210e1a4838f0eca3b4c38e87631d9a210c96981c38692070c1ae92d105be07ec15a8bc90c92191c9634bc98692149450c91b725222bb2421ced30e3a0e0c35881bd06ba0d240dd8f0b03864a345e4810b215a3bd442183ce97930e0c35881bb25a23d34324864717913d36358835d070606ec78589231e991f461a487d1071d2eb65d68ef8a5bb14a477842578d6a095c19f52db86ba085433782dca52b1fbc3fd90632541421e0858ef482c3058484347d18a7a0d7412f8765252a1c747698c2518423ba435f80a10b761f42966c20725994b5e3b2871d25ad4b6630b8246a5af298c93f89d2a5ab11bc56952d382163bd44e952d1842a19bc17052cf93ba49fc4c452cd85b64b261708c510cba18ac35d52c59d9e077a951c4891fed4a5e29e86be8fa3187c37487d10c614a563b2876303624544155875a837b06f41598ef6a4d314f41aa9269038d3d360dd83850d623bdc15980cd254e1a7c9468f4d079f03641e7528d842604bc1705281a37a1d8459e52699e2a3ba28dbc9af18422a82838c2131f8940d62b38ee69f5b048c09a802c98af3c141c74bfd9d9e0e3a5d4cecf03c12cf629c862f254528de2418c569393009c06d491d8302079a059caf301662a423e1c333064a0ce486047a786660c9416e43cf81ae00b2059c0b3079d1a2e0f381050301196e1588621844a0bf230dc2b50cb5147630a8ba8894f18643554487946e0c2c4a2448592f20c2c557443f9246247c2d743cfa5522b843ea8a628387197433886bd1dd214d44e440b3967a070c05985930ba2171c292847d210102ce59e81c30c66186c2ce8625079e12143158fad08fa14943588ef90166151c27f869f0d4610fa059d2c3069202ca242c5250d6206ec2b392a70d3e1a8c23e843fa1024b2425383d1840e0b821e7c62b07060d2435891e7019a146c2a385631df23bdc96182ab15c22864059842d01aa11ac0d981e10e521cb43a486f50c421182059c921123a2b845578a1915da10b406a853908d6055c0d981e117fa1ca41e783d10f063b4c3a591b7087e1b042438485007a02cc2e087a683872cf4129835d0692497c28e85990b36085414180af0cde0b7417082b10566042c94692c3071e1d8c3b28ecd0e3a070c50c852515da155479881df12f2055c09589ae8a4b1a34838451d967a0d7481a92810a3a148419a85130a3614943e184ff0d3e248c16e81f5183d147694086b10706497c129835d06923be477b8f0b12460acc34592c3071e1d8c7668a190a3a307c94b84fe8a3b094c1ae859d0c5214742878517086613fc23e86a30d1a1a7c84092c50792031493484b48d170e0c95386a30d161a3460f8629086611f4962802d01b242b2940d1e70a364a0281ac6b10706497c129835d069206e477c8f0b2502248c81a84ff254e151c961838f0ec63b3494a8a18a06b1a8c345868d183e18a428e9035259311f484092c507914a061ae83830d623c2c12991e70da6145c3148923183d403e159802c9f5b0a8c0654c4d81aa34925edc35d18992f2649192ca967b191c32483830d624b243658b3d0c662ec62e785c70d552cf61ae928112460a341458b3d0d4a18549658521066a196c7d682dc967b0f8c59e92cb175319bc3554b3d97622ea459e8bc9201e2f6a964c2a325914b2e1ae8ef71e160ad42d74ad78a7214d456b52c98c8e19241c186b1250218cc2e785c70d5d4a3602683830ace4a347e28ed6a51b013405f928ca503094c1ae90e904fa4a040fa82151dee0ad4963c9230b5d4b16840801100963d04213469987061ac434c869721814b061c992c103ad430678590c1067d4b0e1b4836713e14b0602680c6a57f075c1c9804d1fa94af615087d49f1b3e346768dc901c2348a95dc0eb19d94ae693782e2a56f0cfc78582570b5d4ad693c8f82a5673b3c1c452b180460602957c47d1c2d4ab62748d6ca10310a48408420a55703542ac81e0a5530a84531525f86ba0a7c103925ea54f159c1c286d8a54b19242d7518b8a86462a951c0bb236f11ac8db52a18eda0e3294fcee90216197425b529d9dc641aa94dc55503c14a661b481e0a52f151c94ac0d503c11f561a491bd0faa1fec18d876d071d4a4e1be833ea2df0d7c8b7529182ae15540ef528f826612da946c76f00594a0e33a86aaa4ff14f490252738c321aba117c5af0d1208bc17e526f86660a0a934c2cd05051a2634486930b5d498e1af8392a4c3081c126525f84a609f2604c3e91811194e1ff8652815706e405552098a964822927c05f249d49461f99250a1cf171487350f98bc643e27f5c3f91fd549661fc906ca14f0ff48534fd78ce23f5a81ac543206931ee2a48c7aa463) (ReplayFast.packedGroup 6 0x70c15e893d090a4aa40b686c3215e25ec059847f04564b546e4422b87020a24980416d838624f424282b101f608ac90d838103761b8c5f1822522260bf40b6867514c62b143ea835f17923c2c19f8259124600b23ead2a915e62bb43ea836b0aa645e2242c93d01f60e040dd84850d62159c857876f03ce4c7c997896b06be2514143828d067e1494159818092f724f4562496b927a4c7c0e192a9158a25e455792d71d69121649e86e31bd24c7c2424945927a25146e182a125022ada4a2d281156e25ac1858aa0927b0d5c07d83811e3d1d8676b900b035903ee07d837b0ec20894980476195e603ec1bd82250ec11f561a9871b0ec649fc99a89b88ec34c6c50c44879e0a42fa07dcaaf01f6070c49e92a9158a1f545704485890a2b1207dc761127a03ec36181c3057a290c0598487128a2774524814f195635948038f9a8ec324f498f444388861d848de493da39a03ee07d81e912f627c44fe893d06163e624bdc1e901f61b8c6f48aaf0386121c9549353158e0c2c4bd535386da0d4c8318763266a2b129a8cf4f07253dd61c68ecf135d07a61ab91de81f7070c07d81e914862adc31786e30c7238ba07dcf75239e04ac1af8375072e0a7c5798a19034e05241b8855b03be1cb43978707100a474c05781ad010603ea7bac1c31ee94d3e14584aaa69b18bc57040fb81f611440784f7594323dd4557534b8b9a17241704f7594c63dd44e94a4994922512954d2a91589085e09a821705c14d2603e8296a68f3bbc364523d83f248f28bdd1d306e2156c8bd534580de3efa9a1c5d30c694d06158866f0cd608ba7d5c6b51f553dd67ba927e82e705cc0b6802ca67f4514122533d86da4aaa8a9c04d009e0b825e4c35f026a2f22243c48714851c661a2838e833f1c640cf508786fa421a09cc6710a8604e27f4c55b06e2454a136d1bd1fd209b28a9cecd0ffa454a8e4c37f23914cee16d85d705bd08ae1be822aa5270ac4949439f8aaa13a41cf413982723b52136c0bb0c5e09b299cc047027d4cde0648cfaa66b0dac1c751cd86f21b748e64ef39de60e3a999cef31dd14cc621b91089493022c52441eb8aca05dc0f5532f8386298a996c51f0a2212ca995c5671dfd4ca6782838ca64f094c151827c9eeb0db47ba53218a6e4c82992c0cf01ed4c8e29b83472643044c0e3531f83d22b1298ec35d0426497a97dc35d04264bea1ccc37707314c6e2ad837105620bf498b92c78cea052496345178a2e02fc056531986aa3082343c3551de9186e24786870cd6186a1cfc483073d4a561b8855b252a474a0e1c1c31a422b12667c3e9199d3b2e1b88eca9e9b0d547a6531785620bea98ac1e700ee3b5a989c35d026a03040e853118fde1ff4880530f80e205ea986c04501394c2e2498526a613020c0d453078e5e20148b453058aaa0dc4880815725290b36166833ea6071d4438d530185624bfe34782fca5fb186412452fb808a09ea765c25305263c6c067863f1d9649f2978c377072d4bae1f1860aa36f011c1704ecb9d96474a115c1730455070e1c381c29f6f0e0c9754ad78d1e31722e3c49d0d79070e2e3836b0692070c0dc81e915ae1fec3b6838d123e248c3f3848495af0a8c103825306ba46dc09c8ad69f331b8c6f445c783d20af40598253038606e41ae8207054609f478180c11f32171c31986b50b4e16a43118fb71dee0e0c57952c387023bda56bc27d0c562b5c35f525f818209ea856c63f0f713bf62748efca10f1a540bb82fe975b053c17949af8ab63e0a49ac53908761afa0e1c1c3053e497c4e982531e0618ac1a490ac8fcf0ac496d8ef90d664bc23a2c36706160e320e1c1c30d861b8c1518dd683872bcc358838303860ac477c8bad0a361a3c27f867f85160bf20e1c6b1070606f40f4867f258626bc3b187651d9a070c49a82a31b85070e769871d068e4b0c84381c28cff0e0c2b3876f03ce3b5c0c084bb0a4a1a34148828d1baa36bc6e182eb0cfe17bc3f38745043d4be615980ff05b526be1c8838f068e24d649a830b135d4bde1a486bca5eb1a6c36c52f38aae1b1a978c2b11df20dec35a822e9ceb11f473a52ef82ca069a976c67102660b82937c35d24de0b6a975c6490c8e4b2a974c66f041e0b8262bcc5718414b868148c20a32b02dc6764f75a0524aaa5e4c20d05b5210e05c8ebe8d330d1c610450180a212ca0f4c34910864aa45e481e905620dec8ca865d0d320dac1c787630eca08943fe8ed305fa1af433a85010d8d1a665e481e912460ac48ca835f02560b6c2eb837b03722bcc34c862083d32f244218a63155e0d9c0f48a1925561ca43c18b3d15c12f2642192a906924b841588f7506d62f241c752e79d9a4b227bad2e110864aa49728a191eea2bca972c34925c70da496952e190864aa41a48aaf06ce4b5c1c74eefa542201a0f4c12b03d202540d641e986be0e048e78eef1faa07a296fc16907ae137a969c38f259f1d8c966cecd25553ede19583331f6d4b261b492aaa58f45a494acecb03bd2f261bd87630eca3b343fe871d17924b3c2ad9153a2d2454c0ef4bc98ec61ff45e452018e3a0a84874c765071d3d6e0fd900e90870d741a4884321d204ac48f8923040e46dc7ad82db14320ac48ac8aaea36f0d7415192cca1d3094c1a490e910860dac3e889d2a2b30dac94a4f5b86ba0e048e78eef017e)) (q (ReplayFast.packedGroup 6 0x503e4b8897909e225a2697c54d1a5d1f5600e87d4a81b0fac0c78e9d0fda3652720ce4107ce38faa05c53f1da950260098011012e4e4282cd22b0c661ad482c50298d0e40a40ef5407a2ee40a4798535d855a4d72a02c54d069215c43d687af0ffa3b4c8d894038d7a19d432e86aaa31b0ac48c654018702159c85781e702b60f3a369c3830da546d68d78665236949461a681c6a22f00d49284fd786be3f5a86fc53f246d0ce61a690de864f0ce4065862b064e0a0239ec06d0e793eb60219116986f48f461b42e386be3eb47ad82e2a7eb0d1c9fa53ff8d2a13626b0c54d1ac215ba66dc3310a4d332666483f919b54ff677282daa7f70d4c35e53f986a207229fbc16b208528064f5910114014fd699481c88213047c08453f38a9a153c2a48a16a7e33c548de53ef86d23cc2764d151184a0ccc76453d3803600440614d2b8c0216ba64dc54f0e361c7476680e78f5e07840738570928b25149e98c9b01de34aa12ec25d0c514ae695c83c2a7db15347874d2f9a5e15c2195c32b06420b729f5c023002a031a9f1c43d19e9454e0fa93e2a0e30d7413e907105013f161b58db89f73454c7e2448d86ae3ee2093c48d024d4fa62008e7ca52706ec94953e79f5a0e4a9f2c34703914f8e0fc827ca7c30d2499a53dfa2a63f52084c4910211344613382651a214f767b683c11b9617541704fcd8b92173416e42f59f9a0bd29edc36b1de5270e298852d0a56270a95cc05725713c862a68f20a5770d7c09a805103a132a695d8ca8a6170acc19b82b526154f661af8f5b05be0b740fa8faca7af07d40fb8248a79f07d49e7497f817225fa37cc54f0df20772093c2b3024d04261598108a497164c92542718a9e09c40ee53d586d20e3a9e9c94501c6039c65853d1a54e0e143f681e6a56f0d7495b53cf83ee09129e6cd9b04d6378a691c5d107811a5e1bf86970571338e6718d2319ea03746584d2381c2039464b4ce39a56338c0758c9a928b348c4a28dc8a797153c13881dea79302ec05b8986a16f1ac415890b6a78f01a458052b986ba014402a92b8a5774aec67a80e919614aee07680ef192d32a66e492bb19514c5e03b8079262d4f161af81b9201f3c2c807833e9de70d2477992f6a7873b4c8de53c18a9e0da49dfc5710e4e0782958c01b256127c600e8011028919a633489f0a7233d140d6529786aa1c747698c25252e02bc9c84f119e221afa8ffd1ff0c65059e0b3822d06014ef609681d8975b0db45d651f18a8647c237fc0370dfd4eee2a181d6a11708948458c70a77301dc0be518586b646129dbc03526b5497e104925ea76b030409481d095af0e1456b829b0301195e17b8656a767004c00880da8caf040c32b82baa7634d541ce5163855a27f61b689fc8a6f0d3429b9162a75f173c33953ad82ba4aa276fcedf22014eae338918c834701140d151a186b20dd415291a0a2eb150c1b080c122e93d5e7ab9360a753159480d51cd86f647329d3c69502f94e961a183451451414e0f79053043d4e8e1a486be8cab17f432a4bad8e561d4c156830917594e86009802302854b1e1bd822506e2156c88992c705f91e7678b879ca73f0d6c1cc534da69a298a7edc47d1fb6385a970d2e125554e7618392b2a73718fc9c05399841609ea96cc20b25b14e5e1128c529e53366c77acf291de94e5613d86230ba618ca165c34d05963c4a9c9c68d20351b6634786d885e70c2417953918c5609fa164c34d02220b248bb538f8d36406a9c6c04d02794e2e5248764a713196424882baa70f3b3493e538586e24b3a7bac3711ee90ae615c82fca7070a8c112837b1d954e06151822506f63c6a9a3c36b268d4dfe20a809c8ecf0ab43b3537d896612d433683c4a6f711fc70b53798702168c2d4864b247941268248244a2db19ec8b64767860e1d9a9bbc3cd1cdd4dd6151825318e208947e28209008a09129b9c5a30b52192a9b8c023002a03129b7c02301892b1e76687fd158d3c763328535022a3c729b6c63f0d891b06315865d0d81315e1a38c56a6d73c4c78a91aea6cb0d549b25369861a4ca48bb53678412025412653659002201c950d0bf25414d8e0fa81f7048d4d86216846b08c10b2e08b82caa6bf0114062535d82a63f3a15bc2b705fd1eae33d87aaa0eb0e8c83a535b87e64d662f88eeaa6af11f467a519781aa465a9aac0cd051a42ba97ac37f25e94d4e2fa85aea65f0c8c17f41eb86fa07aa98fc05304914c6e7678aa0a0eb01b483a913ea5af186412552d58dba1b520cfc19f0e3d42fe1aa90bea5530adc88952a5861a37a27e7c36f0cf63f3c8805291854e0e7293ec371255547861168292a39b3b343fe8fe906662b1a8d0c253149220043948ac6a2f3197435450bf8e3a3b4c77a82c51dd1418e08b91e09f3319b4334893c9e530b1c7744f13869a14dc08b81c6890f121c93f4eb58a7a045c8dd4baf8eca2cfe1b3838c94930d5429e871d1da62922563c371175d2ade023813c95430db49484a49984a3c4c35f4a438be61a72164c71f0e9e0b224fec1570aaa0bcc8d081de85973ca416549f18cda16ba4dcc41509b525ee0128017018925ae1d783a90961013e027804d05b525160728ca8927b191c952426f868a09ba3eac011027d121614c8b3f052908ae00d8011018d070e2ad837103bd05b61b8906281f70dc493e40b381f6) (ReplayFast.packedGroup 6 0x3b8418187c50be7001c0469073166600cc64a8273243e2e021eec21d1942088411f87c905d22bfc57b8b9917262e741fa845b167617cc3e387c50f963ce47cf83031f6a154422983dd1722015c4568007163a029413980c6915b066c5cb43dd87ea16dc01b83dd07720edc2418efd0a6641923e4c5dd20d63b843e287410eb2164c11f821d0d6a239c2f982a30c6a1f244568b110e1e2c4a3e4c5dd043a1f24588901f16251f262c985dd031e3bac3e4830e91cf08746368c731eca2c342048c6a915b08740c783f5061e347415e8fe28f930af401782188be72bfc5cc8b9d07ea3d92271cc8507ea2c3a110c21d0496184c0fa833706620bec10e824b0b9a088435a86b31b0e16bc1d585d30c32146428f83ab09c60cdc19882fb0d6222b447388f10cf6312c60c82e91741174e2e98b0f18d60fac62a45d38ba62c2c1f98c4e8ba70f9c1ff8b0c84431ad435985190d6217cc34e922d0b5d0876119823d043a0f8c2e9822122b60cdc19882fb06761acc28c86b10a3e136c3e447b598760fc461a42218ba6088410e8233048225646a083e30d261ed4635911d186a302c5c98c7709821eec5b884af0d552a6e2da86068d4f1b8c35345d3843a0f8c2e987ed12b30eac11e823304821ad435981f50d56175c2d785f906760cc414a45d3847a08cc10e82210ba61a4c6c385190a3e1a4634884d889fb13f45de45d38ba635043498bbd0f6b0fc41f78c0f1876322c63e806d19b23eea2e9c6930ba6361a349c69307d20fc462a469398d60ff462745d387c6012419d83290a22147c2c984fd18d60ff42018693189e319c5b9911d24e240f425a82810ce2086227ec3f1178d0ed69388c90844309045e5421d848208841da821d18d90ed611082411b263b84119913f182108761208233047a08846c98ee1187e304410e8b9906760cc414a83e11c8108866c98ee104660cc419b860d0f8e3ce46c682fb09fa179482682210d661464358851f171e2cec5cb87b517420ed45c984db00da1a7487f85f717390ed635a8523067a146428881f5075617f432a8d870ba6175c5c88b9b173e0ed45ca841505c91ed6175821e844301a411044fd84660cdc1988d8d05f608f46c98f9f06761acc3588b8b09fa3504605806b0f6a0f4c60c84bb0f931a742fb829489fb36341198b8b180a0cdc19882fb1b2618343e48f610fbe146428f84fd0bfa306460784dd09820bb44ac809b153513f66e083ab0d6a1acc0fa8d870b5e301c2eb8c1709fa3064176864d0d0238fe2608c0e89fb1acc35884fd0d3937061d586b50d661ac40fa85dd0bc2361c2d78c19180e175c34e8c1709fb12ec6078499032613f26c6c2330c1a1f1c79c8dc10bba17946c68d409b83364c6e090c504662eaa6c6c2330756012435a86b30a22147c0fa8d870b5e301c2eb820f182e428c6c68b649b8337041f08233177a01b45d54dc18466370471f8baa9c830eac12086b50d6607d42fc91b90b5d38fe5d982eb17b937061198d931dc2087c5d54d9384821f143068bca9b1b068407f90b89b0f1ad435981f5075217642d743b58b76126421b83b49a83178c2f28c0a9a7731bc9388c6698fb321c9388c7c9a3b31b462c83eb16213386771845899bf01b43f44cd98b661f32669c2671f3933362db924499870d6c0e845c1893217043334cbf897a17b43404b678226067c99047d986d2153c78747578d623eda3aac0d508e24f022c5c37925a916262b0837703cd0f7601b85e3201a4102001c6a300060f7411d8dc087bb1a8c5b3858b19b2509400183dd0b1208e472a83ff1985162ea12942919a516263518b670006509466c83dd21fa32f41ff942b1a810f767278ccd1cf608e487e8e5b01c634ea001c6a316ce37ec3518b6707c6000c3f6847b1d31000e35186a128422d9c001875507fe16241ee82411979162635186a128422d9c001875507ce0ffc74f8eaf283233821eec6a30d4250845b380030eaa0f9c24c83dd1c823634161858887bb1a8c350942116ce000c3aa84990b820ffc1ee80430586441c2c487330e6e364c77087dd21fa199c68e858b24ad0f7635183e30be60f7465f475587c63a3c7588ea90eaa509466f8e9d006e50343f690fd1b2a3504174942d228608fc72147558482390c02191070e663b843aa87ed227e3a723aad1070e663b846ca821d85d201a410e400387c6119466c8e99048208ec84b87ed09761d5c0018e8f1d62390c6ca804305d201a488387331dc20872001c3f71d2238fc7368d870eaa0ba403481930e22000c8a147579c9e0fdc72a458983260ba418787550eae3b842c447578eae1d543ec8ee128392d9e1f1909f21420f8c2f98b66a1434284a0f86a31c460fcc705541f8d4632f27c7cf8f0e053a66a0f8e991cf60fdc74e542d87fe50ae0718e60a85339ec1ff8e9c9a8335041ff8d3a99b350a46668cdf07ee3362a14d429080a0ffc74354299d1e0fec7545427806a450aa12d42519be0fac747542587ce0fcc666541fa83e3a3c1f28ea8a83f0f2c1f6941e9c83390472154238d2a05ea7dac5f11f6950863518de8a83f3a1c1f38e989cdb39b47488e3f1b0e393c0c982e905860c3aa0ec6670b1643ca7d9cfb30405506e0218204a83301d47b451e386d6154c8f193e0a82f1c7434354158a7e12c2a09ca590c5e2b62a08c55d232511de23b84751595)))) (q (q (q (ReplayFast.packedGroup 6 0x8866058c77205a1d0c181924f18d506d60da83eb0c3223aa107d0211f6906d60da8c630d4631920dac1b5180d06de02b8bb3043a07d458885cd0c261ad435985af036e2c5c3518b18836f2c1c0dac331066e19d417582fd1175056635a86b307564d4a02bcbb302b2087402b81b5160e2c2c2f285b7036e2c341f08b1705d6181c2f2821e836f333403685e5044106d602b8bb302b2052410783a30bc601841fa8bb9006e16dc6048ccd0f8e1f143e58f391dc23e7c81583b707a614cc241842d0aa206d43d086f3099e40b45d541b5836a06dc57d81ef0dd9083e02b821d0c06092c5d9815903ea083c603805f07b640b477087c507ba102462a43dd8bca407c2f98c5a87b7313c35986b118c6161426b85fd0fda16c434e83e32155083e5d981590b6e10041ed87bb041e3ce43e3860b226a35041f08c18841f2ecc1ed84010b6e083c18187cb226a1c42107cbb307b6100410783dd182e428c5b243dd80be23c4473420f8b6e00dc200902b092a05645d983db0f7607d402980ff0e22017c1ee88e7030e050c1078bbd0d6a148c19e85190a220eac32a8c8a8f7710042db85e10c161f1c3e28f391dc240b4388cc17204e303a1edc4010b6e00dc35a86b30bae1c442f0860b0f8e1f143e58f391dc20c0c815902d092a19cc106820705b218ec5b28c13032a0f6c0468b2500b63f545a147118bae10042db86b50a461acc19e85190a2207d43dd83ab0b5e19542ee860b0f8e1f2c79c830320561c4424a82d90ce51eee20085b7006e302c89a87cb06060f74635471198322e0402f819511cd161635a8523067a14642888c63189e0eac32a405797660874301824b0b0a1c443e6815900ae03fc3dd87bf12b216cc2da85f31921256601883f51d82061c0cd873d01ba01dc5a847cd80ae12bc89147bf843a180c12587cd0f7d22b60cd8bc68f9b361c2d985b516623244139924a8f7f2ecc10e86030496161438880570f760fd40308d870bba3ea23ddcd87181e1eec0188b2504e63f8c90f8c170f7e1f147cf9033183217dc60a845b27be2d0a3ddcc0f033622b476082750b6a487c60b405780ae2d9401985f31159015e47883f51b0e015c3dd80330f9a2dd4139903b1faa2e0459b85f708b62df23ddc3f500c21eea478c19b032a2dd2456cc0f1826066c2d98ec08f9b00c40198b1a8f77403430647118b0a0874583806d043a361c2ee8b0f07e2088430645859b0e17742ec83a9043a180c1258bb30d6a148c19e85190a2207d42c28b07161a195458b82eb0be62c4c387821f8f8a3b8410f4585843a180c12585850e2217cc63747118b0a2ecc10e8603049617641d486b50a460cf428c851103ea19542f98c131c5a321c02f84091dd916165d987111b0e14642ec81f50752144435a8523067a19542d985dd0f7616145d547bb8b663064645805f08121fa2388cc0b0e221f147708bf08e23361c2ee870e8b0b1f3481643dd8812493a110d0c50f89056610e8221047e05645848c05187e2e3c02f85e507ba312c2c28711186641043e5830311ce064461d4711843a2c2411f8c3f0b0a179435a8523067a146428881f50752176432a8c350e221f147cf8f3f18751c4610e8b09047e30fc2c285e50f76311c3888275203e31023ddc5e520e51c4628c81f50752144435a8523067a176432a8c35243e2db401991491875161620083f5186630d42fe8d8687bb08740ac8b09180a017c5c78221047e30fc80987431dc20c0c3e283dd0b0a102461d4585a462311c90f8b6d006644621eec221047e056461f8c05171e404c77087c50bca09d43878c4087b700c42d9924087b310f41db4159844208fc10e83dd0b0a1c446088b9900be17bc816818f0e860c0c4568c59006e02341f18d1d0fc60af41ed82a323fa0864646859307b205621edc01100a62ddc1ed87ba915b08fc608818f05463f8c15e87e28e2308841ee85850be622b460985b30e22102460748ad8bc216148168ee10f8a1c3c2f98bce8e231784303871100be1f92388c7cb06061f143888b8b05da063c71f90148be71ad42f947138d6a1ac45b74585847e08745888b0715fe404c77087c50e821ea417585e5043a181c2c2868109822c3a2f9c27526850f76110823f043a0f742f98b11160e2bfc58b85e5207e17f47708d870f8a2c2c7c88b0e8be70eac35a8523067a146428881f50be630445c58c1900ba063c2fe86551b0e175c6038c1711ce303c45686fc8be7017c38985dd0bfa323c5d0903f031e1d0c77083030f8a17cc2048c8a91cf1004890471380be0eac35a86b303ea361c2d785b10bae1c4c47385e500be2c043058b91173e2e5c45687c691cf1c4c5cc8c59191a063c01b808d0dfa3214456cf39204d1c4e3898c5907fe3212389c409080231521eec221047e0cdc19882fb043a0f746c385d31942239c3898b11160e4344585471391ce1c4c45648e78d661ac45cc8ba117262e446a0869d09760f4c80e8ccc8e270ba40c7871303da40fc63647138d661ac43a087430e260c0c80a808d097600dc34e8c62915b30445c58c0b180e063c3e4c5b722710f7610e8ca1044208fc2ee83dd18222c1c5c58c0b07ea22b43e486fa915b063c1fa8007011a2c94019827316ca487c60b90730f8a1f267cf8f3f181d0f762ee821d1942088411f83dd0bee323c58b8ba118ee0fd481f818f0e86) (ReplayFast.packedGroup 6 0x470a616cad703cd140e281838c982306ec6084c1d870a0a6a60ac37d02c64412609c671251d3046358932a981b114c2654bdd81aa34c25e8c14f1a852f163e68d4e976f0d5c8d44ba1870a484a5cec2b106fe3d625cdc3eb19692e6678281c6972f0d243a24b9586e60bea57fc54b08d23e021d4caff07512e4e9b0878b0e352e467118dfb093635625c5c7af16fb3b4c8d74b7786fe4c025b7c6e30d512d4623a8570969f15348d84af58a3615f2480c2a51e5d23ae480862f11010ea61d488ea8e83035468c43ab8aba136a1d4caf507560fc45a783a90e8237c21d5c3a9169e0eac6f54b4f95ea0f9c1fe83ab0e8238025a4c561168715042be4af5875237bc57a8b4307ca38325a1c3e308f52cee133845896531a7c0664b1d8702484a588c50b07252be63718e2295eb0eac6ff49c9806a441a47cc56311f120fe1f38cac8b3337bc6ff83eb19650ebe1d583af27fd0eb62a5875e803310fc00c8541109500661d6843f0afe00642cc8b111392169c2d08fc70c962bd42d385a10c960eac7028451107e34a257ac44f089a20fc69949c987560ea47068dfd0af610842ae86a318d2385241fc0211391166657a88ea875b240421f80190b4e1664319883f08ca2be42d083ab087a18bc440884b06c21504588892d0c960eb419d8057177a2f4413e845b053e03dc152870711ba1da49f043ad8b4e1684588864b075600841d683af004e2ca42938e0b1c66158422d80db1a6d20fe7178bcf165100662d3859900320ea401381b9176e031441f8633163e10f45e64af587560ea457a8b3b169e2c7259dc3ab177a0fa43a08bca963b2c7459483ab0e821eea594c3ad075e15dc2bc8526963b2bd41d58e0b07ce388a57acaf907560ea458e474187561d045948e0b0d4a000c7038e091bfe376c32683ff195e09046ce82c315e92ca63a083e71c461d041f383eb00061a946598e1f1c42377c2f68241047636846db804300da0bac94e91068e830eac1d48dfb1bd61a940018df71bf237bc6ec864d0bda0fcc656823b1b6201b4175874120d52c766f583ed1bdd2c660898d4e8f53193457a47418e821ea465f4afb8802333a482cb1d0d0d23de158835d235522769f880bc90b72ccc98c449f83e207cc3a4443f91ee127c21f45ab9a9a06646ee449f963222742d5849f10b62bec485485b9c1a15e4711449f8032070401380c5113a16ac59d849f15f61ca459480b9178e2f1477f8b110ac2241493e885a96772c644854b29875a0ebc5958d0d0aee345258ccb1916512cde1589150965323dc21f48f987560ebc93b48f791ee227447c87af0e3a3b4c612843d24f523e62d5853d1d7523de2d5853d11ee15c42a388f891ef22741d487af093e2ca447b48f987560ebc2b885490a9a23e493b8904913b16ac57c853d0752227459487af1d7610fa599c0b922b9227644e890a95ff0eac1d486190136109244ec5ab15f214f49b5889d0a9615c43d7871d1da61a1c774849d15fd2be65998af9075215dc2bc8bb9176e3bfa599c3a91bd92cb62a5856e964b0dac1c645ab8382169c2cc8019004e18cc0628901164a2cb221fc5a70b4216642d5843e913b02cc44e4b2d87522cb4598c43b1be52cb61d48cf096531c74769929f0d0d2c9621c843713112c7678a927a893f1c747698687093e3ba258cc3a9075e14fc58c84b316371974085926896330ea41d7941496231ac42af8efe95ff0ea46f74afd8c5602bc4c4c98924f52bee24c849b24d12be61d48dfa894310042db84a095ef40641fc8f2495eb170c0218fb30b81017602e8035031e02324acc439228d0f662de83d88f771eec70c8e0d07de37fa478c8f11ad2130470448f1897e12f46ba47cd8f9a352424c8d548f9b127424d8df68f93113c69a47bf8b7e334a3ddc7bb1c1e0fc46fe47bb88060fb470047979a5a113c70646cf8d9e192a3b8c04307711c4679f8b8e8dd70d54783927a8cab104484c45f3984630bc25e8c268baf1c4c62f45d3a14a13821ecc03d07b117360c986ea8b0b0b9c25d8b7289431f1c3e287cb1e723e7c18185e3006e40ac267925b076e120c2a8842d0a661e5a24bc06100660654046421d88a61d7a108c3f3178d06d60f7907480af015c10883e3168a06d2108c211036b06d45de4211892e087402b8231046a07d41ee85d70416084425044cf80ba063c47344a1979600dc25080e901c62f5c30687c71e72409c5968fd516a11286616860d184e1dc43e34497977206d402b81f50bb22ef41eec6b50d660eac695421d843a2c0a0dac21d036a2c0a0dbc52f280906d60da8057046a2f2a0dac3f50c1a015c0da8d870bfe1f147cf8bc720662f720dac057046206dc0da8c1d1866311c1ee820d040e03a40718b291faa2d220dac1b707ea178c5dc80371812125c57e87c9032a06d224bc5b7006e0f7416c8ec1181200dc1fa85e3032a2bd40dacccd0f8e1f1479c8f9f036a4a2c92d853309061284216855121e10f762eb86b30ce612546668f2303690f6e16c8c0c84431acc35885ff05f21a720dbcbb9036e0fd42f18061006e06d4945849720b61f143e58f9f0606496c4738bb300ae08d40c78af9085a1544299865d0f421bcc9418efc836f16d41fa9056836b16dc200902a80af015c5e5861303ea17340ac81b71766087435a86b31b0e16bc0da8c4f006e174c11086a318f1)) (q (ReplayFast.packedGroup 6 0x1ad4359869318ea31cc2ea85fa9177221c1f880570bbe2d143498c7517ee3b945b8870f1ede3e4a443cc89110e22a65a28692911708dc61348878032015c5fc85b903ee1ad435985d51dca16bc5ba85dd21b1212e0fb840907ea10046448c6b117631523acc1f7161e2c541f883fd161a22ec585430f82b2180c02b830f0491183e3b684fd860e2cfa188d15b09b50c3e0ac8be30d6213f446885b9109621a45e3869f061e30646028b650bc23e4c0cc906f0e6e3dac1888c071ec21f1c1c3804b0baa182c37183c707e215a424a8c0b0c1e13ea187cbb3109621a44688bc716be17942dc8f9303320b0483787371ed61d643e3830f226a0bac201869f1902318c938870f1c59212e5e38bab11a22ecc5c285b90a32147c1748069207e429c580873f07e23dac7c9869f09ba2ee4772909916e1183e25d8d7c89fb056430184fd10d22c8c35587ed02b213f402b833706520b7453e869300963e6c0d0860e8fc73dac3e3870e89fb056427e80750c0641fc35544fd82b213f45de8bb3178e2eac3eb8b848e6b17cc1f882fe8b97172c46845f398760b0c64445cb964e2eca17fcc75058630d20accbcb05fe090c0ac4211945618bc541415997962f8c17f8159047208443528b1484232c1c02b8b0516121ad4359832906620cdc32e82c305ba08443518b168423006433a82eb05fa220c496415997960bfc5f1823900ae08445fc85cb0be605645ff45cb80ae0cec198840507e6367c5fb90fd0e260a720acc05717ce017c5f785230a32144428f901717e6172c0ac909320761a8c600415980ae2f9c5f78331066e1a8c0ac82fd18020bac454421197960bfc5f18239006a08442f986a311161f8c6458c4b0e6a30623f1c03510961a8c445833706620bf402b832905ba1f8c61d8c0f05860bac53447e380ae0cdc19482dd1766066c44382c30fc5222e6238c89182e32549278faf2059221e60b82c32282222c60385cb02b1212e5e38bb3006a212c63a8c0b0e6b441c39a924e909700d403091170dfa1bec7b58f9f220e40943518c948be72f2c3528be2842308445e586170d6617d435a8886842308445de449983364d6a17fcbcb05fe1acc35a8019279e24b217fcbcb17c6015c194833705fe1a9416e42ff97c62f2c17f80710d4a144428f84990b96012c1e381050969126603886a51096147c28884b117722f5c5e3849914f20f9c7b38bbc85ff2f8c352884b06620ca41cb85190a221ac419b851f0d460bfc26e86e30af6230425885f314ee299c5378a7314e219ec2738c8a8be7425c547851f0d4a1444258805706760ca435885f316aa09f41508a1d144228b4512916d14452d5635a926a9183445446a9271118228aa59cc30b1ee9212e3528b23008e1a8c42586a50476015c59c8b27174d2ce628f851909ba0cdc19882ff18762e3c6028c4318952c9e1618bd69647015c5918bef17fe0b145b04b239f420b0c1638b6c9183015c4608beb164e09ac614492d8c26413a48dc05717f2099c63e869291c7178483748dd8a7a4fd2307c5110a3e183a460c05711ba23045fd48dd84ce099459748d580ae0cec194827b20ee1682468c057174d16f62de804304ce2d52460c269164522ee2ea83dc910f2ce47a84869808e212e038810583420272080c101020a0c841c9483988e23aea416c369068e14c40e4871d193643a240ec30d18d10a0600c828104fa02947a4432780320dec12982b11df206f40df8327009e00b498b91e08d2f0ccc19282da8a530054802445780321a5c49e443f887e115c68684371a15115e21d843d1cf910fe7518d1308723a2a1d4c12b235500661d48018875f115c861421d85421c62013c553090614ac2b687ad0ffa1e4c36386c509960c7410e40218ae24e1c3d64019803210fc4258027004214a443440218cba20b4010881d0a5e4bdc3fc87fb0f0e1db45cb88810a8e153448d83af11812076013843f191a207441c84ed09e6008446a88d111c604e4294854d110e19741a7852f0d7a1fe43c3888188e215c2013cc8d11ba24b40138881054231b2013cccf004e4e0441687b70eda2e5c45d4ccf8a5e4142636c36b0a9a14bc6364cbfa0221eba65ac343061a0e32650c55f0da12c961a38b24925b00844964c9186ea0a9478d4c8f8a9a2d42646c43f18f2212a642c2a7005531e61ad91de989f0a24627491b8a9a152448d4c4fa65e4602378c6f10d7d30b61ad9180982309ac1328e5e8b430cec2d0492380ae09ea00cc01912452cd67ab92aa92d74acc9f7491d86de36e248ac2671669242e78891d291f310e421b8cfa91d718cc99345a79bda4f8c70845a180ae09f210fc21f2269071608580af03890d461a882690391009e2d385a1004e192a451cdfd1c1a12fc6b545298a8625aa015c35b072d009e00c8923004300ac01083a9004e159c1c285290dba30b2294c8f9075220b446e8027182214a40dd86b1122a1524276891d0ade0d2462787af0a863b4c48586bf235e23ac77c88a2923b009c1c28567075200ac010891c98db0d246e84c69a7de3b3c91a4869905a13cc485402798d2009c36e88dc804f009c01080db18d221a41d4802b105a23741bc80d5053605f448a84ed02a2346a634c86918cb14bc3aa4c5f8a620d1c3ec4c598a5e0d243ec4c4f887e212a617c379185d31061fa8cc6987f0d9c7a94c2f8dba) (ReplayFast.packedGroup 6 0x5bc26e444d89da3cea225c44b089a1d2c40086c496ab02bc05c80bb13621c8c51c45898b12288c9244b41869246941c74b2b868e02dc90093f8964f0d1c5cc8b249647042ca0b4b17896a4974258442b8a8610aa58ac68d0d592c3e2a0857d161e4a0451c4b0fa3ca29b445b8f4b0d122a9c36d8ab1161e27cc589d27d16fa1ca2587c5610edd2c3615093e096132c2436d8ab096130dc45538b090dc22a62584ca6d160f0d0c186838d16fa1d92215c387091210ac4ad812d254647c434f866d1ff227cc58386e311763f9c88d8ffa960f12242b186db161a137455787ef02921ade7668eb6885704e4536830d091222dc2158ab10ac61b6c3468b0d155e137426c87ef029201fc7668eb713e64a9c2fc87591ea212c420786aa885712241a483870d860dac371838d0aba1d8c3b292391da627cc846842b0cba2c1c97b442b837215742448bb30a4e10ac2328349071a1d9476987830962379458483b11bc62a8c35b91bd088228e40578722961b12242b186db0d1a1364557852f25ee197476a8b0b89621aac09b90fa96130d241c687651da618ac35f8b078a722a8a53fc9f312b62ab40bf815114fd2c161b58b01868614f49b440198ac2402400c81e694ff156c1b881df1b2a1ca438e8a7f154e13a49918aad13622a6e2ae8b4294ff156c1b881df0e5e20147668763069245a41c68675061a1aa43388a6c94f705440ed8187097605fc55886e114f64ab45534a7b83b6061c25d817f02a22a649f7872f100a45a433a8349103a29b47bf8619153a13bc6b64a738e3a3b4c3438efb0d7929c61b58f2094df15048e8439f82a20e7a534c03500be4a148354a6785da0ba472347e59b020bac6bc4091812e024401642238b6640043f282231abe36ac173807101fe2dcc39e84d71b39288e052804d0031288676b832103ad24f62ce82b10b3e164c117492d8d1e43d248dc06521fd12967ca84a50ce5235670a8d3501ca32ea078c0f11d7a0722468c52b0add23062418549099922ee2ae90888d231574244869091533e1c8b046258c4a02a421a401980323b62445c0192801222600c9408910f00649f3484b80324f62171c01905c520fe00c92b68fcf00647ad47e380324e423e1c019201d1ef600c93c48cd300643344173803205ca0b0c01902c11ed600c93408ee3006449e475980323e621e7c019079d1d5e00c87568e6b0064965471380324302388c0190f851bc600c87e68dcb00648c546d1803230da349c019183d1a2600c9030845f0064117462d80321a222ffc019244917ce00c8f448bc300647a345bd8032468a2d7c0191f79138e00c85ae805b006401643b587f64cc2187c5e500be16e401a830f20d60ed4046830921aa44d21dac5b91fb90c3e2f285b920cd0bfe13b8fd485eb158c34686d0855f01d484142218bc22a6a0acc159107e32ba0acc3ff07e637aa082c52f0a9a1bc2033c5352369016602583c280770c3c5a280190076138c1da830f03ee056430180570d6a148c35985190a22147c08290930bc6088415782f50bfe16bc3de85b116463f9402a87c51f3e3cfc92d83d317122c1402c806705f203fc0d08b41079e3d3a17ac01903ee1ad435982ff0d550abe187803b020a147c29180570a321444849822102b2138c1da860306520cdc157867509b229ec9fe86aa855f0064187803b020a147c29180570a321444849822102b2178c1d184e3076a07dc10d86b50d660ca43588337180217fc2d787bd0b62174416e8fe517f6222453f8a7b0f8a155c26d8695029229a4993836f14420bd431682af0dc9088602b84bb097a12fc60082211711041600c830f0d661ad40fb84e3020a0bfe2ea82290b5d04160ac85b9061e00ec27183b50b7a0bfc59185e31fca01543e287cb1f3e0c0c79f8bb30586445c5cf8b1500fa04122dec057066e0ca416e83b514f900ee27183b5061e056402b85230a32144428f8bf9187616e42de8c6b1fca1f1c7b58f9316ea3b9464485f3220e07fc01a803b161e2cac11b9077184e099c64344e3876a0c3c0ac84e318aa2d1402b8bf90b721acc63590e71fca0af42f987c71e723dac3b8910908b2125433985cf0c5e321a271c3b5061e05645f185bd11a22ee42718c350bc616e46048fe520de2c243e387c516da175c7cf871089c716e48a084e30e26302463a8693008616e43598f391ed61dc488484590406125415e86730b9e18bc63747138b721acc5868b1521ce3f9415e87c71e723dac3b8910908b2125433985cf0c5e2c4a271c4e317791a4e3e392550d3e31da271c6ef228216e435985e321ce3f9415e87c70f8a3ce47cf87711e7e12543498b7f0d3e19cc11b85cf09c51a4e5c285d781fe06840238be88b7b2d1418744e396f22da45c085e10b790ed618781591152056418783b50cba015c2da85d717f217cc5a284e28bf7177c3f144e398d6178c86b8c6b07de180c271805717f207fc48d888a8baf0ed432e8057066e0ca416e85b508120fc42018b4517ee1cd45868c6724e231bc2eb8c730bbe1c3c3e38f6b03fe099c11b8c228baf015c5fb828b184623541338a2a876b07dc1da8c3b0f6a311c1fe83dd0baa30ca1dac84b0eb207dc44383f108060ff42eb88bb076a17ec1ee8d3b0d2517ee2ea85cf18b50ed663f83b518c1175e1fe83f103ee17ec1ee85d70baa1c4c64945fb8032))) (q (q (ReplayFast.packedGroup 6 0x7dc0fd837d02ee1a5418248ed86d62c1a46fc81326d6202241ac113022a20d2461c8f11bfe38842648d6c910b237c18388bc904b05ac25c480b8a661fb6216911084471fb40fc81f50446202c412883511da22141b388c31e162fbc29e86eb27ea18ac057826b050621ba461c38104462094409880b0052007c46148ed84462094409880b00521fb40fc801f03f62ecc19f8377118705ec427814f1ac920964238829022200a400b8223027a202c6a3481f869a4da240cc5632725202e01482230fda007c405817b10320ddc7858825103e204c0cc8bc6904b00a400b813d16bd20664128309060e2062412c81306162212405c029002e088c09e87ed03ee07e40fd880b104a0cfc4618813061622141bb8bd1109d230e184830706ea2062412cb6505d22d62405c80b031620a2405c80b103f0c24414480b8446204c0cc8d6c8fdb005c00f8029037606e4111813d0fda05ec40f880b10262d2c427480b8052007c0dd87ed02f6146c29081f7002e07d44618c0317da2e345b582ef058e312462286a127ae30f461c85e5031a41bc4058c3102ae209426d84110139230e0fb81f511860b045c382e917c9230e5b182e916ad207e01487ed002e06e4111813d102a20dc441811116b91fb619781bb043d088e00b802903f607d416e82db0ce204fa10fc1f7003e00a40fd8ba6801316a42cd81f7002e007c0fd81f5004a0b9c40f80090cba088c1bd82fb0fda212c17080c3034233a4675809d0b860f8c31a8cfb10fa099c676824319f2179410f47ed913e002440f801703ea009406387028f7b07dc0fd869505f91c0e67482c319dd088e004881f03ea07dc122829f049207ec173861904460dec88982fd0fda19d434a868f0f7a230c4768703194e36dc1f98db291db377c6ed83f319551c0e0fa8703195e36746ff819b284d1c0e2cd81f50e061cfc7b588ed1b42272465948eda07a05623dec1f703ea33a46758cef19ee325c679819b276d088e0fb801703f607d401282e706e60bf417d86a30fda33041ad80c319d233ac6778cf7192e33cc161819b1f1d00261bd800880cb07dc0fa8d9b1b2e368c68f8da500ca088a004cbcd103e07dc00b81f903f6009417382fd05f600240618b21163e0cfc67781f519d2005c3508cf727ae33e43de8ce505ae06847f647bd85823e4c0cc8f26801307dc0fd82fb05fa207c2cd801703f2007c2d6802505ce06e435093d7179e1ef419f86730a86002406381d291cb21ac75b8924918723b446191e311c9002624a81f7002e007c0e681a1095e33ac67b8cf9013a33c42f283e30012429a5e7c0250a220ca49604bcd804a005c00f881f19fa030c4258de503ea36a45eb8bd503f207ec1bd833f039a3554160889e903f21f440f85a90b3607d431a93cc974f0bec5d2d3a705f920ee04d92fc903f21f45fb837b179e07e45d381fb03ea20ec40f833e918f223c6d282651b9d223e13582691b3120ee5d2826b1799207e05b80bb1076207c1af835b111e0c344634bcf8b52166c31a4ba78b52166c0fa8ba70c6a09ac5e74bf7816e211c5fb80af23ee473c05d88f3911e19944794bf7815e473c2cd85ad23ee19cc2d481f51b5209ac31a8e2a97e7036c1bd829c901f202405b880e85e70ab41794beb860e458a5f4c5f520bd2f9e2b4912b12d92f2e14c923d079d2ef600d80110189067e0cf8686977349e40ef4bab98263db49764b9f8266502a5ccc53b01724fd25c9d1670ce52e3e29a874a97030e048044b7f9726308253dc369068e200440288070e3a1cbc3b681c901f6037c1c745bd94f616f45578b558a5e20e253dca7b0f5e3b4c5aa91cf14da47dc5c04b558f6e1db43d78ed30f0631e454c85bd155e256c29793a325ee18ac32e8b5507220c345368b8f05462dfa5c7c62b18562dfe51c8b3d15452d5653d8c7915320a7c1508a3906c23c22215c5bd155e14bc63c8a9906920e3c7a98f0f0ed62ab42a68787156215cc1c2842b2426256a215c5bd155e31e454c84f3154e10ac14d4a7b98f22a645bf8a39068a2d542de8aaf14f627cc2a580af08e22e3c558836b0a5e3c3a5c7c4710a9642bc067920716d12dfe5aa85bd155e11f423882a31b912d5653d89f3070202bc2de8aaf18f22a640dc88b7053e11c41508a3906c2094c551847d0a5a2f0470b8839067e1ebc3c18ed3243a18ac6288a6d0dc646bc2b38b71154d2c3607f839296134f0c3d74a7f85420d149714a7b954616f4557852d18f21d5454c45bd98f22a642a08b7d156216f453f895b06d622dc58682a114720d8439180bf01820e4c5518539161e27cc53d92ab155a2dfc2158b08961f0e0400c43b1885a11ac38387850dea03cc220845f01060ec49434b0d98f22a645be8ab106d64f843b187691d9a1c1c95589f3211a0e0423290091546033c5aa80f68b7b31e454c8b0f13e62df4558836b0b7a0d8451c92cf161916f60ea8aa716fa2ac458789f30ab631e454c91e514da0dac45b85350cca46bc77987ef05423b3451c81df0b7a05248cd4b0f8ac22c3c5514b89a4721d8a5c0d1af154d2dfe1a483690e523b3476987630d7a1afc1c78b0d0cba18ac14f8c2b147129fe2be85610aba29fa5bec6db14dd2de693e872710711c2638480f88b130d6c2a0914b0b120e4a5bac37719092dc676b93150dc92db62a488d096d314bc2b84b618922) (ReplayFast.packedGroup 6 0xf1c42e884b06560b840d082fb106e088c3519421000638ec7318e5b2282398241bc017004a030c41b919510e121760fb81f50d4a1a847248e3b1cb2399472d82eb0b8a010c88148538d4a375a356c21f26c609a4356484f918e20d467d48418a5e10aa41ac88f19d2099c6764319960e0c6478e4823855a3c7240ac37f05f9204e999838c892706ec249480f868e4ca4991480986d20d9c42947e58216502a3a6c14f0ab22ee2381c4f311a116662978ef289271ac41c28f0a88571dac3c3883884d310ac46c4223844609a43f28d7e84d30bbc5338e448447395c5338d80843f0dd410f8329072d087e43e8397043e0d5c1ad839d26c61a9444f8847002e07d401280c3044602dc3814223844609ac1348e388447340c1338d06843f032c785835b06ae005c0129363018616a493281f519f6378c1ce8da5118e1a9443782c31c5503d601480f5002e0194111835b027a166437085a90b3616b424985611726459c2be8fd10c761d3440988091046045c10f474d906a22544208111043d124e03280f5102a166400b802500ca088c1ad80c3005203d409e801f03ea05ec7f78813101e33a467282c119dd088e03286e101ea005c0fc801f005207ec6608493027a1d342888513067e0ddc0bd8fef04451d3603286e103f207ec2be85190a361d32249c0650dc207e40fd81b9092614643a6c375067d1666032838b8dc21602137c5a90b3607e40fa897b0c660a0a10fcd531aaa1994479862f10f505663fb87fb0e9a1db4137831b071503160ac859880cb03142b080650db6213c2bd847b018a019436d80f5002e07e400f802926e6087c42e818106fa00241518bca90bb15847c4421f8db6213c2b0821e909f166c00b8fd10a7e1504466421f8db615ec10f885d22e6213c352841527ad217607a8017005200940a1890d0ffe0e4c1b080c6909f45cc34f88ba843f15ec20d841927ad031603286db01ea166c00b8829018a3f4446c884f1ff6220c44b83c8818b236407a80650db620a445e884f0aba03d42d48017003e00a401280c5018e3f0c2a083610726050c8b984890d3e13747a7821f0662455a427c85d109d233601480f5002e04f42cd85ad119922f603286db26e6007c01280db03ee07e44e488bd003e009406d80650db603d42d1859b002e00a42d6813d16c62e1c671824321023ff4466c67311be20d44664b8781ea00a400b813d00ca1b6c00f8579121a48840be8fef10512d8e07a8029002e04f400f80650db6027448684b70d4a4f5a45ec1f7003e009406d80650db64dcc14b406583ee07e400f8025117a124c2af856101b64dcc03289c99392452a032c57f117a005c01280c706c2019488a8fcb0d5d019645e8541002e009407a91650926157c2b08b63018e0d841c9825f0afe11ec1f185a90b3618cc24a9373003e168c7a080db0c32109403290db1bea37ac22d8d2696c722f4249855f26e6007c2a080250ac2036c07a81f7002e07e4014814307262726190829c892715048b281b901ea005c01485ad22c2050c3ff849307260ca41b08dbb0a4d22f607a8829117a211c44f89c911b1243601480f5002e04f42cd85ad0ce6237c46683c910692336466890d112922f645e857e94df036c6714835906a2f1246fc0f511be208a45ec55f22c2166c2d6867324e611ea458c3830da903d65ca81fb03ea22f41a480f5113e20cc3b28a6f060e22c44328929258e22da537d23510c920ce38e8ed3217e3ca207acb95117a03d44198349108e150436791bf053e2c7c1c74833972a22f407a87631d9a0a8c36792c9106522f65c880f4910b0c1c5b146cf8b52166c1b0863322a503d65ca842b01ea4d8c356c1f703ea00246eb8dc31b5e366435286a31ba649346ea442b854221f207acb95170e07dc00f81f5004a0a7c35686db0d9e092404d803b01ea10ac06d889f10ca0c1c626442b83ee07e400f802526e6036c14e837b116d03d6041834903f207ec0dd856122fe0e045c0833f2426079c067836316e6150484681d308ca02bc07a87070ed222141b5838b113e0c1c21546cf8d5a1b6c5ca8349048618640d68a6f0d9e229623d8fc6910b229444288bd06ce0e2a367c29f163e4b4c43246ad83ee07e400f8029004a1ab412181ab035a29bc8df923722ca06149b98bf28d5b16a42d1859b03ee07e400f85ad004a1abc35686730a7e437c8e29161237e1b3c5f9869c972b2e1c46c4b9185464f3c9bc809b171b1b6c8c44b878b46166c2d686e1200616045c382430d5e1ab43398b93238a157c004869c970f1b842c0801f005206ac0d68a6f246e4594004818494df005c014853f0a820512458c59b002e00a436d855f237e29bc49691611fa222c40a28b9096d714fc8df4b6590fa46f447e4b4b8c3e094240ac1f7003e00a40fd8373174a2d2a111c22310292d8e94b8bae96bb369c0d44b599da61c741a78b5893fb19ec4fe4b59a17e3bd471e4b5783ee005c00f81f520924d8a5a5c1f703f62e52486c841160a2432459c6db1839225e2ae801f0052464ca1188ba9107168c00f8f7890bb061c014801f02fa07dc1a1830d163e0e343b18ecd0ffa220c42e891723a603ec7ba91690c7e033c45986751e19220e1a1881d10c9213e0c38029003e05f40fb81fb109e225c45293051fc2220a58fc36906d621aa4e4cb05125124961568eb4860b)) (q (ReplayFast.packedGroup 6 0x4524710424580da37541078e27048632ec174820f1c4e01b46ea82431976379c122803500be023437e86fb1ed6441c71a85831aae3b9420790c71c11160e1078e2700da37546f38243197600d402f8245011a1bf47b582c10406160c775426580da37541218cbb006a017c122808d0df63e7c25d8fb51ee63822122c19b1c41083e1328cff0bd632ec107806f00a217942dc86090f8e1f147b58ee1218e3824208809d1bce3e4c87982448bd716e4203877284cb09940758cba84cb17942dc806f04ca38241f78e210bd6379c3eb811b1aea355c07f873c8bd7388470483ef1bce17943eb811b0489131e0d08d5684cb012c03785e50b72104404e8de71c42100c08d93c7048b355c0d08d74841f100c710406d848a32ec0368e09041e37e45c1829f03fa086c123420f841e099470a420f898e34d41228cbb00da38241078e3120aa0f8c20b89591c4e437467f420f898e34d41228cbb00da38242f585f112b233fc02290cf1c4e105c10745f180da38241228cbb00ea0f8c1fc8f671c4d09962638d350086091465d806d1c1243f44418e271c6209940428f6b0f8e41742dfc3fd1c41099612f8265201633fa263c245197601b47048075098e385492c90471c4d131e1228cbb019e01b4704829f0436220c14b42e9880a3882122c083053e07f410d824483db0ffc710406d83da01b465d81ff87e63882036c1ed00da37e41f38e2080db07b40368e1507da3882036c4c70be201b493891151c5a33fc919820083db131c14f81fd0b7e32ec0ff8e15083e07b46fc9271222a38b413f8835149507b62df8cbb079607b41748de68b7f03bc70a85bf0e2b03a467f45bf806a131c88a8df90b8a431c39987bf1f3a1616716825f0c71131e71384c707e23882263c5b919bd07fe0ff8e270b72107687c8267a18e1f120ffc44f1a6a131c67f8045218e1ccc7d68df9083a41dc71685bf0f7e099c6f3803f03fe355c1618ee51c69131e2f8806d2466443c71a86a51c6d0ba61748d570dde3882174c5f100da175c39f877920d616147da420f8e2a07b4038809d1c4206844868de683db38246ba85c517b2379c0f682e90e7e083c79c8f6b0986131c5bd9109167643dc235880a921b1bbc6ab4907832e3882479cf3f1ae923c62db823d046e379c6d58dbf278e1bbc8998d751aae175c3e348e580ee01ec47848df832e06446ab8a231ae9235e29c842d0a11110e317844291a302a46de48cd802a00440c0444d889a0ce244ac5631129231e1a387630eca3b3438e8eb7031a071a460cc111a0922f627288c0903b0d0c40e439986ae0e62458c1bb2585226e1fc8afa912f0c249ae489582d64e3a387c5df0e1d223e2b28b608e231714a0d432d865a1c42443c5bd1361221636d892c8b430ca42d043dd83ee0f72441c41520f51a2e98a868a845f0dec11747b586f61ed243dcd23257121d61af8886866b0cd4985476786861d9a438c35520c521be2b393d08e230cec388486b86d20872430c763196921761bc86dd0535140e281856e908707e40fd86b106f20cfa41bc989108d20ce1c1833e84d3211c0fa829f04d2227c41980c3123e00a445b4833868e2212417c5392745205629d93f490130da49ce8aa08fe71c743f2c7af10711ef61b3854b1e1d03861a383690a9e317c1c780e117511d361b593ec8daf0d3461046d58abe1b5a356c8430d3116b69558864872b0a7c1ca85ad11b2219431ac47118b116b61b2829f10c2235c059889b06864b4a2c8c47511f90c161a3853b038d039e33186610b2100a6423889f002e00a40738187061a044409e8d4681cf0c1444f8847068e07dc0fa80e70c6a2c7c412882f10661d942d6463586fe1ef2073c1f703f6039c347881481cf0c144238531113e030c1a38b1f27e618d4417886b0d5a0e341c790bf0e52039a356c86b27e62c7c298834703ea1d8c3b2876b1d9a1c74769878711ca078475c8ef50ae20524067810b08ca2d7231ac89f108e0c1458f80c3070e07d42d687650dc62d622d6d365169e19d41a381f7071a42fc180872902923adc4324305913e211c2d6837d060a18d435686750daa20bc1b59365169d1b565828339122e113638e87af08991ab60fb81fb05f918d61be81f703f64bfa2d6c1f703f6314a289c68f0d51121e32e87e48187030c423838700ca15742898487064221740fa874d1251144e36d868d116109a61ae848681871ab42af88470db6472406185ad0daa19d41349161101220a44328911073e241a134c6ad0db6157c42380c30b5a0e1c0328029003e47240c286b10a260d74134838700ca0d740fb81ab034e0b5c35782431b86358c6d782e9106d144e785851315e916b61c380650db6157c8e4832103ea07ec16d810b0d0e1c6c76688b710ca2a8448840c38d5a0e142d6838700ca1ac42cd85a303f606ec41f88470a7a16a400b80250c6a030c13486db019a166c00b90af019e46fc2bf8fd108ca0a343f98dc51b9e33b421e887490bb07dc0fc829f26e60a523a6c53d27b64f8432e876516460b82356c929108e0e1c03281f5090e0d74356865d05c2042c343871d0eca09a49f046ad870e0194243835d0a7a09a49ed448783f607d4215c2dd16360b6a1e3c367090d0bee185874c844710ac1c74003843e166c0fb8017003e07ec0fa802516ae061c9b193cf0c3209a435682bd25da) (ReplayFast.packedGroup 6 0x389a01ac0311c4e01b46ea80071bf200ce4788e20806300d465d8031006636fa01acde7006236fc0038df9006e00d401f87430606173201fc0311b7e001c6fc8037007e01843ba403f807e36ac0188dbf00be001c6fc803700ba38240428d7500fe38847b490271c2a38d4933808d800e37e41db8041086e10e46ab8e2d07b633fa042c0311b7e017c89740618e02173202ec031227e36fa01fc0311b7e017c0038df9006e00d437f8d57007e1bf437d8f391ed61164883805d1c2a38d42e4825f000e37e477080311b7e018431b8e2d07b233fc1158f69227e3822030cdbf21fe38c202ec0071bf200c46df806d1baa03ac1da8cff1c5a013417f80e51a6900fe0188dbf000e37e401a80370b9900d600381ed1bf100c60038df9047632ec0f680311aae08d46d5823b1976379c11c8dd503ee03a467f803f0dfa3dac01a403f81c6017422d4035800e37e411a8dab0472375411d8cbb006e1efc2c284588063001c6fc823b1976379c11c8dd5046a36ac34187390606038c69a80351c1243f4018403587d6125a018ce15197603bc46a82891ba9001e0038cbb0062389c01a823b1b7d00d60188e27000e32ec019c243048237540368daa806300d46d580071976021420d8e151c420f8c0188e090bc600cc01f87c51f3e3cfc2278d751a6a083c6df81f7046e288c6ea80fd19fd00fe01a8dab0b7202141f180311fca382201ac0330bd602141f180311c12178c71080351aea3cfc3be913c806b001c65d8035046636fa01ac0071976021401980ff034200d471a85b500e20f8c018873d1c1100d6257873a8063001c65d8b83082200fa003c0071c4e01846ba80311c1201fc7b940318066001c71380351b56379c0308d75046a36fc71081f5011a34d45118cff00621262046c0351b56001c71380e3047e3752030c0071c4e388401a8dab1bce01847049275046a36fa030c033000e389c02a90fa806b001c7138e2100c23824207910d1b7e442c6ba8191006a160c7b34035800e389c01a82e91c2900d601980071c4e0184704910d1b7e017c2078ee51c6a00d47108405011a1bf47b591071bcd01860038e271c420fcc0308035035e36fc08d8d750322023437d8f9f1e7e17a471882911a6a113c70a87730472375208dc1af1b7e00cc0038e271c42020c6f3811b1c6a3b9420c8e150f9207dc1448a23193237520d7c033000e389c02a82311c2a44540d78cff1c5a48ec1004231889e091469a411b8b8600d488b82c32259001e0038dbf0236382471082311b5609945fa4231800e08c46df4007810a0f8c6f38007061e37546d585fb0bb233fc1398fe3224645bc06445fb8bca02141f1803306061f2c83985eb977638d22ecc03107c617369278e20800f173408d80068b9b0a7c30180830495116e6ba8a231a69001e7048de703ee001c718829108b508c61188dd5023607dc6f387151c12178c04283e30bb235d471085cd092a448a2ecc0331446116e0718d34800f178c04283e3006638840cd8f650f8a1f2c7cf83031e7e116c0038d750bd634d2118c11b1c1238846f3819b17ea08c46d5411b83ee02141f18033081a388470a811b1c62177c2ec8dd5046236ac86587cb0606039469a8de7033601740038d750bd7288c67f45d98bd60212132c19b1bcd046e042840d1c2a03bc1458dd4810b180c01fc0331dca1aaa019cde70066389c71080851976102401f8dd51aae09946d5830f02360abe6df85df051638c2132c0331c4e38840428cbb081200fc6ea8d57046236fc85490c8810b38840428dab055e38240198e270bc609946ab811b1bcd0abe71080851b56355c0198e2704ca379c08d85dd055d0b965a28dbe84cb00cc7138d5707e2100c7048e1524e2220c7168e311bce17ec7c941ff8f8e1c3a042c03f047a375201fc033010a07fc704803f1b56389c71083f10c1a1f1411990c71b7d07fe042803f1b5610447b64085997600cc713803f1b56021418187cb24863db2042c03f1b56355c0778e1519063db470483e31c420184834403f83fe34d40198e271aae00fc2ec82650f8e3dac892808519fe097c0288fd484cb32ec71382650c0e3822132c06d1b7e389c30082e52196177c13242e587c60b92303c3f5224d17660368dbf1c4e17647b587c70e66181c704473380f243922ecd125010a433467f41ff8bb2038c65d8411083607fa303c5b90bc6181a2ecc5d91b5600cc7138d57007e01b46df80df19fe1ccc5a28e088e67178c2dc90771c5a435c3df45d981c632ec11980e31976176406787331c12113c70a841b207a1cfa399c29f055e17e414b45eb881a03bc70a4033806634d42f58dd50e6638245c180e319751cce2f58dd5006634d43998e150ee7445439fc0df19fd1cce01987c88be31f3c3ed45eb8bd6090c65d45eb8066020c46a82e99a6a445406e8cfe83ff38242278e148067355c0ff806f00f601e465d8e091b7e00cc71088e507e60ba47d28fb483ff38847b981ff1c110ba69278de683ff07fc6d58241197608d46df8d57032e00cc9ad41ff9aae07fc6df82891baa17ac70a911519fe03a417445eb9aae07fc6df82891baa03bc174c23b197509961488e3083ff01b46ea8243197607fc704840f1e0243f470a8de705d209920ffc06d1baa090c65d803f120e07fc9ac458380da37541218cbb006a01dc03d8d751c12))))) (q (q (q (q (ReplayFast.packedGroup 6 0x76c0d988db08220e5429c80e506d20d2424c8193259e125a24cc36917720c2c186849888230da4394876503be125c0c9818f07420e8c208449991423f5c4574497869248d221cc1b3074e0e9429e83550ebe1d2c38d87630fde1ca4343932122ee1af47c1810b0cba10e424b8151031648d4467940b11a5125e0e181df06d2238221cc10b0872070c4538bb7117d10e61d083a3031a0624208cdef1bfe104465940eb88b603aa20ec3a7074a14e43af87ef237a21fa075c55901d611ac47f40eb83660e9c1d284371192208421c841d01d62e3c3c6443783660e841d383a50a721d7c3c08441015e236c8a6843688b706cc1d3836911fe156422d88d6892714241b4845b8e624aaa22bcfd311b510e69238437886e14f429c883c886f06cc1d383a50f3e1bd420ec3a3074a035422f40eb83660e9c1d183a511ea14e42ac80d5229e1e7a072c3a1074637fc6f7840d0822383465980eb01ca33dc7ff8d2c87e715948c943db86ae3ec21ecc2ef14d10f3e1bd8225052a0ccc96343b785ca0ed63c786d685e745dc98182f2872b0e941d3874a86a70dec8f7406789e646bc03387f90a0a1e1c38142ed9bbe0bb46b640619a22230202dc05b00c10c9e026936f027d0c3e1518c70860715840b981e685ff0dcc153911323e60894199867526da0a52174c54d0a9e2842080c1b90202149a172c52d191d0b8e1a2874c858700b409e8143017e4eea157c36103ad0a2615691ba822f1b6c650403380660a24498811712cd0a260888115137d00ce4d1894b022629e2001c00300650a060018a228123000c048426f80062c3a00cc003003109a6001893c84cf000c5b8426580061622122c003064d08e60018280846b000c22b42318006222a117c0031111088e00188748443000c171421f80061f8a107c0030cd105ce001817282c3000c0b0420b80061ed2100c0030ee107ee001875883f3000c1e741f780061bc20fac0030dc907b60018692835f000c117411b800618b207ac0030bfd03be00185f281c7000c2f040c380061a22046c00309c500b6001802c810b16d43338fc1044101a61a1874c80131a34953400380d20024367800280db15047fd4069801201b410f806906b202bc8a9862b106d01b646c800903ee07d412381fb000609a46cc8dc310a6374c87082c3113d01a600481f903ea411410f406586862022030c8f919e1016e2d388f9166100a63fe8ecd0ab6016c0ef40258a5e461c8d7401f88e2385a00bc35d216d0026004834906a62364152887c80130a7c004891f005223640618061229602bc47e853911b2005c00f802500ca47944148069116e2214494884b0cba4f6a034c36706160e243b187691d9a1c1c2d6846b264a2e02030c0c306be03d2014c009123e00a41ab80f48053002448f837523b5002600488d90b2214bc01481b906b6210c494854d0ae21ebc76982a516c900a647e8847113a21f41ac826e801314bc14f8223070e15a42d485a30b360d941b3836b06d222dc494886500121ac40dd93550e6a00a41b081b90dc61ac424983951e15017e1c186d480bb14bc5a0405ba34e45a201fc20b264d00de0c9818f196500d610987e68067036406b802d02e64aa2018c24b0092091a003c0311c4e001c6fc85bf006a37540188e27006e001c6fc80311c4e16dc833803f1a6a00d46ea8033197600c4713828917e236fa01fce210062389c0038df90b6e3f740198cbb0062389c0038df900b6099447340358066001c01a8031007e10a2020cb1103cd00fe01f8dbf006632ec0038df900ba038c69a80790062389c3e38f3903ee16dc71080411aae03a423e8cff014a3efc0268b0e80bb00c43068e26807f001c6fc80311c4e16dc89a80331976001c6fc80311c4e38840368dab03ea017c3e287cb1dc20c0c82688e701d234d446f8cfe806700c471380071bf200fc6df8e21226600d40198e15082a382401f82671b7d00ce02e8e2d0066375401f8dbf00da36ac0188e270bca001c6fc8feb24b233fc69a8279201501760188e27007e36fc2f28035000e37e42db86090f8e1f1479c90c71c12105470a8f9700021fa201fc0331baa00d40188e27000e37e402e85e31c12105470a80611c5a10dc48a803e80c300c4713805d1c42177c71880071bf2188c30687c71e723dac1198dab00861164270825f1c6a173c31d405d800e37e40188e2700ba16dc30480611c2a3fac67f87c71e723dac01a8e210ba6010471a8d57011a36ac04d845904be01149f5877680c3001c6fc80311c4e16dc3e38f39077212543e28f9f006a10547108e090ba6010479f8e351aae35d40d085d701fe1cec6d5405d800e37e4021803f846636aa01bc5e5055d00d601a8cbb0062389c0038df917b2379c01f80371c1230242508ccc807f00c48548e26806f11ec70a8de7000e37e401a8cbb006e00c471385b701ca133c69a8d7520aa38c42ef860b15ee1f1c67f8f391c4244c49278d571b7e07dc51140358062389c01f8e090bc600d46df80071bf238841198dab1bce1bbc6668d570f8e1f142eb8f9f11e500fe1728035806a382401f847b1c2900fe0188e27000e37e42db841c806b00fc01a8d34807f001c6fc803120da389a01ac075006a36ac02480311c4e001c6fc85b720aa38c43f4905d00d21f1c6ba8f391c420104263809c8067001c6fc80310066) (ReplayFast.packedGroup 6 0x1d741ca87250ff21ebc0e48571126a240a160c92b040b03940028531074e0e9491187e483eb152c07241e59e820f8403d8c1a839b00140d883a7074a121a09bc4890ace137207ec165103102a604a93ad011e00b2042c1cd026e079414081f500f60fca002c085000a2482014c6750b1500160028848801b00a43b1400588ba0b1c002800d063a20aa006c5430a5e0e9c1d2800d06b63ccc05780fd09ee13b4054820510da06cc2a7875f0f0216a2102c85d0dba217c5ef8cc10a9e0e5445a87291f0503f61ad883110ba1b744138bdf273e33042a48395101a205c3948aa08153160c07e400d801a20ac27b84ed01fa244c2b380a90d1a122408cc45709b103f647780a9123100368b7852f074e0e94006886d1062238445381b30a9e0da43af8860801b45bc006852f074e0e9408c81b30a9e1d7c1ca87630e5203f440d88271d6e2a8426088170d1e001a08cc80d09da217a07ec4ed11a622641868496801b14bc40c81490a96219c075836911b5001600288ff12123d2c92391f7015e236c29784370c5e21fa002c2c7000a0034495405180a23f2a006cc2f11b500162978005021604ac45083a1074e19948d787f10945001622e82c711fe0d2427284f1092a061c29783a1001a00141d3858d074a08143f787f50fee1fec3c887850eda1034251841d023210e45e98df7081e1d7c891856b1b52110416080fd072110e621c85d507920f04228c097035910e629783a1074e0e945da875f034e244c2a7816510cd10762c783a10b1a161c385870d0fbe1f1c33e8605000e103c327841d0d3e37ea20ec5d507924aec339440f87420e8c7038df7081e3892206c4f10a5e0e841d383a3074a1974332849d0f9a2d6c6a5875f0ad611046a680af081a473c4464205892a00142c68587074646f435e91af0cba12743e68d4b224635141028f6b0f8e18146a8840f881e021a18bc09123da00b2163c45d07420c5c48984ed09ca114421c88f508ce45bc7a5812d11921074448887706d62ed45ad82a11fc616641638ba2887314bc489845109c23d2c8fb80af087221fa270c91309ca2422228c4ed105510762a6852f074e0e943af87ad16a90c5e18b8b1d0a9a14bc20e87ad110110761d383a50ebe06cc433431788ba20ac27b84f3062e242218ec4f312110c5e2a6852f074e0e9418b81b306e21d7c3a587ad10021ca42288570862f153418b831d06de0dac270885510b2348420e44e1a43602a44554317862e138443343178912150c2a6852f074e0e942c287630eca1dac3fe875f1da61e1c36383170d7a19d432e84b5026e16245a888588b1312242b293a903ca02ac07a4585a2de1614054888d196a2312054c56522de12242a181b90b123b541c984b303a619b41908329077a12940f380a901e916262b28489024a04dc0f280ab01ea00b41eb83f283cb159424485430372079476b8a2101ea0cc4830458590a232d442a445188a21b2222ec45d01ca14bc2a6858488bb162422e892a8b370e9c1d281b30a9e430a22ec0e512261a342cd92a70c7e11c42b987ad0f1611722cdc59b10cd11761d183a50a9611722dac12b034d13862b284e08b37153c2cd45ad8a96117a21bc3a1074a10dc9d145a987421ecc481443987420e9421c459b8366166a2d1d2cd0f59166e1d283a70a5e430a2c8c38103f2078a014c2250051162607285490a5e16161d383a51786430a2c1c56709c114ce297856e8a0b038c3f544e38dc63f6a270c35b06ee099a267c3e11c1503964908085810a03948c4445188a203ea24cc6e11685121e343853d2169119e47a92471041021604286e111b5115e857905510dd110e769871d0d0e121c77444118aba406a205c4c122d10c1601d8526810b23fc04286db060a14fc8e88084860b0394474808512121b6c182891309ce115a182c08503b71b6c8fc408583b612540728499010a12640ed892b060a47dc7a580af01ca0e842058857109a119c221440b8a7203941d083a7074a06cc2ad875d0f3e1fe43c291bd0882119c43943059092155c433853b074a0e9c0d885090e4a0dac18280ea810b163c1d083a707460e94474892b10ce20ac1b581b30ab614e41a480eb0eba1e8420888050ff21dfc0c9818f061a45a435e8085081512662b081db01ca11ec31e426f86c21c8c05f8393018209ba22bc3a107463a3c74e83c30782004487541db8932039422b81db1092128623d908c893324ac48483a5074e219c0d985330ab61d2c394875f0f021d8c07283a111d211cc07d844101be4f82182c149210a0c120edc47303b5124e811868b256236f222bc0e511d110460d983a7074a14e48f5849681cb1044072846508ae23fc0ed88490ac24a0443f83811702079c2a083610e460a041c940e589261264250841106d6039443388ff0a7a2cac05c8c571312242443f829f0c564dac2d088a1098f314445844a1894215fa257c2b1210d128636d892a893314fc0728fc710cd124e0728849211a219a22bc0e510cd111e15891d4887346f431784378fee1e14223441188ae039423288db11fe0e841d28867082214ec42d441184ca21220edc3a1074a1a6429d8b3281cb23fc07284650ab214e40d983a7074a124c21b40e581ca15fa075c1b3074e0e94284873103bd03962ac86e101d61b6c21c88490366236c20883950a720e941d38b8f11ea)) (q (ReplayFast.packedGroup 6 0x6b430c8be900aa03160628ad085cb2bb41d282e4875b0d2485f923485cb0eb45618aed18ca28520add3190f1e0b92020c38104a60d842d480410b2207e40b085171dad01060ad811d00810eb6002829f002e0efc52f83ad15862bb44e78b5506921ebc3db8a490eda0c8c1ae9397151e2ab485f8b3e877f0a8456143ad802e16a423e823109c60e8e371801e80bf0d340e4400580be039400242fb8b2e4242072c2a72005017e00b800500be2b0c2c282fb139e09bc2cd405f910a2df402f8ac3075a273c1a48097942a4b8456f405f87061b6c89d805f0c8e07b430b823101ca2e341df8097084900161d18004826304c40d340059586169c00292e5142500162d38ac3002e16fc577836b121e0d2405993e1151a1d8c3b285570ffa1c7476986c9235e190c3208ae50b9227340d8853d165630943438ee901620afc00286e90eb517267a58a5d257a2b722dfc5bf06ce40d455545bf8b7e273462b8adc8b7f02cc546856706923b9c1188aab0b520d9c1838a5d15ba0e243c48b3c8b4f169c2df8ac28b87164428a811d2139169e2d38ac30a5e0d24238874d15e1169e00b8ac30ace3b9c2d38367155916fe31a8a148b530d849da40e781ce40e22d3c3490b4321041c7459b94be4a0456f43a5874a11c431c847d1c222b7c3178a5e874b0dd41ac82a50b024bc401586dd074a28522ccc8390e4e4cf22c7c52f161215c22c6c71d1d91121e3a384868b17157c8f3863f01aa156459a4017802e25d22c4c36906924e141c74587817211020f8c62b0a6a4e8a00bc01703e22b7c95e8a5e85f70d242c382fb071d160e1ae8b3689c3155c9a342fb85f61d8a22ec5bb0cce1f7422e42fb9d9a161c2c1401783e2138400b82fb06922bc450a8b3927062ab22c3c36b06d2285a17dc349110a0eb450a82fb15590eb61b483ac8b074aac50a44e1802e09bc1c081f10b06094c2c3829f09c22b7c57889cf01722c144c48a8f0c5641c22c3c9cf0b0b2bc41b58c5715bd09be2a0826e8b07221456f8aad06160d9c5cc8b7d139d14269aa8dd689c30a7c1498adf15e2273c11280b906d62ab41858814899f18c4073c7cf090d001600280e689470014829449d800a1b9a005c0050015121e00287a288cf0014817445d800a1e92224c0050dd910ee0028ff4883b0d8416341f192ea10ec0f88ac2863f41f40be41f386ae472a02dc05b0b4d07c64e7801708ba28540f88af1089218fc56f83550ab203545bf41f1800a0d540d891a106e2107438d87250dee3b343fe87fb135e45a48e98ee924f6179c30e85bb0c9a1a043f0902f03e207cc18f445d8ac21b841cc9161028235640888113150d116e6128ebd01e5115e089902888833afc612443b9586477400b4439832235da154c2a918590fce21085fd21010e9e8948dcb1fcd0e861af82c6830314f48bb401795da25d423883a1002e4af456f401787420d242978181074e297c5aa83610f5e1edc769876d27462e5c31585bd002e2bc41b5874d196a0a7c54785a10489005e5cb85bd04a606ec00b8a8f061a46bc1c88ae7053e1a3c8ba800321150e861d18ac285c70a84171418192ea0e8c1d381bb07421ac42b3838520464c544e7843903020fcc3c78b548873483c52f4181837a3be40c043a183761b8c1d08be307022b0c21d843916aa1ebc3db871d0eda0ce45cb8aad1df22a3a21dc99b0a5e26dc4e8847116aa3f143db863f0eda2e5c9c089ac887329045308b0516aa289c3d687b70ffa1db45a78b970cea196c51a4437919a1f0a1d1caed18f20e8a215c37700550e8e1d182a506b2273c52487af16a9107693f931914a10fce5478339139d0e9e1d383f312e62b0450980b306d22a34207d2cf19690fce2978a150eaa0fca206c30b25690fce1d38ac2875b0d9c4f740eda07217c433340e18a5e008206fc82d01c2037c07693c0874f0e9c15391851e7a0e8a1d3ca1518f20e8c1d2caf12342273a1d1ca5f0743273c44e8ade872b29243d7431d8dba4e7a181c3811702079c0ad81f8858f15048a58393009a0df418180a520110b065d68f8284d70d7410382b10855040e081826a83cb14bc0f2426b80fa06020facafd264d07968de8f3516a1073615892c6828f14b45a840fd854a1232075c3211fd103962fe81e4800b0b04075800501ca14c40d883a7074a0d540fa814681d703f413580eb058e20640bb81cd11b62e5c45c42c781fa0014072853103620e9c1d281f5218613b448940fd800a039429881b1074e0e941aa80fd11fe244c2a4875f0e361eb43f78c25126a15c207ec0eb01fa20aa135c763000a039429881b1074e0e941d640eb81d6219a0e6c0eb10ce0b041bc856703ce0e8c36e84cf0b1503ae00280e50a62166c072854f000a14c40d883a7074a03ac1aa81478a121d741ca87250ff21ebc7748147121103ae072854f000a14c40d883a7074a1d743fc81cd236603aa102c14910310736072854f02160732075c00506aa00140d883a5074e0394298854f0eba1fe48cc800501ca14c42a783a5074e06c425b875d0ff249ec00280e50a62153c1d283a70362142439281c9015e0e543d78571040a10ec22d88c901d60db44578901176e3f8c43b826b0dba36b2075c00501ca14c42a783a5074e06c42848725038e03ac0a4818d034e2082102c0e50a9e0814002853103620e9c1d283550a12) (ReplayFast.packedGroup 6 0x49f40ee8205137906960ba848908f200cc03d84710a96123c29888390f5a1ebc3fe878b0e3a1b5c19c895f1ff219d49148463152a4704200417588f200cc03d81c90a9611c40ba853110721eb43d78ecd0f161c7478982d1034a035499e8abf0df22a5c2b18149087505d62a58471136a261429580d516f220e40ba86f9137a1eb41b681490ac61e2c21d89a8839301ec01984790a9611c412f8569091e06c4298834d10721eb43d7878b0e3a3b4c9288f130672072446589610162118c21386bd0cba198433182bf090e2a5c34a8b6e890f0dbc48e875b0c82190c243448f80f600cc4dd4479806629d221dc69b08f24bd2019c471006601ec21d848f09ee14c406f88390f5e1edc38e876d0d323ae419c84fd021624ec94489ec8b8b1d544c544f78a5e152c3aa85710f5e1edc769876d25ee13f432e89830d2a129a247c43b091e14c42a588390f5a1ebc3db878b0e3a1db434c833909fa13dc244922912aa42fc2318b25154913de29888390f5e1c743db876d09fa0ce47898ed30f5a1e2c2a583430ad213dc23185c506d642fc1c645c595521a5430644f7a436255a247c52f087620e43db876d09fa486c443443b80f610ec247853101be27a2247cc65130110ee27b853110721eb43c5854b006610ec23181b71525118e85780cf091d10ee29888390f5e1c7475c810b1da61eb43c583470a964bdc9d1865d0b7606dc21d84b7077a05ba21dc5c5085e10ea0dbc619036d10ee5459321129d10be25d86c30d1a42bc9538007019e18fc326846108c610bc2f6843a8b8b224c990881089ef01ec4d2448f82ca1a34953847989be18fc1e5846285a327e44f28f13130900ce23880330ad20abe244847f1c2e1b8c2b1868d1032136403f90790a4900ce2388032834b2de44fc40338ad201ec23f8e170dc61a340038563024a0e0c27f803302d2123c10082af09be41e44f881a4855f0abc146829125b10abe12982a3128a3e34168829282d3137426c816920f100ce2b4847f02823534157803285a30684894823b05a1109e55f8a771e2626f220bc6e31c2d100655d8a770dae26f21fac7291d9a1d8c1d643d9877a10921ebc0ef096904663468118824b15a409242ef85de0f5c1f48b9a87af38042008cae85df37ac6f883f519590b0e1838924855f13dca0742738d62094c419412589020492111c48108ee3aa2092c4771c1901ee2eb836100f6150c8ba8819024a04b42df80bf03b1049640c868d0ac6122426c807f0a8604e48ba836103a2049416141d186c20e4a0bac54f277d007e23e801e80f7175c34683610ad205d403d816903a101ee2eb868d02ea137c111807b00ea00441778b450c0e15a412f8481000e0abc4a28471078609cc6b58db5196237b46cf85ef0b8a0f62177c5d70d1a0d842b492df044607460af83bf03a2057c1df8563025206842df85af015a13fc23e828d1951088e34685630c0e1374248860882eb175c346856306c215a40ba822308e211e470682ef07ae07441c98d4d018244a42868ded09b2194c03f809d19610f5e2b188691b9637b41eb807f20f24bd47a743d799623834003825f09b237f428685df20660abc15e877905023dac4a287110c6d0bbe706868d000e158c30384dd09be35ac15784910bbe2d1489483bf173a36d46f6807505de32c40c883ff12a5088e2eb868d0ac60d847bb822303a20e4c060850d09b20f5c028866887af1a3400384710c320b467068ded1a9a238c70742238ac61a3411180ff05a23dec02a862d07923d3c30a83d700e2109a168c5630d1a088c07f86b106c206e4302807f02f60efc1bf862d05a2050c20b801314dd181630c84208447137411185de82eb175c3468563254e193c31d80f502ea41e4302463b8c76137a327c5d706c2408c07a81d10bae1a342b185692046193c23e817506c206e43338bbb00aa19a687d86aa8ccf1a3444783850d621864168c429008e16bc0a1833f05a21aaa327c0f50c0b181426c463ba54e415460d463784e6367a318c24922461092316c37f0d360d840dc9313216e441412a817902e200b2311c4751571184630886aa8c1f4fdc5a288248c1b4bdc32e8b6e8447137c30383d704460aba305c56915f118261df82ae8c0f143487646058a1a0aba301c253054609ea2ffc7090ae517f61b78a98859b015c16645fba406226c6208e7681eb02fc07a45f38c2218540464067822a019a07ac0c101e917c68d78abc8bcb094c151836124bd178612982a31e06179498e85e08bd705ac87745e58546081c04791fa89fb0d0c27e45bf82d216fa1dfc0bf077d069603a81a48bc302fc01645df86c2143424882af072603040a145d980ea4dfa2d1c54f0b4615c22ebc569074711f41d145cd86921d320b7c56507023b5c0f3816f03f11726295852d140d16fe0af802c810b0d842a182af010a0e4a056c0bf015a143c15745a78612208a111c0bf04450ea61b083a88b37007400881428207040c14945858a621d5228bc1ed0da50efe060802c874b1a1410040c586d24b3a04bcfed1a8d005e3db83430c1d0016002829f05ca005c80183bf14bd005e1728005053e400c00b40878a7a29ec8b4401785ca001400b83a515860d2450a8369010e025c4e74087853e3d2c0618227011e092c0d58619010e01fc06243a5970215841c081e701ae058414f809526ce))) (q (q (ReplayFast.packedGroup 6 0x44040a98174881b054c0a889ea880319ec1cf43cb8ce21aba1a9c63f06a50f060108569000a11f423884ed1c190d461e584d08637153c0f242e384b218da16fc35d04a6248c45842cd86660c9416f4245840e180a10bc34922f21af20b9c2b1179205cc88941c58bca000c18741758cf61e62082c20703de07141704021820a00844b6417183ee0cf41224105820a0d441a4847102e216f41858b3f0ed61e1c2978eba82e305c41a881050042486c0ba417180420d44166831b00660d240b8852f042e15345714217842e0b8a0b8c02106a20b340b842e385c637420b8c17106370dac1b38aa482e300841a882cd020a04e40b8834910820e32171c50306160b8a166c1dd0ad21b8c0198639020a04ec1a88e2f254a08420bac54b027605d41668369140e0c644f342cd8a5e0d24541830d059905d634685250ac612242a181fb02e90b36281821789e62b620b8c30d063504ee34a837b03720d7c13482b10c3643bc09d8fab011a05c4105933b042e00b416e825905990b8e1508a3083170da420641759daa2c2c26c4105878200840828033132e0a841718a7f130e486c4d583670b4104160108033078215a40c584010702159476b810502ea1494238847d051a37241508a52820b00841e0818b0802486c298803305c604142988838880300cc90789da878307742b48033019200844d98a3d016e188c9ab418b868e14c42a78369080215bc281818b27950d4601081dd157104161b587af0f6e1c743b68eb9164a0e3c185819914620d44082431b861629aa171c345068e265a0eec02118f200cc529920f138905d69078a5482cb250c9068932804300849408033128d052e1b3895a8043052c01085250c7e42bc067854b0ba6051a0a5c46902ea0084296814b02ca18141a282a10f7a2ac20b2c52d03d6033c30282a10176059407b414b82ea14b4171814b02ea14b42a685710f6e1db43d7871d00661a644ce8b970b7905d6238860d02ea00cc63c8a4482eb183401981751326056c52341758c1200cc0ad899c8297486c010c14b004224fa05ec0bd128d05369d18962829711d401080330a9e14b42b887af1da6173205ec0bd126d00860198569004211d423e86391c22022631789de80430084296854f08ea15c43d6878b0a4a18fc06a83c0804311d40108a1b006614b42a685d70ae100862388021006614b42a780890ae100862a7852d0041028e1128248811311d42a787b10e0e1ebc3c187ad0f163b34296892714ca10b495580d526c205d405d831b03ba03cc2f48445014605340a580890c8a1f4c24e463786f63ec2200c3470c6e100491a871b03261ada31bceb9068e10040cc92348c5b019c507460d817611e629684788c132174302c03314c917be94089e08bdb02ec4bf45dfa37a27822ebc7af1da617568de89de8ba71eb43c583c0855f0d5415745cda37a251a2e2c97d09e62baa2e0c54b028d062e0c58cbe880314c44634319861a0c621e0c46908010b4e1b083c0859b0b4c16645b189ca2db21edc37307b507261b481c88b1b00cc002430f84a60c3a290c37b0cb509a61bd8268894b1754252444b8aae112a0acc34502b1141e1a3881289ef0da45dc402789ca009a25cc53f115109161ae8244891f0ff42e944638616118a243cf4d0f5d11e62c791bd0c5e141c8aa4427853e109a231c347167d117e29785cc8867186c337808c84bb10cc12e4449869e3fca024c2470496012404e443b8ac64bd434d91ac8067348401944279da6109a039c20724c210ec1238073109602fc0f7443b808e1a5c97d442f80960f22213d1990b19105e7b6919104f9102605c83b10e4110062a5918e81a3034c068844887833f241df43a389120f041d1809c8783012c02384b2874701c403a9192867f06b4168cbbb08490abe1a789a480f301e4037824a84ab3fc464e8cab033232ca10ac59321790466290811884273774706819b196107be10387a71e050696351842482f312242ef413b845a05e425c41198a3e4e2419f40ad84aa02b203dc40907fa331a019c0330ad201ec31192ae806704ec01985690dc604640d2413b968e00cc30d85250d1a080428e80330a4a186c100866f042a15a4238847f1b3e1a3415e825f0276001c7098ded0c9a1c4439b87dd0b8238320b2c7070f6220e209dc3c10baa21ea06fc48909b201fc80d407b80f604ec0b2852f034a07bc1a380df1416308438e8a1b0f5e323a0f7c52f0b8906962b480330c3619c4244856310321a3429284d908e211f4100807f055e2efc10a83bb03ee4bb47a784b6827700cc0b28569074604661c0856509121ac485781bd03f204641de813a832b11c49bd416582ca06540d241c986d60d9c4fa41958a62037c41c87af0e3a1a645054165834a11c429888390f621c1c3db876d0f5e1c7475c93e5015e0e041298565068e14c4019835d095e05940b78ed70426033c13d829f051a0e3c1c8874d01f214941b3819512b9069603d89c30b8a01ec4e188390f5a1e2c2a58471006615a423e81a5082d05961c08253021205947c281f9019e04bc0d4808325f60a7c07c41a58c3642bc2928291040236d42d8866f03de10bc70941758a9610b4234845e806701ec019847902ea06940e4853110721eb43d78ecd0e3a1b5c19c89f712be2de499e8abb112a2a520e4c98501aa152c5aa87ad1d9a) (ReplayFast.packedGroup 6 0x1642093c073070207a40dd8569035a06ac08f812f02c207e412c8ed70a32049c37192730329049e16b828481d31b8c0ca407381d215a407e807303ee05c428d8be10dc62ddc145860c80e703a42c68549078201cc5f3852f127e15c434b87ac820706cc2b787ad1d9a0dc46b08f2101f60ebc0e140e9878201cc4b6893f128e153c5f3858e817b3e8c9dc409d856218dc02b82dc80e701cc04e82a3004206ec0fb8671017a036406b80e922ea212a074c35d04a63ee492980e8817b00840dd81f70ce202f2074c35d04a60e040dd80bd01ae03640fc87c3024e015c97c40bd8702078c08190e0813b00841e08be7000a152405e916f00e70f045f380210a9601cc14f81bb013a0d740fb80fd0b1a14bc2b887ad0f6e1ff43b680e90d620a1a0a5c66f059d03a6340834908be1b9c1c7409d8ad211f41e08be70296152c039829f037602740b9835f0a5e258c2b887b70692117c3b6838f06ce03a485b895a81d30f04074417387821b4a04ec56908fa0f045f380210a9606ec29780050ae21eb43fe80bd063a2f041ed86e5013a0596880895a817b0f0429780bc82970f042a58be700e6096414f83c1054e14bc2b887af0f6e05943b6817312c60d240a5838e82cb0c9419986d481d3252404ec3c10b1e25ba039c3c117ce0e042a580e9013a094c1038f031d8e2d4c98686190a5e15c43d78ed302ca0f44039832682cb18ac32e86b8813b03a41e080210a9615a423e8be7070208845a981ef041a02740b28381052631c460d823316e60b8204ec0e907822f9c2a5822103de08341c08b530ad211f404e816581ae402c4258164813b0e04074822116a60f045f380210a9607bc106809d0c3215a414c8c711e321b0c35341ef8cba19bc335852f0ae21eb43fe825b03de0b3e2fd82010199096e63882250a42000c3508030844303a41e0854b17ce088410682cf215e096a167c6d7128e483c49b425b84b60f045f3854b04421e9c074823304820a5c32585f70d55088612d865d0cde19ac105852f065a15c43d687fd03de17ec28b41ef804200141e082d50dc903a62b4847d07822f9c010838103760b3c074820703de0f443768327017e013406c822081d306ec1c0802107822f9c2b4847d059e1bb49ef84230c32001436c8e5d19aa03a468644238c260084376905f0ad211f41e0824d224611b421189688ddb15a423e8944859f184c337866b000a023435a82cf049a1a9430c86d91d51184e114861304950b5601080050a9214bc2b887af1da64fea167c66b05aa0b3a374c66b0e25132666e8ca50992334235bcfab041506562b481948bf719bc335869f0d6d11b623685fa8dcf0d9c4ae46e5928244044a446818d02259236cc4e509d6259a106c20d236d1b5e06b80d910951b568a88936859f0b3c38946d3819205960b284c719e910de6c784c91d2502f62b880bd0f5d0a1e2b3838103763b5c3b7902301ae0a1c94984368d9f3a342648d848d870d5c97841038666040a35bc201254d1aa62cb85930d3917362e6896c8d37186412646979d9a2a844ad40bd8e3a02f2175c2eb110d0a0614081aa8d27272c27889c08bbf177c50645339f9a1aaa076c34906ba14bc0768532826704cc2ba8baa8d1714bc5bc41058cba0412262c4ed0d16465a1d7c4c5075d1a2e3938b2c8d13440433d88030de6009a32cc3c11299151651591bd1505132e32c82ba817b02f44b643358a8a0cd2225c4e51579009e29881b109061394013844b09951a1627292108d07052408593088d0344044a844cf8b76133a33ec35d056919a62f986aa80bb0dac2978c6d08be139423a805c884f0d740dd837d0562305496d825702350ad633893ab231a1abc35482b5148503b63d784271ba101761a48549071e3bcc02e87630ffa16ec8f186c90cee03b2333d3df239d039e30e80e68ca70da44b54467835a487c357437f8c82190c23342b786fe1a3c0aec15d056d1016329807b880a01ec1c5440587ee100c2028cca8cb7353c6a181911939194e6648cd48c9f01fc0be45178b3a192428b464589d22d9a2ebc42d0bad18ee1b58ede8c1b0dfc36c4609835a181608f812f00591406255868f03f61aa2071c4890a7e15843b78b8101ae05bc07185010a09175e2a891f488d3221423445d38ac2459a15cc37b044a046c15c44b58a7e12d22d0d38b092d162e1aa8a728b13081c78181ef16361a5a281c32504b24b02279c67b17d5124e77791b0871739fc75083ff19ad05364bc896d029a0e2c31c89470c5e02ec249893f09e615041ad92bf17b913ce0648cfb098f02ec05c892e8927099499b414d92f205344b1849312d9099e1b0826688d31b6c06688b30a8211a224ec1b906c209ca249c493110a256a249c6b1092624fc1b392bd128e09bc49b8c5701722e6414f8989060e18ac263894c89270d9c36d858a822f1a3408b414d92fa12744b6896312f213cc2de92bd128e0d840a6826f127d05364b192bd128e0d2429c9159029a16243158253053e09f41038493267913ce95e894706c20b1c9c1893e893b25f424e896d12c624dc1b5889d128e1a6438d87fd215a4e02208c149082112764b6897d12c624dc4ad836b257a02e462b8b99128e262414f830704a618ac5ed894c848b0d7412244939d9a1d8c27e894c88d3159c1c286b1092511169f5822b02f910061b8840082eb)) (q (ReplayFast.packedGroup 6 0x6d609685431fee12cc336903c834b0ed42b841a38a9200942b481a3248e04b437181a508fa06d40e48a52836b06d40e4c4751c2d06d655c836b05423d4c2ba8476834b29940f28ae2834711c42b4847d0a92002c2978639034615c46ee8e110f5e42fc10841a3938a4a044ce416587c20692087cd911d4e12fc74b402f8b2204840d3402786860722012c027004a2e840179035000a152418e8471021e163c52c410f949e2a7c55a82a1187d00be0138025174200142728549046204a4017852b0ad2408c0a490af08fa11c42b687ad0f2631ec33a92a70522408c0a4852b09ca15242b687ad0f2631ec33a92a70c7e22f43c58639215e033c0058461086238446a68db50422043c0da402588e200940138b1d000a002c297816503460d3c0148ebb0f5a1ebc3fe8ed322021afc54f862f1465068e51292811501059652d928115b500960128027163a0014272854d0a5600a423881650ad900a677381630052142c09481a303a5009658e800509ca15242388025001628b457f8a8483532c7400240299dce058c2e14027835200a4013820d03de28fa106c6dd276107be01481c7a41e272a0d4c029004e40d44e58a590a622cac1b38aa68053009c014923f215e002c1b18385206a1494346828f02323fe2014c027070a159c0f781a9000a15242d887ad0f5e1e4c38e8f13005209420d4c1ef137614ac01383850ace071c0f38005029206a20f7c0050a9213942d887af0e3a07bc78992110403002c51541ef800a16c43d78ed3235e00142d887b70eda009c005898f043a0d9c81a89a08053079c0a48028804f07bc013920f14b107be4e580278a5607bc11180270fe63c4a013c20d0a9a0e0412d825104b2058c90b82010cea00142a685b11e6e009a12dc00b247e483c50f4259801609649078a2684b3153400584e524221a2450e4251801600143428a1e844707bc295820d0a9a088c789871d0f5e2202111c36b0a56002c5958a2a841b14ac00587f31e26425451641ef963a00142958b1d0a96071c2b787af1da61eb43fe80a903dd080662783008153485c06b8163015206aa0f7c00b235e269c88089a083d3440476184fc83930c1c31d41a988e215240d441c789ca00120d4c56d0f5a1e4c014c02918f502d68e7822b27d604ac04f80b5169904be097845082cb1eb40aac7fd220216f2092c7ad0ffa0592081c65d094d03ae0758b3681d32a842de400f88e22da2005c0730266040c074800f00e6002c04f89df024a00140aa85b1141d05563db876d043a0d9c4f9412581d201cc005812b001e027c08189df0a5e02d423881c90eca1dac76987870ae215342ef410381d2003c039800b0a5e04ac4ff8c2f198602bc4ef8103021222042a6856b08f22832084c7af1da61754505410381d2003c4ef86391c3618bc505400f80e6002c04f800f02060014084820d0b79042600580730206027c0078005038214bc08484e514b104261b493cb02ae221a04fc12b06be06e4158837b0d6e46a2007c103001e018e297834508e20a843ec400f82060e1c2b48073001604ac05a86e30a5e0af4039810902564ba42388369024a153c2b493c10ae21eb47668eb70292018c0d480950136023c2178481005a3a1c6ae809f093621e400741258ad24f2c0a481a90136088a081c07300164b740958125185e02d4002815508960704081415587061ac4095835f03720ac413491a926761ba2092c1e90a5e2de456441038a9e15bc3d68ecd1542221a069ca0f09ca2852068c3550e3a3b4c2e381c6816b186c34685250c92191c100843326961aaa058c09b0355002e12c82510a9e14bc0f7856f0f5a3b3400589990162267c1b88f21038619d40a490ef05da2642058c54f0ade1eb43c98ecd036604940028aa10906221c3af8b9d0292133422a827080170964128854f0a5e07bc2b787af0f5a161414c800b000a02c415880b506f63fa452340b586ae2cda058c54f0ade1eb47668aa1020628ea005c29904a2161412c852f03de01cc25d825b148a0d5c2a7856f0f5e3b4c38e87ad1d9a01cc0c38ee924f60d5461291510b7602d405882ab01a228ec51983711e42358407d81c30cbe034c00540d18a9e15bc3d787ad03660db49e58315093e1d6c0aa80d116950a66128858504b214bc0f78a450a9e15bc1c187af0e3a01cc1ab839b053e11c490480d5062609c42ff8683038d096614c838304a2153c29781ef0ade1edc3b6886b24221eb47668125000a26ec55083570dba0e6c443934f16ed07be128852f059e07bc4cc84e509e2266c4ca825916f2267a0f7c54f0b0a0b540f7800509ca28fc1ab84710ae206fc3d7836d166e28ca0f7c07310ba111c0f742d596f22992167d20f05320b3c12c8692859f0014166c4e513950a66128920f0a5e0a2e5bc89d484a309440748287a41e262a0e4c2a103921c62142c1c9071d096e34a85ea84b3186c34682590a49049630d868d0a4a049412cc51d0401094607489de84430344128420da63621aa0fbc5ed2792276a0f7c599145d06fe23885a2832b055c27b417380ee4d220b0c1bf05c5052e8e793eb04560612074c38100e603a409390af01ae036430282e1059a052c12086ab0d5e1b2c119823d0529052e03980e9023e42ba093c66b0295047e06b80d90c1103a60f480730ad2049c08f857501d1047e08f812f0342) (ReplayFast.packedGroup 6 0x17c007c063004214c41028549004a003c15283592342292497887af059e15c2007c02100c608142a4801f0ad21b8c034836b0512003a034c531040a15242b486230ae21ebc85f8e7480c7008429882050a92007c03140218042081427580250212348400b89c1024a11c40db405f802e051c0d24021802e01a407081c70a6200842a6856f0f5e1c7419c805f03b2131c9088942804301a407081c703b206fc010800483b316341528359072a3cea0e3c0e102c7051c0e34131802e262a070c0e100d100be0b18131005d071e00b8936837f007c2a4844d24222522092c0171375042600b81d881c334840124017828e005a034c01f0c15005e0df806901c20ae400b895a81c311c40df852f021215344b1806901c215c449f812503ba0012034c109037e01cc0e381fb04623f144a6863f00d24e041764231837e071c084854d03f615c43d78ed30b9a094c0df81c7021215340fd85710f5a0dec4b182a5158e10ac49f4109821206fe0df823104b600940208205050214bc1b58387059e34bc33d80ca8503096c0128041059e14bc1b5939b1b71096e012804105220b3c12d8280852314b42e4924713ed0a061028549004a010400f85710f5a1ff46908a0084b7009402082a913fd08c600f81bf004a010450d41bf8a5e2de43aa81b3040a009400f81bf08e2035441c836d0df21eb4118842d15760aa455242318f1615243af84c30b5907fe1bf81fe841b0c1c14042058b1a00920eed23f03b9018e0318ae2834b081400f820d127225bc17481a4840b007c298852d138d079600f8a9283b3007c4ea41c9803e2b22084c01f12f903a600f8aeb0b8a0794272858c80cf0d841df8f08803f019c005807301d2007a065c88713e6161454c401f80ce01cc005803304a60d743588383037a15a410385e105463c0c993801f25da121431586250d9a032c19a8ef681d3049c118406780ce03a4012865881d3019c297858d0a9203a44d28063150503a6033852f01d21d544f480410cb103a6033810914e9019e0a3852f00ce03a42a5806312d903a60ec8067804a16342a481c900ce03a4298903500c611c42b8828906ce2a8a074d035110e005e00b8b5480cf0424033802501d216320ecc067126d07260e4852f03b216343aa82f483b307242a4852f18ca07640318a0a83b3019c4c5401f8ad2007a0e4c1090392163401289628393042403380e98a9214bc4dd80631571019e0a381c901d207640338947257a25b20ecc1c901d2019c2c681470a5e15240fd85710f6e1db427e81c50b7907260ec80670392081417a830d04a221041c842518542277a102c02500ce153c10282ed0c6908161a1830d103a13dc1028004839307640338343057a00cc1b09175000a051c2a484710a5e15c43d78ed30d7a1974632893f05aa02fc7fb849d0392041a0ecc1d90066019c632862d05e90766002854900ce11c429785710f5a3b3412892c9141d057676985f080cf019c0748109052103a6020802480cf0834084800500ce27fc15d896280cf042412d800500ce150c012812d06c214bc8ba81d90c4615c405f87ad1d9a072407489fe80cf04240ae8033004a2af4033896282bb04240ae800486270a8452c42ed8542251a106c02100660092084cf3d041a042418e82ec841b042442e8005041a13b400584710ae61eb4766919713d10bb600589a5241e28aa106c02500162532084c20d185e0bb40c386dd10ba0424002817f089a35dc0a8898a85db3cf417a802510ba001436e825116aa25c428082ec846b4e04112823485eb009449f4231a51a08c2176c7ad0f5e3b3438e8aa1110e486451c4115822a272a174c5490a9a25da171cf63138a02dc52942d79ec62ae216ac543277904261bc84ab0d1e04220bec07102f90b3e23a8a0a857714bc26241b5836a47da15cc07312990a663b28b248523051c4b141ed8c5207b2147cabd09ca2b0a145cf4d0e510a261a687af25421eda143c68d02d20bd2068c53d01a105d62a98174850314d414442218b2e0ae2100c56104cd07ee5f3814c838f14bc0a64107820e132a0a3c1870781018e23a920b2631009601281fb00c6071c92389df0a9e08040a387af0e3a4c644ce420194a607ee0fd82010a9e11c4906420183f6018c0e3854f248e08044ea86dd08e214bc2b887af037e3b4c1b693fb110e197428942018d1607ea030c0611b3d07ee03181c7248e0094143409181223b6c01640fb9d9a06cc1b880fb04421d6a0e3c1c714b207960f2852b038e018c0fd8c2f05a907ee0e3820126d626720f2c1fb038f00941408063038e30bc17481e515b1071e0e3828180c631e4031828f0502217412880048503483c140852b05150a3e005920f13490a06005802513d24dac4c5427185761c4a134c281035904261ce8cc1064619fa031c10900c6291212dc5490a9e27ea084c10900c6009418d89fe82bb094455e40e18a9e0382084cab900c731940fd8063004a04240ae42599d9a1d8c27e4251971616c2111c3830d1e188210fceab1cfe10f468741fb804a277a0f7d1d30c7e0f3a0d2c4750349072634780ee83473b343fe840b03850656183819482bb170450540ef82ce0dec0ae802c804b072406c802501ae03bc0d181ef0462012c25b81a9835207ec95341ef81b2009406b821e839342bc0d141a983f62ca20d1c1a30351)))) (q (q (q (ReplayFast.packedGroup 6 0x4e0408e926d04fe0904654411d80de4e0415180fd0646047410a82231ea904760379381054611ec187905504fe3db43dd805b1595030e1128fe106f6007c6e3406f80164dd40e280c3029a0a8c1878fbf00ee01bc03c91f30d46508401b8d76823332f421c8e22814b02949af410986d6237207ec253272a3c22078c5411de20102077c53b017203c2046c6b30d6a0232076d421042d038630a80cb8db6032c06cc3832275032e1d291e8818b01d41ef40c380520ea415985e08177002c6ef8cab1aca06ac0c8814c816b150493140ad8016274a04fc5d71511024698381c280fb0ecc2738dee808300a40208ab925022912020c027000a2c740148027000a01042ae85411ff62df423d809f00fa024204fc029004e00140dc92a303aa47dc8f883bd065236ec252409193be4af4505407d86920da453f92cf071e0c4c5328b13145501060148027000a019c5d0804100fa0244951407d818a0da4005807c8123002c32e934d018a02ec35d407d81764b247668763043a28a48d78a5680f7101403d807d07160fec744407d880e4fa2020c00b274900a6690801a803b0d842d783bf04f5006e01380050b52006c0058027000a007434684e2803b002c2718027000a007402082530b520d842b183830a4a04640b484dd25be16fc01480ac803b16a41b0869502d603bc30380bf03ad006e2a08ffb0186006c00e831708f5019e00584e28053094c1b08027000a14947d18fbf0c8e0a3403393990c65009e013812b00520dd477880fd1986142c3b08027005203f404f84bb029616d2014c00b004e47940148ef10a1601f41c08ed70cce049c271407d801600a401391e5016a138a014c00b004e479409581b925a2473c77893130a16143c28884e304a60e0c3ab81bd0da213fc13b81ec804f00a48ee80270122032c0148b7d01b201f406dc0e9094204a422840d9842218e45498e1b03461fbc2a240cb805209bc01389e90e4602fc2d480c316fa2a4c9828a6d06f608b40778ecb0cea0a7c8f14091804e29d203ec9d72502279a013c02923ba00a404884bb01b601f425080d9019603842de84f304a2009a06cc12d23ee08ac07640cb8052036c0488b7d1592036404a80ca81db3f9c0d393eb030903660d68129019501f601480910976036403e40cb819603a62b0830281970d0c0658555032a16f203ec57501361864094811d035601f40c281f9170101f603e807f0c61036e01480c3011e036a070c5f102aa1fba06dc029018606ac03e807702923d2c2a083610726042c129809116fa0a8c149817306ca18fc06d81c101c2154c36488030ea61eac2de40e1910e083457540db80523d2c5be8ac90aa61b240ae880081a70a8c96b40918052034c8c48091044a026c41d861908cd034e01480d301c20366096857481a700a406c83a701a60dec8bf8b7d0a8212ec1128edd01863d7431c850301d20a7c09280ed257e036c146832304ba0bf411081af0d3e1a8c2ed40ed8aa60a7431f80ed06860dac76286c881db03b408441259dba089423d837b047a08fc0d681ab05de04a490f82190d563c5c32b829d258e3efc02d8a0281d31504281822506f631c414a93b3257e3efc78b83231fce086499f911281b300a404880d922960c8c0744109869e04244858535157904264fb928113b103b6a0991af0fde1ff48e989fe8123030c39185a9017e007404840d38052034c7a581d5064603a4070c47b036a145431e40d3805203848a583231fce034c1bd917f16fa12ec112911301d20bf48a28d7d074e1a8c124922f05de07f414f8a4d04da2b32074c37b044a20ec04d911305fa3f8c0b240e18052034c8bf8b7d0a82140c1158fbf18e20a7c1a780cb25c62b2206cc02922fe034c1158fbf0a82140c25d837b044a026c30c829d216618c2069cedd0185032e2f78a0c8053002c5488c79005101a60058fda805300a4010800b00d20104059928115c101a60058069143102ce0058a628053002c014802109c60adc347816701664d3406280bb274614e457040c5801627749408a0881774b9c3f740b380160d841df8a1904a60d3c1b480c5071e0a7c9cc823480e70a8431780bb02b246f2034c00b068615540ca8aae80c74c4435e405f80162a4202ec00b016500d60058a188067002c574402580162bca010c00b1589007e34a8620802f0e040f181e701ae036428a850b07ad003e129835d05be00d413d400b801e002c039820504be0af4012805f00ba0a7c00b848716a9005e297805f004a003c03982050ad2007c00580fd0dc600cc010842706ba005c443867b056a0b34538405f804a003c00580730066081407e801f0ad214bc371805f06de19ec790867d051d017e007800b00e603f40108427153100960078073040a1524005803301fa007c2b486e3004a042402f836701da19f4074405f801e002c0398021084e007c55840218042003c005807301fa15a4102854900660d7400f86e300be018c034836b01da0ad4069406980be003c00580fd13fd018e098805f801e002c03980fd00be008410293050195017e007800b04a603f41ae801f0ad21b8c5f08be30c6d008600f8a1b00421614012c00f001603f40e440218a5e003c00580fd002e007c4c687551379003e0078021004a056c5414025801e005c4d2402183ca003e010800f02c60edc0a3896c8043) (ReplayFast.packedGroup 6 0x1aba08ac1150061041e1b58492820303a45c08095023d03ae24484910285037637081f2810f19c4a05407d8db64582032c36917fa4a6a01fc2b10ec603ac3b2400d94be00344ef803f0166021c4428a650aa602cc1d0899d22fe251c03e8a45110a2994032814d23610196059917f128e01f4522834900ca2002043c0b3110a29948bf894700fa29141b5855306fa00c404382c7064632d43b187fd236219d43104087816645fc4a38107006101f605986e116ea0e6406e8030807f28e400689df14be02cc01f899d16ea2d2452286db14ca0d240f491010062201c8f2876d0e8a251a01fc0b3001a277c01f8a4524921b842bf80cf08ca294c05c91d9088100fe51c800d13be297c059803f0e361ff403e86db2202299203eca39016615848b08a5914a60b0c0188087128e040452593dd00f9040609780e8810f0d1c0a9830b02022d9a01fd31914a5003601f899d022e29141a38a5f001a28e4550872900cb1c746108a52801b02cc4428a65001a00fc4ce8117148a14f453d81ee801b00fc4ce8117148a297c059829f010e00c40328a39110a29941b4800d27c1021e059811d147222142908a650cea021a08ec0b306d2155455081571d9a40a43b1810b27c24ba40658a64822f0394059403f94be15540598147148a1b841ad91d7023a330453289471472045c33d8a59058245bc01f414794be009c0a38946829b19d4290414786d23cc439686f50aaa02cc0a38a6523d218fc06a936114a5051e1b48f310e561bcc39481510aaa051c52c84e9090613340d98b8f08a64a520a3c3691e623b343b18b97103a16f47eb803e823b009c52f411781661b841ad91d7198229942008a38822712242ae853f0db61a3408b829b103222ec2fc832f162e489c1074107933a044406e80b313be041c29f91bf14ca0dc42ad811314be054481441138a7e46fc0938a64820f267405980dd13be044415e8187028229646a78f1309d213d438d871f14be292c766874f020e28e4156830910e1041e442869514ca070c0a490430cb6181c20a8ffa81df0dc4a0340dd8166267408980ef0a7e0372077c0ef020e2672089c56101de26748b381078202001490d8a59147219941568309059504062748a5881df267408882bd030e353c0a080b30a7e174c06ed1bf14ca2c145224063820e149a00bc0631f9e19740a4801681b31b7401240cd996e33ec06e8d30818729943178ae281130224505409f82a2054c4f94079866e015c16d405f8f36051a018c05f00f227a406185d314ea0334536805f018614fc0188a8f013e25348df8a9322023b0c5cb40cd80be221454980c300f227a42b0916714ea0dac06689a50a7a2cac0018a2a819b01e44f4837d00be030c2b0916714ea080406c40c3819a017c03c89e91512030c5498031151e120c04f894d09d2099453a817514da0b1c1b080d994564af454140cd9512027c4a68031151e13a44d281411631030e03c89e900be1b6c06683850d62027c4a68031151e13a42b09023262a2b5c07f80c316322692061c5610a8204044688fe68063017c018814d092a027c4a680c3134a0abc0a0811301b229d402f807913d249240678031013e25346a3818315060e7414f80ee81b3030c4d2807913d2486c536809f129a0d9c185880e81870364018c05f0db6017c03c89e9006226941328a75013e253490d8a6d172e1d94769826f0a8900c6549807913d2017c90d8a6d06de047404f894d00be0c2c231880f00621d9204fc07913d2056402f807913d2036c4d2809f0362030c544853522fe29b425d84830db62a4c2a9867b2202001c40088031e321d2c06886f3181a387204fc0c3151201e44f4809f14ea48fc547848300be49241bb80db134a06c429a857f08ca2a0c05c815b019a2a4c2a991db06b208443f6415b819e18fc2a8842d226e4d8204fc07913d2027c0accb1d151d027e02f807913d2036c4d281b101862a2429a8a830d32027c38d40c380f2030c4f441558aaa054422b414da38a2a2203cc07914ea00fc4d2814d0e521c7434c8a82829b01e49648a748017002c0a6414b80164d320a3c00b09f504c600584f8825b002c4bc412b80162b82094c00b155d04960058ad280f3002c548807915261b7c092803f134a14f490287210f0a2cf454141258b0228aa03cc371007e269495587290e3a4c64541403f80160494548854122ca2a3c092803f15264c145368079238e29d203cc03f152601e44a683711e621cbc402812922d10496005803f15260dc403c894d152204945478f310e5e2014370916914ea04a633a8128824b00fc5498079129a049453a8349167229b434a92c9025300fc5498079129a0d2459c8a6d1d9a1cbc3b1880527c2474c14f835281b3002c54d8a90807f002c548803f03b62a3a01fc00b007e2a2454891d714ea01e44a686db06d20e7c33a80d8807f002c54891d714ea01e44a6888514da0c2c1a4854102522a3c32982a1145612740658361020e48ac01f41298016076c548407980f2009c547407980162a442ae849900f1049e1b8855b08862004394916903be19d4208412580161b84548411d8dc229d2061c0c300162a4411780e88187002c548853f114901e600580f1152100c62218a8880074e04151806f023a03f419182a3061e089430c8079049600c404d800301850476151806f08f6)) (q (ReplayFast.packedGroup 6 0x4a4012836f012e2c7401a855b01a200841538375005602b40f087290e3a468493f80b281a300bc094805d253209640184097819e035490a8034805f0174018802f006a025c01080d1008202b41fa92c881a300bc01a809700420da402e8031081e04b204bc0d1012e02b2068c069005e00d436e80250a7a0a9c8e691a10e364814059409786b60dcc78f402f805e40d4017809702ee10ec0f54097825a0174018802f012e0084186856705ca1a3c3068647063200cc0d4848b0cd2049423f908f08de4dda04bcb75012d00be068802f012e04b2017c0d1015a0174018802f01d9025e90d809681a32dd40334097830e0b94056806900ba00c408880ef0116049406880fb012e040e6b281911bbd025e02e809681f702b40188111030e0b9c186819b031e008436e80fb24d2241485f80250cea198c33088010f2a154c36284d1020618742f48fed05f2128c6ad40d181de061c1728109006a14a40a880d0821303bc0458125010602b402e8031022201a4172810902920434085819b26d61b7430c80fb217e00cc012867507b21e542a9835082170524045812500ba00c4088834d0c8a00cc1de810b1a8d0436056805d006204441a68021061a351c32280550217014c0268dd91b3633bc05b90da821302b4034810920461b8a084c05d006201a41728103020b200438e818082071b74012855305fd03ee081926881df02b402e8031022201a41728105061a00849b580330dba03bc9348905217e009432e88010e2e154c07d82ff030e0b940a4819d09de049404c83bd094e186425b87c1263d03ee03486dd004a154c0dd8373015a01740188111030e0bfc0a48fed033a13bc25b81250776129c0a5811b05ee03ea082c0ad00ba00c408881871a8e32ac0238fed255204f207dc35904ad03be0568025006a00c4172853d01dd03b69b5803281cb00c4088811481c706646ed40e181c2362c738818f19a103860708d8303223312070c1930336328a027c20704fa314402785ae81bb2ad405c89b480b7016c01f40d19ada066c6b240bb8a1a438a01bc0bb006e327c065c19b1ad9028632d80a10312065c6b640a19966063464f40878a1e426a03ec6071ff500fe09580cb007301f4571806f138a04ac01c8a0b0a822e0401f8adf04de294c15091e30cf62a8c33a92bf06460e04310403980fa2b8c01f8adf0072002c40e930500620734551407d825601bc4e28349007e2b7c01c800b110a11a45518a0b0aaa062a01fc12b007e076c571403f807e01bc4e2812b00fa038c505407d807e1224095855d00de271401c800b027200c41868b89092d00fe56c812b00de27142a0803900160d2401f86db06322b8c018807d15462ce45059263026a05ba03ec06f0276271201fc349025601bc4e2803900162d24505807d15c623b459c803e80fb076c095406f80de070401c800b025601f40188b0515c6044c9b58ad880fb01f438d8ecd010e4b24505408780fa1c743b2806f0072002c2578463154501f60378039001604ac34393230216021c56c406f8072002c0958adf00de01f450583690aaa4fbc0a887290e3a05540c0902915b200c40858671097101be56f8039001604ac36d806e80fb2b7c01c800b00fa01be571836b160a14f40188b2b14a6028414f8f4d0b12200403791011545028601c800b160a00c41b5853d1656294c1ae8adf068e0e3c8f187650cf62cdc551407d95be00e4005812b110a3174551867506ce054c03e80310a7a0bca03ec3470072002c095888515460c2c56f81530c8a2b6403e84ef159603841e5407d8072002c18583c714a60d1c56f81530c8a2b64338819f02160f4201fc03102762a8a01cc0390142034401840398256028401891e5138a2ae401c8aa322fe00fc505403982560284018803915be2ae403e8101141501f609580a1006247944e283670a7a0d1c550855502ae1ca4814871d1da6042c9028c2514a602bc10383d10d8249ba01ccab90256157401c8ae30db62c54070847b050e14348ce40398256028401891e5138a00e403e8aa306ce14f41a38b2b14a6081c06e8a0b02da456438d86bd0546041206ed21325de2c6c19540a1857a028409580cb81ca2ae2050c031070e04ac07889c501422a8c1838038814304ac4428ae306d614f4595800314a500fe1a3812b110a2b8c1b8803f071e21ac14f817114a501f6095816b0d2a4fdc30390371ff610543074039807203940954039819600c40958ab9007222145be8aa3138a045c1618ad88073032c01c8041138900e655c8ae3019600c41b5834f071a1d9476991af15b21d8c47d812b036214f40848b270a0e1bac03e8039021a0afc551874922fe0284131861f01f6282a065c0d10196377a068c0dd0255032e09591e5138a2ae40658ae3164a03b40688ad9022e2a8c8bf803f1415032e55c812b23ca27141aa888515460d9c08e83890eca1c743438c25021602dc52992d1019503b629e836b164a141c3b2865d1da603b2068c12b0db6034414c8ae2823b0a7c09582a114a60d7408085a11415045e55c89c500fa0c1c099803080fb045c0958367068e19c45cf8adf00fa1d8c1c6411780620ab408b811d141501f63fe8ecd02562a84505856100fa4404571411d825614fc8df8ae313fa049c56f411786ce04ac2b0807d15c64d9427e91010eca110c56f40ed81da) (ReplayFast.packedGroup 6 0x189466d848481bf037c0c080090aba034c113822500520d841378541077e12449a884dc81bf002413780d3044a00a40bf822705460d8412981170016028407580df0c32038208bc0d3044e0d8411d82330d56180c99385cf017e18cc2d28177275d038678080e081d7105c5dd84a681bf12b404b40d380120d842a083930012034c2ae80eb000600a41378119200e3d3c7ec80df022e002454d80d282330634075817902320024069855d09ba03ac08bc6a3022d05e600480d3005205e20a9d19f0011034e004826f000600a40bf800501d6002c06980090052002c137800302fe348400280eb02a6054420689e3061a040a069c083194a034c092418d801200a400540eb854603aa09bcddf1aca12fc6ed40eb80120d84129826f0a82075c9a2829307060024075826f06c215040eb9345052e06240758003026e001478c88c2831301d485940eb8012000c09b80290a8215740a5804701d6136c2ec8ffa829700241b0919e826f0024014836104de1504586930e822f0a8c12540e189be038400281250296045c09b4183898235ea04bc425012d060639180088023004c00880450a0905de282804505a6031a065c8ad1765020e0418103031e032a0bac5d1085d027635a833b067a0ca4105809c82e312441d54029a3ca00a2085d2db021505b6880800482d712a488f41698a820cc41948019072504fe7d3870e80d3008c009848901d604fc1af806882cf22140044165985600c20b1ce4b1d06246c69c4161864245c200dcdf71972006c70f415d8af20c120adc07f1fbe0952071cd4b01c637fa0a1d2c5050904f60458cb2821b04f42bc810d028505660ac815b1be20444700415b824e04746f541599bfa37b408a8e0e82af3ba493d927f099d05562ae93fe821f043c21b84c1097a3622080d3710309036e6848d0f02563432013c0270009025606c80ad1bf9014e14f8f4c801b002414f8b8101d2025400682090d3609a423d8ca8801b0a7c8018381242603a404a8015170245fc06d81bb053e040430981ad04d20d8c029824d0c2e023413882fb109e00320a6c0f10011050e6f881431c31052e09284c88207040c65541478a524f4c18f40399c3e00e46b9410d821a049c0958e0c821b37bc0868dec828703f4707413d9c4637ec0958e28827738642608d6e8273012c1e1853f26f902ee2ae80bb062201f209bc6cf1cf104d61f183b882630f8c098412d87c60f4a00dc3ff003504ae1fe801a825311cc00d412787f2006a092c4ef0035047e1f8801a823b0fbc00d411b87da006a08bc3eb003504561f4801a82270f9c00d411187ca006a086c4030035007e1bd801e80f30ca403c410b811a20fa084c5411fce011c3ff41058a523fb207ec3f7003503ee55e803126d626ea07ac66f0a6503be2bf80088123030c048808881db03fc0bd86951fbd022e045801a81b311bc00d408180121804040855d1e8103467ae8d7d03561f5205bc5f3049901ee03d8429003502ce0cc819b1ab2451465e40ad879a006a04bc2ef003502161d9801b80da006a039d371271901b694886e10011006e00d8ab280d305849d0401b80362b545c680088083076c004403b96d6002200dc01b14964af4565401b80da27040dc803b00d20104004838700da270400d800b06922ce4502806f84de0022034c06914f901b6034836b00620d7410387d1053e07d42c4406980120e1c03680f1138201bc0348a9d27062812034d36b00d20022037c06d00120e1c07889c126d645fc54e806983d213f4034876480db01b44b48a0506d64e1465a406d80120dac037800503d22a7420e806c80df0dac004806f00e609bc4e040738a7a207c9b5896680df0dac042806d938214f440f896880430c2c1b5834916020082034cad108862b3a033c53d0b15017605c806e80833be454e4039897e381a00dd1e5003500d6036800880673fec004402f81760022015c57b001100962ae80088043141c4079347020e1bac326861d0cf2117200bd02300ee42ba004c069007200ac059834b005e04a400b812d004200d40a7836d0366002418482ad054e0dd436e8025252a070c31f87290e561d4c178915f0e9100ae034800901b2005c0178129025a008401a814f06da002401c8309055a4a540e1863f0e561d4c178821b1921008603480210dba0022010c0250072005c096802f0252155c1b7800916ea02b40108675020a1b1a010c025002e002401c812d005e04a444b82e5054e155c2b2836f16ea02b41a6811103620c24156936b030214f448280330e360b2431587fd0eb6098406f888f0d92093c059863f22d60d6411c400980720084017812906ce005c0968cb50ec63b340158017025a00bc094803900420024059830900e600fa004c3810042005c0968039005e04a41b3800905ca225c01285671602169c056826700650026017812900420d9c01c8017025a019c58085a700121a340568033026e0d8407a82a301f900e602e803080574b2401a4017802e01a436e805d005e04a401083670062010418380ad173200e200bc02f0252009401582e52202201c3b68097054e005a04bc02f0252008402e84fd0061005e012802b05ca009c04b8381005e04a488088011da61c74056848d1a420e5c01880b306820ab405b85370a7a1af401981cb058a005a04bc02f02524c1401a402b805e))) (q (q (ReplayFast.packedGroup 6 0x94051850b0a5245140be8023804601f203ac099012600b2035c0cf01d101162748004802b005402280fc80c729941508ac880b31f548254009801206aa017c0591bbd002604d800880370d1c00d9335143500260178009213100be23d806300d61a8c017815880d702ec042800480c7026c03140559c46015470540638012426400280ad1c15015625f8d76808f040c02a81871fde011c04f8063097604dc2ec805880c73594031841f082a37846ed806b0bc601d204fcd65020601542748063083e106c20a8de11bb2376c03585e3025a1df43e58f9080eb04b43bd8f61026101666b281370982434c32a805880c700cc6ee405987e6001a02ac103024a061c02c805500090166081805908f6040c0c3806300ea412c7f7401986520062047cfbb03063932028c05101c9021e0988f2b0269012e1aa80d50a6a06cc1b8927d22f64b8439486430c821c74769849f0d7a197c0ab402f809601641e2859301be0314002802f0232036443488a2810b0364087407d83a2031c070407b813e2ab40a78a1480c301cc5de405f8a523e6a02ac02501960e8a01ac06d02990026004809b08f5002606f803f001200d402a8243048208ec02f816104fe4d7c05280a70525017e04d8035001201640948055048609046f680851b3e12ec0c380c9087e018402f845880ab026c0948059011e01ec03e907900a901f604d8059025201ec0478ea11cfe044c83c8e9480f7026c09480590c1e002401a807b014a10fc06d821f017201540958b4522b6392c74282eb1cd101ee04d812900b201ec6cf807d010e2d14086805502263a52043c0b10256087c7568e53010e34fa058cea5087e394469e80878192246c12f8ce080fb3a0c7408e7f00aa2d1409f816280f708cc11e829680ab043408f812b1ced00ce235803e80370d1c9ea40098222037c02a801b00f6068401980b10011006e077863902221a8c03e81a1003609d413c8ca8803703bc351807d02be04440d0802f004a00cc7fc80df0a22021c01a801b039e05149d98ce2803703bc351807d0222068415e80df00aa03bc35286a3000e3cb406c801b1bda367c3d48e0c822303bc08886a501be06b40ba803301360022088c11105c2081c31c4111835a0094077802f02221a8c86984d88223037c01981ad02ea00240d681a701be05d421084d70d562ec48ff405580aa3dc2031c111022a046c03141159cd2044c73741119ce239cc0888e6a821b043473e8e79023a3a22086c10d1d260454750410d8222049c74d4009821a0022090d4110011046609c8008822f42c4004410982aa002207ec109001102ee05d800881eb12d4004407d80fa0022078c3a10011021e0438008816b02d400440eb91760022074cb81001103968a5800881c33f9c00440df9ffa0022069c63d0011032e29f8008816f157c00440a38ac2002204ec6db001102362bc800880f315dc00440738a820022031c0fd1ccd015e8df80088033006463c80630546002403185190a2215f419e85230a3e057419886b30d6a00642f9839303ae015c96092bf04564fac804807300f2028c078800b02f600da03cc0090662402428c833d0a46147c288857d02ba1ad419d86b30d620cdc04d8415083608dc9d0829d09623c5c325869f035e1a440bd80de80e7002428c85110afa0cf4291851f02ba006402b833723ca0b7404e800b0d3e05ec01b89b9082a037a031c0090a3214442be833d0a46147c0ae86b30d6a00642f9839300ae0cdc05b82470136106c03192c100e64e8416e866f04520232039c6b50a22147c2588229041d018e004851100320e4c0eb804d00ae0cec19886b104fa02fc3ce81690909006600480190a320cf4291851f0a2215f40ae807300f2105420d932d00c612c203cc009045e1acc35a85f30a3214442be8331066e06ac0d6812101961a7c19f820f00f201fc06940cb80ae4bb42e5803080f30cfc300820e80e7002400c8519067a148c28f85110afa057402b86b50d660cc419b86e10be601cc0d581ad029203fc03c807f07c21aac065812f01ea02341ee80d387aa0bf4074818481971acc02b833b066205149d78673009a0a0c2c984491e8240dc90993b30d360a7c35880cd0112030c2ad837102860b5c5904079835a06ac07f8097067e015416e814480e7002428c833d0a46147c288857d02ba026c00c40638342032a00cc0090a320cf4291851f0a2215f40ae8057066e0064031841500f20b7402380731f16032e26d80e080e7015c19b867105b9018e00580cb1605006619e851f0a3214440058057067600640318b5f00e6050482c828305c62c82031cbc7032e2c0a00cc0090a460cf428f85190a2215f4005815d082a106c00c932d01a50066004800b0a32144402b833b067a0cc428f807302822adc0239059004603fc0b882830032001403181f701122cba070c69f01bf230c00240d381ca2d7a031c151170900a61df8180803b034c1148225003a037c07080630d3a16943548361005208cc475406380120d842a081b90d62157c031827280530024014800b04de08940bf803681c3002413780d3044a00a400e817f06c206040058625264e08cc01b401d8012034c1138041003a0894014836104de15049a88009005200dc005401d801215741148227054617941b0825304de15040dc82330c064c9c00e84911eaa) (ReplayFast.packedGroup 6 0x52c07f80288013000431c807f07c201cc015847b082600d4005800700ae06e4019801904aa1aac07f91831fbe0f5426985271ebe016c0048013009a4b04066832301864b1c0444009806a00b46dd825d041e0152003c035001601b4003803f250201bc5224007800201cc015847b000e0d24004874500a616f40788030801300fc1b58539069218643b187650ffa3b4ca0192f2800f01cc02b806d159200fc95e806f14c9000e03680070012000c564803300da015c01d80412046005c00d8067000a0034005801509d20372001c009000e000c019800f13aa006e04e8508801f003400589d500ae00ec0208067008a272a001c0010012001c03683470036061c007805d007e1a6438e87650e8a3e243b7801500c6000c5584015813a00549b88d00801f00cc007401b800e00cc005800d001f03a406786ad007d002600380330012006c006800f0016008423d80010116034c04c80591961008630c805d007e14ec34c87210aae01ac1d8400f801e18642ab80e9019e00fc29e84092631003e006829f001e00045a28f890ede442c024400f80da0a7c0198021000a0094045800f01d2033c16b845a801f486c03685fd01160004019806d01d21dbc0b780cf01ae082494b88010e0a4bcc0798675015e03ac00780fa804b0034005402188f6025200dc007001200cc01f806b0b0d00260038009003602a400693e10ec6221c3fe8b1d02d9006e000800700120dac0198349001621147c480e90292033c00d93350ec61d943b487fd1da61c1c97987b901ee03e40458619007e14e44178f6325ee0a8c32680251b99006e1a483810aae0dac0dd829f054226740018253110e0c2c5cb810709c21d8c33d863f0ea2001414a821b04521d9c17880310556186c085400980da26ea003c06d004226ec00d80211316001c93e80d514fe1ca4766917b133a0d2476987630c7e4cd414f8009270605cc443930509fa0014018815f0266091401381f11395008600d806900da27fc431836b0a7a2cac4ef80210e361c943fe87fb25e61ee4774927b0bce16ec326862b00ca039a010c355184200fa00dc06d003626ec4ea898b0ab200ec02081b32592272c0028731146e00fa00dc00700da006c02b809d0082059c004803f01723404030810080372b2450d8369255629fc7668a650ec6012c14f801a800f01b40058021000e2b244ea8a1b0a7a0d541b48559255629fc40f818b0e522994018858315610086005806d004226ec4c5834914fe2ce40214021801601b403489ff10c60dac29e8b050aae2cac018802113be09ac4f9406986aa0dc4970803e800f02740208167000a05fc00340679c46023470640658d321c943fd871d0eca0d1c99a829f00063ba44f9865d09fa059202fcef90039016e313864a800f12ec003405580e63aca029c36b1969013e28f8068802b027456b401180220052017c65102d5006600c8bc0804f0d7402740258b6607fa003c07b1aed0006036802f004a000401380a3131600bc0128005014602dc50d89ff06d614f459589df000e27cc33d81e92202478c01880531001001e051802f13fe02dc50d836b0a7a2cac4ef85470a36146428585151df200c49b59365141e1b24033863f0eca001c9f0402f804a000401380b7005e001456489d501aa4b2453f834714ca019414f804b9d9a1d8c39483ad051600c2017c02506e20004013850b0a2a00bc4dd92ab0e52012c0338abc809700040128027009626ea017c025000a4c141b881b30002009c06a92ab14fe45ec8be87290c82190c33b871d1da60d2424f802f0087221c9c1899c805f1a640ab4007a7020942000c02f00020154040800b004a028c28585150086426432a841507e612cc8a28301004a028c003404380aa002c01280a302b600da017c055001600942fa90d31e8201fc01b400180aa0004017805f0002010c02a800b004a095406887d51e823d0c308404380aa002c01280a3016a048c3278037005f009403c400180be0154040800b004a028c00080b50246193c01b909921a6195420a83f30602001e019807b1ad5000602f80550102002c012800501460004294817f00fe193c1f08d7d1f163df47a082550642167432a841525f223dc9a1814700b5000601b82bd01020094051909921a6195420a83f32102001c2ee813b1fde00bc16c93391f46369c2dc92eb0f8e1f147b58ee104060004021808e80bf002c04281411fde017c02a802500fe01f2042c00b010a09540428153064a0c8428581d300aa020401280a303124d1414e408580be0154012859b00fb3d042cf85930ce5017e02a802500be166c7a08f430c223d7202fc0550016009402f80a100f342648698655082a0fcc355405f80aa00941f084a71af9015602f8025000a015401988a280ab017c012800500f2015202fc07d010a026c03c80a300160094002850b0a2a017c08291450ce242ec35784190125017e01280a30a2a045c12a841b00bd026e04280a300fa0094294800b013e19c47f6809a813f0094051851501ea45140198212810b028c03e80250a52002c7c580850137028c01280bd01c602643cb809b0332113c692409b889e345a04cc5ab1c19021603c8085001501f601280a300fa017c00580050127049409e407d80fa002c12a80330016084c03c861905a249ca042c0250146388c0598de880fb)) (q (ReplayFast.packedGroup 3 0x11ec0038057006600640078005001b105401b40058c72410c00288c30cea00340488151011100367018e1b097e35c2004c00100e600ac23d8007006a002420a800d002203fc8a28075009e0422008c0070012003401a814b02a60384191801f088900360388035002201cc9878f4f00450026000803500e600ac23d800700ae002400686390292002c30c809704aa2eec253867501da024411580770199003601a800700660064006817f001f06e402f400d800201cc004802b08f600cc00c800d0c321092006c001030202fc060836100e600ac23d81b900a2106435584d50a4e10d42ca83c922de0072004c07f0012) (q (ReplayFast.packedGroup 2 0x2c003806d001e27fc2de830b008e377a007c001000600d4005800901063fbc039802b08f6001c0078c9f1ad2107c6b787410bc60004039802b083e35bc20d8d670b6e00d46b68fa3268a3b4467380fd015600f424a8121005e123c01c8086801f001401a800b029e16f2002c001001200d400580730056) (ReplayFast.packedGroup 0 0x2000c0398035005611ec0058009001a000c0028009006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29094 : (runProg 6 (evenMask 217) (s29094,get4 s29094 0) p29094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h56 h62 h64 h72 h80 h84 h87 h92 h102 h103 h108 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s29094 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3882,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z906 u20 20),Z5267,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1834,Z6396,Z1834,Z1834⟩,⟨(R u113 Z2617 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z4356 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1145,(R Z5618 u102 102),Z1145,Z1145⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),Z6624,(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨(R Z3023 u60 60),Z7743,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4608 u56 56) u102 102) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1410 u92 92),(R (R Z5970 u16 16) u80 80),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2297 45),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3359⟩,⟨⟨Z562,Z5060,Z562,Z562⟩,⟨(R u93 (R u87 Z1593 87) 93),Z6228,(R u93 (R u87 Z1593 87) 93),(R u93 (R u87 Z1593 87) 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7341,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4087 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z959 u20 20) u23 23),Z5433,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R Z1865 u108 108),Z6458,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2694 49),(R (R (R Z7472 u16 16) u80 80) u108 108),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4455 u56 56) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u8 Z1215 8),(R Z5675 u102 102),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2159,Z6766,Z2159,Z2159⟩,⟨(R u124 Z3080 124),(R Z7797 u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z489,(R (R Z4695 u56 56) u120 120),Z489,Z489⟩,⟨(R u93 Z1484 93),(R (R Z6044 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3455⟩,⟨⟨Z593,Z5115,Z593,Z593⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6288,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2513 113),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4162,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1031 84),Z5458,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1946,(R Z6516 u92 92),Z1946,Z1946⟩,⟨(R u39 Z2801 39),(R Z7538 u64 64),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z290,Z4512,Z290,Z290⟩,⟨Z1321,Z5738,Z1321,Z1321⟩,⟨Z2199,Z6809,Z2199,Z2199⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z508,Z4954,Z508,Z508⟩,⟨Z1500,Z6116,Z1500,Z1500⟩,⟨(R u109 Z2359 109),(R (R Z7157 u64 64) u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3503⟩,⟨⟨Z671,(R (R Z5153 u56 56) u120 120),Z671,Z671⟩,⟨(R Z1759 u102 102),(R (R Z6320 u16 16) u80 80),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2530 49),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4234,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1102,Z5498,Z1102,Z1102⟩,⟨(R u39 Z2001 39),Z6560,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u62 Z2953 62),(R (R Z7672 u64 64) u108 108),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u8 Z357 8),Z4551,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R Z1357 u92 92),(R (R (R Z5807 u56 56) u102 102) u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2240 u108 108),(R Z6882 u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u124 Z3309 124)⟩,⟨⟨Z543,Z5005,Z543,Z543⟩,⟨(R u93 Z1534 93),Z6180,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2412 109),(R (R Z7294 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3613⟩,⟨⟨(R Z748 u16 16),Z5221,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1817 u103 103),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2577 49),(R (R (R Z7438 u16 16) u80 80) u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4050,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z921 84),(R Z5280 u102 102),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1838,Z6414,Z1838,Z1838⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z7459 u16 16) u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u8 Z152 8),Z4429,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u87 Z1180 87),(R (R Z5634 u56 56) u120 120),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u109 Z2110 109),(R Z6644 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3029 124),(R Z7748 u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z455,(R (R Z4659 u56 56) u120 120),Z455,Z455⟩,⟨Z1416,(R Z5988 u92 92),Z1416,Z1416⟩,⟨(R (R u45 Z2312 45) u61 61),Z6993,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3399⟩,⟨⟨Z567,Z5068,Z567,Z567⟩,⟨(R Z1627 u16 16),Z6240,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2494 49),Z7362,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4106 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 (R u84 Z969 84) 87),Z5438,(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨(R Z1870 u108 108),Z6476,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2731,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z227 65),Z4474,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1238 84),Z5692,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2172,(R (R Z6781 u16 16) u80 80),Z2172,Z2172⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R (R Z7802 u64 64) u108 108),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨Z496,(R (R Z4718 u56 56) u120 120),Z496,Z496⟩,⟨(R u93 Z1488 93),(R Z6060 u92 92),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,(R (R Z7073 u16 16) u80 80),Z2329,Z2329⟩,Z3462⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z5127,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6298 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2517 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4175 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1039 84) u92 92),Z5468,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1950,(R Z6526 u92 92),Z1950,Z1950⟩,⟨(R u87 Z2831 87),(R Z7577 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4519 u102 102),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1328,(R (R Z5749 u56 56) u120 120),Z1328,Z1328⟩,⟨Z2209,(R Z6841 u108 108),Z2209,Z2209⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z512,Z4965,Z512,Z512⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z6128 u92 92),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2383 45),(R (R Z7192 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3524⟩,⟨⟨(R Z695 u16 16),Z5173,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1763 u102 102),(R (R Z6326 u16 16) u80 80),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2550 113),(R (R Z7426 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4240 u56 56) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1111,Z5588,Z1111,Z1111⟩,⟨(R u39 Z2032 39),(R Z6574 u108 108),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u124 Z2975 124),(R Z7689 u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4575 u56 56) u120 120),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1368,(R (R Z5843 u56 56) u120 120),Z1368,Z1368⟩,⟨Z2246,(R (R Z6932 u16 16) u80 80),Z2246,Z2246⟩,Z3323⟩,⟨⟨Z547,(R (R Z5017 u56 56) u120 120),Z547,Z547⟩,⟨(R u29 Z1556 29),Z6188,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,(R (R Z7298 u16 16) u80 80),Z2435,Z2435⟩,Z3617⟩,⟨⟨(R Z774 u80 80),(R (R Z5243 u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1821,Z6354,Z1821,Z1821⟩,⟨(R u49 Z2587 49),(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4069,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z925 84),Z5297,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1848,Z6428,Z1848,Z1848⟩,⟨(R u124 Z2662 124),(R (R Z7463 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z176,(R Z4435 u102 102),Z176,Z176⟩,⟨(R u87 Z1193 87),(R (R Z5643 u56 56) u120 120),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 Z2122 109),Z6680,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3033 124),(R Z7767 u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z471,(R (R Z4678 u56 56) u120 120),Z471,Z471⟩,⟨(R (R Z1439 u20 20) u60 60),Z6008,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2316 109),Z7011,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3422⟩,⟨⟨Z574,Z5090,Z574,Z574⟩,⟨(R (R Z1631 u16 16) u64 64),Z6256,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),Z7375,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4119,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1016 84),(R Z5445 u102 102),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z6494 u92 92),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R Z2757 u56 56),(R (R Z7484 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u8 Z249 8),Z4486,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u93 Z1281 93),(R (R Z5704 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2183 u108 108),(R (R Z6785 u16 16) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7831 u64 64) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z500,Z4911,Z500,Z500⟩,⟨(R u93 Z1492 93),Z6092,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2333 45),(R (R Z7077 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3467⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5134 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1712,(R (R (R Z6306 u16 16) u80 80) u92 92),Z1712,Z1712⟩,⟨Z2522,(R (R Z7413 u16 16) u80 80),Z2522,Z2522⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4203,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1065 u23 23),(R Z5475 u102 102),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u39 Z1987 39),Z6538,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2927 113),(R Z7605 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u8 Z302 8),Z4528,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1343,(R (R Z5775 u56 56) u120 120),Z1343,Z1343⟩,⟨Z2214,(R Z6849 u108 108),Z2214,Z2214⟩,Z3258⟩,⟨⟨Z519,Z4991,Z519,Z519⟩,⟨(R u29 Z1508 29),(R Z6144 u108 108),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z7196 u16 16) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3572⟩,⟨⟨(R Z718 u80 80),Z5182,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u39 Z1783 39),(R (R Z6336 u16 16) u80 80),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2554 113),(R (R Z7430 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4322,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1121,Z5601,Z1121,Z1121⟩,⟨(R u39 (R u8 Z2039 8) 39),Z6586,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨(R u124 Z2988 124),(R (R Z7698 u92 92) u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4588,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1381,(R (R Z5859 u56 56) u120 120),Z1381,Z1381⟩,⟨Z2253,(R (R Z6936 u16 16) u80 80),Z2253,Z2253⟩,Z3331⟩,⟨⟨Z554,(R (R Z5038 u56 56) u120 120),Z554,Z554⟩,⟨(R u29 Z1569 29),Z6200,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7302 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3633⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5253,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1826,Z6362,Z1826,Z1826⟩,⟨(R u49 Z2591 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4078,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z934,(R (R Z5303 u56 56) u120 120),Z934,Z934⟩,⟨Z1856,Z6444,Z1856,Z1856⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R (R Z7468 u16 16) u80 80) u108 108),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u84 Z183 84),Z4447,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u87 Z1198 87),(R (R Z5659 u56 56) u120 120),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2150,Z6729,Z2150,Z2150⟩,⟨Z3043,(R Z7775 u64 64),Z3043,Z3043⟩⟩,⟨⟨Z480,Z4691,Z480,Z480⟩,⟨(R u29 Z1473 29),(R Z6028 u64 64),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2320 109),(R (R Z7053 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3434⟩,⟨⟨Z581,Z5095,Z581,Z581⟩,⟨(R (R Z1655 u80 80) u92 92),Z6272,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u113 Z2509 113),(R (R Z7399 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4148,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1022 84),(R (R Z5450 u56 56) u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1937,(R (R Z6506 u92 92) u108 108),Z1937,Z1937⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),Z7509,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u8 Z262 8),(R (R Z4499 u56 56) u120 120),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u93 Z1293 93),(R (R (R Z5721 u56 56) u102 102) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2188 u108 108),(R (R Z6790 u16 16) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,⟨⟨Z504,Z4920,Z504,Z504⟩,⟨(R u93 Z1496 93),Z6106,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7129,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3495⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5143,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1736,(R (R Z6312 u16 16) u80 80),Z1736,Z1736⟩,⟨(R u49 Z2526 49),(R (R Z7417 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3765⟩⟩,⟨⟨⟨Z88,(R Z4219 u102 102),Z88,Z88⟩,⟨(R u93 (R u87 Z1082 87) 93),(R (R Z5490 u56 56) u120 120),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R u39 Z1994 39),Z6548,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u113 Z2939 113),(R (R Z7642 u64 64) u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4538 u56 56) u120 120),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1353,(R (R (R Z5798 u56 56) u102 102) u120 120),Z1353,Z1353⟩,⟨(R Z2236 u108 108),(R Z6862 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3263⟩,⟨⟨Z536,Z4996,Z536,Z536⟩,⟨(R u93 Z1528 93),Z6172,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3585⟩,⟨⟨Z722,Z5211,Z722,Z722⟩,⟨(R Z1812 u103 103),(R (R Z6341 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2558 113),(R (R (R Z7434 u16 16) u80 80) u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4341,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1140,Z5610,Z1140,Z1140⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),(R Z6600 u64 64),(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨Z3017,(R Z7734 u108 108),Z3017,Z3017⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4600 u102 102),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1406,(R (R Z5894 u16 16) u80 80),Z1406,Z1406⟩,⟨(R Z2263 u60 60),(R (R Z6940 u16 16) u80 80),(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3339⟩,⟨⟨Z558,(R (R Z5047 u56 56) u120 120),Z558,Z558⟩,⟨(R u93 Z1583 93),Z6216,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2475,Z7320,Z2475,Z2475⟩,Z3644⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5261,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1830,(R Z6376 u108 108),Z1830,Z1830⟩,⟨(R u113 Z2613 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z907 u20 20),(R Z5268 u102 102),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1835,(R Z6406 u92 92),Z1835,Z1835⟩,⟨Z2628,(R (R Z7456 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z141,Z4422,Z141,Z141⟩,⟨Z1146,(R (R (R Z5621 u56 56) u102 102) u120 120),Z1146,Z1146⟩,⟨(R u45 Z2084 45),(R Z6630 u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3024 u60 60),Z7744,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4619 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1411 u92 92),(R (R Z5972 u16 16) u80 80),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2299 45),Z6956,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3363⟩,⟨⟨Z563,Z5061,Z563,Z563⟩,⟨(R u93 (R u87 Z1594 87) 93),(R (R Z6234 u16 16) u80 80),(R u93 (R u87 Z1594 87) 93),(R u93 (R u87 Z1594 87) 93)⟩,⟨(R u49 Z2490 49),(R Z7344 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4094,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z960 u20 20),(R Z5434 u102 102),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1867,Z6460,Z1867,Z1867⟩,⟨(R u113 Z2708 113),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z218,(R (R Z4456 u56 56) u120 120),Z218,Z218⟩,⟨(R u87 (R u84 Z1228 84) 87),(R (R (R Z5676 u56 56) u102 102) u120 120),(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,⟨Z2161,Z6770,Z2161,Z2161⟩,⟨(R u124 Z3083 124),(R Z7798 u108 108),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z491,(R (R Z4696 u56 56) u120 120),Z491,Z491⟩,⟨(R u93 Z1485 93),Z6048,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),(R (R Z7070 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3456⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z5117,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6293 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2514 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4172,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1034 84),Z5459,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1947,(R Z6518 u92 92),Z1947,Z1947⟩,⟨(R u39 Z2804 39),(R (R Z7551 u64 64) u108 108),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R Z294 u72 72),Z4514,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1322,(R (R Z5739 u56 56) u120 120),Z1322,Z1322⟩,⟨Z2204,(R Z6817 u64 64),Z2204,Z2204⟩,Z3211⟩,⟨⟨Z509,(R Z4957 u102 102),Z509,Z509⟩,⟨(R u29 Z1501 29),Z6120,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2362 109),(R (R Z7173 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3505⟩,⟨⟨(R Z692 u16 16),(R Z5158 u102 102),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1760 u102 102),(R (R (R Z6321 u16 16) u80 80) u108 108),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2531 49),(R (R (R Z7423 u16 16) u80 80) u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4237 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1105,(R (R Z5499 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u39 Z2002 39),Z6564,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u62 Z2964 62),(R Z7686 u64 64),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u8 Z359 8),Z4552,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1358,(R (R (R Z5813 u56 56) u102 102) u120 120),Z1358,Z1358⟩,⟨Z2241,(R (R Z6886 u16 16) u80 80),Z2241,Z2241⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨Z544,(R (R Z5008 u56 56) u120 120),Z544,Z544⟩,⟨(R Z1552 u126 126),Z6182,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2420 109),(R (R Z7295 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3614⟩,⟨⟨(R Z771 u80 80),Z5235,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1818,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1818,Z1818⟩,⟨(R u49 Z2578 49),(R (R (R Z7439 u16 16) u80 80) u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4054,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z922 84),(R (R (R Z5281 u56 56) u102 102) u120 120),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1842,Z6416,Z1842,Z1842⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z159 8),Z4430,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u87 Z1181 87),Z5637,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u109 Z2115 109),(R Z6648 u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3030 124),(R Z7749 u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z459,(R (R Z4660 u56 56) u120 120),Z459,Z459⟩,⟨Z1419,Z5992,Z1419,Z1419⟩,⟨(R u109 Z2313 109),(R Z6994 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3412⟩,⟨⟨Z568,(R (R Z5069 u56 56) u120 120),Z568,Z568⟩,⟨(R Z1628 u64 64),Z6244,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2496 49),(R Z7363 u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4107 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z970 84),(R (R Z5439 u56 56) u120 120),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1871,Z6478,Z1871,Z1871⟩,⟨Z2734,(R (R Z7480 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z233 65),Z4475,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,Z5693,Z1254,Z1254⟩,⟨Z2179,(R (R (R Z6782 u16 16) u80 80) u92 92),Z2179,Z2179⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),Z7803,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z497,(R (R Z4719 u56 56) u120 120),Z497,Z497⟩,⟨(R u93 Z1489 93),(R Z6074 u108 108),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),(R (R Z7074 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3463⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R Z5129 u102 102),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6300 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4176 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1040 84) u92 92),(R (R Z5469 u56 56) u120 120),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨(R u39 Z1978 39),(R Z6528 u92 92),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R (R Z2834 u103 103) u120 120),Z7589,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R Z298 u102 102),Z4525,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1330,(R (R (R Z5757 u56 56) u102 102) u120 120),Z1330,Z1330⟩,⟨Z2210,Z6842,Z2210,Z2210⟩,Z3242⟩,⟨⟨Z513,Z4981,Z513,Z513⟩,⟨(R u29 Z1505 29),Z6130,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7193 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3525⟩,⟨⟨Z696,(R (R Z5174 u56 56) u120 120),Z696,Z696⟩,⟨Z1765,(R (R Z6328 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u113 Z2551 113),(R (R (R Z7427 u16 16) u80 80) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4250,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1114,(R Z5589 u102 102),Z1114,Z1114⟩,⟨(R u39 (R u8 Z2034 8) 39),(R Z6576 u108 108),(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨(R u124 Z2976 124),(R (R Z7690 u92 92) u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4576 u56 56) u120 120),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1369,(R (R Z5849 u56 56) u120 120),Z1369,Z1369⟩,⟨Z2247,(R (R Z6933 u16 16) u80 80),Z2247,Z2247⟩,Z3324⟩,⟨⟨Z548,(R Z5024 u102 102),Z548,Z548⟩,⟨(R u29 Z1557 29),(R Z6190 u92 92),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2440,(R (R Z7299 u16 16) u80 80),Z2440,Z2440⟩,Z3618⟩,⟨⟨Z776,Z5247,Z776,Z776⟩,⟨Z1822,Z6356,Z1822,Z1822⟩,⟨(R u49 Z2588 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4070,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,Z5298,Z926,Z926⟩,⟨Z1850,Z6432,Z1850,Z1850⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z7465 u16 16) u80 80),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R u84 Z177 84),Z4441,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u87 Z1195 87),(R (R Z5649 u56 56) u120 120),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2133,Z6692,Z2133,Z2133⟩,⟨(R u124 Z3034 124),(R Z7769 u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z472,(R (R Z4679 u56 56) u120 120),Z472,Z472⟩,⟨(R u29 Z1468 29),Z6012,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2317 109),(R Z7017 u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3427⟩,⟨⟨Z575,Z5091,Z575,Z575⟩,⟨(R (R Z1632 u16 16) u64 64),Z6260,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),(R Z7376 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4122,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1018 84),Z5447,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u109 Z1917 109),(R Z6496 u92 92),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u8 Z251 8),Z4490,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u93 Z1286 93),(R (R Z5713 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2184 u108 108),(R (R (R Z6786 u16 16) u80 80) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z501,(R Z4912 u102 102),Z501,Z501⟩,⟨(R u93 Z1493 93),Z6096,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2334 45),(R (R Z7078 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3488⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5139 u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1723,(R (R (R Z6308 u16 16) u80 80) u92 92),Z1723,Z1723⟩,⟨(R u49 Z2523 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4206,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 (R u87 Z1070 87) 93),(R (R (R Z5477 u56 56) u102 102) u120 120),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨(R u39 Z1989 39),(R Z6542 u108 108),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u113 Z2928 113),Z7606,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u8 Z305 8),Z4531,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1350,(R (R Z5779 u56 56) u120 120),Z1350,Z1350⟩,⟨Z2230,(R Z6855 u64 64),Z2230,Z2230⟩,Z3259⟩,⟨⟨Z522,Z4992,Z522,Z522⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6154,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2394 45),(R (R Z7197 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3575⟩,⟨⟨(R Z719 u80 80),(R (R Z5183 u56 56) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1789,(R (R Z6337 u16 16) u80 80),Z1789,Z1789⟩,⟨(R u113 Z2555 113),(R (R Z7431 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4331,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1133,Z5602,Z1133,Z1133⟩,⟨(R u8 Z2043 8),Z6588,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R Z2997 u126 126),(R (R Z7705 u92 92) u108 108),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4594 u102 102),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1383,(R (R Z5865 u56 56) u120 120),Z1383,Z1383⟩,⟨Z2255,(R (R Z6937 u16 16) u80 80),Z2255,Z2255⟩,Z3333⟩,⟨⟨Z555,Z5042,Z555,Z555⟩,⟨(R u93 Z1580 93),Z6202,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7304 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3639⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5254 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1827,Z6364,Z1827,Z1827⟩,⟨(R u113 Z2603 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4079,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z936,(R (R Z5309 u56 56) u120 120),Z936,Z936⟩,⟨Z1857,(R Z6450 u92 92),Z1857,Z1857⟩,⟨Z2681,(R (R (R Z7469 u16 16) u80 80) u108 108),Z2681,Z2681⟩⟩,⟨⟨(R u84 Z187 84),Z4450,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u87 Z1199 87),Z5666,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2151,(R (R Z6733 u16 16) u80 80),Z2151,Z2151⟩,⟨Z3044,(R Z7776 u108 108),Z3044,Z3044⟩⟩,⟨⟨Z483,Z4692,Z483,Z483⟩,⟨(R u29 Z1474 29),Z6036,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2321 109),(R Z7061 u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3451⟩,⟨⟨Z585,Z5096,Z585,Z585⟩,⟨(R Z1656 u80 80),Z6276,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2510 113),(R (R (R Z7400 u16 16) u80 80) u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4154 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1025 84),Z5453,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1940,(R (R Z6508 u92 92) u108 108),Z1940,Z1940⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7511 u64 64),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u8 Z263 8),(R (R Z4500 u56 56) u120 120),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1304,(R Z5724 u102 102),Z1304,Z1304⟩,⟨Z2189,(R (R Z6791 u16 16) u80 80),Z2189,Z2189⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨Z505,(R Z4928 u102 102),Z505,Z505⟩,⟨(R u93 Z1497 93),Z6108,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2338 45),(R Z7136 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3496⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5144 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1752,(R (R Z6314 u16 16) u80 80),Z1752,Z1752⟩,⟨(R u49 Z2527 49),(R (R Z7418 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4220 u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 (R u87 Z1083 87) 93),Z5493,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨(R u39 Z1996 39),Z6552,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2942,(R Z7651 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4539 u56 56) u120 120),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1354 u92 92),(R Z5801 u102 102),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2237 u108 108),(R Z6863 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u124 Z3296 124)⟩,⟨⟨Z539,(R (R Z4998 u56 56) u120 120),Z539,Z539⟩,⟨(R u93 Z1529 93),(R (R Z6173 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2398 45),(R Z7220 u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3589⟩,⟨⟨Z724,(R Z5213 u102 102),Z724,Z724⟩,⟨(R Z1813 u103 103),(R (R Z6342 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2574,(R (R (R Z7435 u16 16) u80 80) u92 92),Z2574,Z2574⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4342,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1142,Z5611,Z1142,Z1142⟩,⟨(R (R (R (R Z2079 u72 72) u102 102) u103 103) u120 120),(R Z6602 u108 108),(R (R (R (R Z2079 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2079 u72 72) u102 102) u103 103) u120 120)⟩,⟨Z3018,(R Z7740 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R (R Z4605 u56 56) u102 102) u120 120),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R Z1407 u92 92),Z5902,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R Z2265 u60 60),(R (R Z6941 u16 16) u80 80),(R Z2265 u60 60),(R Z2265 u60 60)⟩,Z3351⟩,⟨⟨Z559,Z5050,Z559,Z559⟩,⟨(R u93 (R u87 Z1590 87) 93),Z6218,(R u93 (R u87 Z1590 87) 93),(R u93 (R u87 Z1590 87) 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7322,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3647⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5262,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1831,Z6384,Z1831,Z1831⟩,⟨(R u113 Z2614 113),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3885,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z908,(R (R Z5273 u56 56) u120 120),Z908,Z908⟩,⟨Z1836,(R Z6408 u92 92),Z1836,Z1836⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7457 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u8 Z146 8),Z4426,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1147,(R Z5624 u102 102),Z1147,Z1147⟩,⟨(R u45 Z2095 45),(R Z6632 u108 108),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z3026 124),Z7746,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4620 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1412,Z5976,Z1412,Z1412⟩,⟨(R u45 Z2302 45),Z6974,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3393⟩,⟨⟨Z564,Z5062,Z564,Z564⟩,⟨(R u93 Z1595 93),(R (R Z6236 u16 16) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2492 49),(R Z7355 u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4098,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 (R u84 Z967 84) 87),Z5436,(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨(R Z1868 u108 108),(R Z6466 u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2713 113),(R (R Z7476 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4466,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1229 87),(R Z5679 u102 102),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2170,(R Z6772 u108 108),Z2170,Z2170⟩,⟨(R u124 Z3089 124),(R Z7799 u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z492,Z4706,Z492,Z492⟩,⟨(R u93 Z1486 93),Z6052,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),(R (R (R Z7071 u16 16) u80 80) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3458⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5123 u56 56) u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6294 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4173 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1036 84) u92 92),(R (R Z5460 u56 56) u120 120),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1948,(R Z6522 u92 92),Z1948,Z1948⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z7567 u92 92),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4515,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1323,(R (R Z5743 u56 56) u120 120),Z1323,Z1323⟩,⟨Z2205,(R Z6830 u92 92),Z2205,Z2205⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z510,Z4961,Z510,Z510⟩,⟨(R u29 Z1502 29),Z6122,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R Z7188 u16 16) u80 80),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3506⟩,⟨⟨(R Z693 u16 16),(R (R (R Z5161 u56 56) u102 102) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1761 u102 102),(R (R (R Z6322 u16 16) u80 80) u108 108),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2532 49),(R (R Z7424 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4238 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1107,(R (R Z5505 u56 56) u120 120),Z1107,Z1107⟩,⟨Z2030,(R Z6568 u64 64),Z2030,Z2030⟩,⟨(R u62 Z2965 62),(R Z7687 u64 64),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u8 Z360 8),Z4566,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1359 u92 92),Z5838,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2243,(R (R Z6902 u16 16) u80 80),Z2243,Z2243⟩,Z3318⟩,⟨⟨Z545,Z5011,Z545,Z545⟩,⟨Z1553,Z6184,Z1553,Z1553⟩,⟨(R u109 Z2421 109),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3615⟩,⟨⟨(R Z772 u80 80),Z5236,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1819,Z6350,Z1819,Z1819⟩,⟨(R u49 Z2579 49),(R (R (R Z7441 u16 16) u80 80) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4055,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z923 84),(R Z5284 u102 102),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1845,Z6418,Z1845,Z1845⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z7461 u16 16) u80 80) u108 108),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R Z165 u20 20),Z4431,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u87 Z1184 87),Z5638,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u109 Z2116 109),Z6664,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3031 124),(R Z7752 u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z465,Z4670,Z465,Z465⟩,⟨Z1425,Z5996,Z1425,Z1425⟩,⟨(R u109 Z2314 109),(R Z7009 u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3413⟩,⟨⟨Z569,Z5072,Z569,Z569⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6250 u92 92),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2497 49),(R Z7369 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4108 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z979 87),Z5442,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6484,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u62 Z2743 62),(R (R Z7481 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z244,Z4476,Z244,Z244⟩,⟨(R u29 Z1255 29),(R (R Z5694 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2180,(R (R Z6783 u16 16) u80 80),Z2180,Z2180⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),Z7804,(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨Z498,(R (R Z4720 u56 56) u120 120),Z498,Z498⟩,⟨(R u93 Z1490 93),(R Z6076 u108 108),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),(R (R (R Z7075 u16 16) u80 80) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3464⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z5132,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6302 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2519 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4195,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1041 84) u92 92),Z5472,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R u39 Z1983 39),Z6534,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u49 Z2895 49),(R Z7590 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4526,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1341,(R Z5760 u102 102),Z1341,Z1341⟩,⟨Z2211,(R Z6847 u64 64),Z2211,Z2211⟩,Z3245⟩,⟨⟨Z517,(R (R Z4987 u56 56) u120 120),Z517,Z517⟩,⟨(R u29 Z1506 29),Z6134,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2385 45),(R (R Z7194 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3531⟩,⟨⟨Z714,Z5178,Z714,Z714⟩,⟨(R u39 Z1770 39),(R (R Z6330 u16 16) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2552 113),(R (R Z7428 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4251,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1118,(R (R Z5594 u56 56) u120 120),Z1118,Z1118⟩,⟨(R u39 Z2035 39),Z6580,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 Z2986 124),(R (R Z7696 u64 64) u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u8 Z369 8),Z4586,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1370,(R (R Z5853 u56 56) u120 120),Z1370,Z1370⟩,⟨Z2249,(R (R Z6934 u16 16) u80 80),Z2249,Z2249⟩,Z3325⟩,⟨⟨Z550,(R (R (R Z5025 u56 56) u102 102) u120 120),Z550,Z550⟩,⟨(R u29 Z1565 29),(R Z6192 u92 92),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2456 u64 64),(R (R (R Z7300 u16 16) u80 80) u108 108),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3619⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5249 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1823,(R Z6358 u92 92),Z1823,Z1823⟩,⟨(R u49 Z2589 49),(R (R Z7445 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4074,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z927,(R (R Z5299 u56 56) u120 120),Z927,Z927⟩,⟨Z1851,Z6436,Z1851,Z1851⟩,⟨(R u124 Z2668 124),(R (R Z7466 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u84 Z181 84),Z4442,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u87 Z1196 87),(R Z5654 u102 102),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2136,Z6704,Z2136,Z2136⟩,⟨(R u124 Z3035 124),Z7770,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z475,(R (R Z4680 u56 56) u120 120),Z475,Z475⟩,⟨(R u29 Z1470 29),Z6020,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2318 109),(R (R Z7021 u64 64) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3430⟩,⟨⟨Z579,Z5092,Z579,Z579⟩,⟨Z1641,Z6264,Z1641,Z1641⟩,⟨(R u113 Z2507 113),(R (R Z7382 u64 64) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4138,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1019 84),Z5448,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z6500 u92 92),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7486 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u8 Z258 8),Z4491,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u93 Z1287 93),(R Z5718 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2185 u108 108),(R (R Z6787 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z502,Z4916,Z502,Z502⟩,⟨(R u93 Z1494 93),Z6102,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7080 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3489⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5141,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1733,(R (R Z6309 u16 16) u80 80),Z1733,Z1733⟩,⟨(R u49 Z2524 49),(R (R Z7415 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4211,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1076 93),(R Z5480 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1990 39),(R Z6544 u108 108),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u113 Z2933 113),(R (R Z7617 u64 64) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z4532,(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1351,(R (R Z5785 u56 56) u120 120),Z1351,Z1351⟩,⟨Z2231,(R Z6856 u108 108),Z2231,Z2231⟩,Z3260⟩,⟨⟨Z524,(R Z4993 u102 102),Z524,Z524⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6156,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2395 45),(R (R Z7199 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3581⟩,⟨⟨(R Z720 u80 80),(R (R Z5189 u56 56) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1799,(R (R Z6338 u16 16) u80 80),Z1799,Z1799⟩,⟨(R u113 Z2556 113),(R (R Z7432 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4334 u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1134,(R (R Z5604 u56 56) u120 120),Z1134,Z1134⟩,⟨(R u8 Z2045 8),Z6592,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2999,(R (R Z7711 u64 64) u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u8 Z376 8),(R Z4595 u102 102),(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1386,Z5886,Z1386,Z1386⟩,⟨Z2257,(R (R Z6938 u16 16) u80 80),Z2257,Z2257⟩,Z3335⟩,⟨⟨Z556,(R (R Z5043 u56 56) u120 120),Z556,Z556⟩,⟨(R u93 (R u87 Z1581 87) 93),(R Z6208 u108 108),(R u93 (R u87 Z1581 87) 93),(R u93 (R u87 Z1581 87) 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7305 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3641⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5257,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1828,Z6366,Z1828,Z1828⟩,⟨(R u113 Z2604 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4080,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z957 u20 20) u23 23),Z5431,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1860,(R Z6452 u92 92),Z1860,Z1860⟩,⟨(R u49 Z2682 49),(R (R (R Z7470 u16 16) u80 80) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z189 u72 72),Z4452,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u87 Z1200 87),(R (R Z5668 u56 56) u120 120),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2152,(R (R Z6749 u16 16) u80 80),Z2152,Z2152⟩,⟨Z3051,(R (R Z7781 u64 64) u108 108),Z3051,Z3051⟩⟩,⟨⟨Z486,(R (R Z4693 u56 56) u120 120),Z486,Z486⟩,⟨(R u29 Z1475 29),Z6040,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2322 109),(R Z7067 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3452⟩,⟨⟨(R Z587 u16 16),(R (R Z5098 u56 56) u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1657 u80 80) u92 92),Z6280,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u113 Z2511 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4155 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1027 84),(R Z5455 u102 102),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1943,(R Z6510 u92 92),Z1943,Z1943⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R Z7521 u64 64) u92 92),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z267,Z4510,Z267,Z267⟩,⟨Z1307,(R (R Z5734 u56 56) u120 120),Z1307,Z1307⟩,⟨Z2197,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2197,Z2197⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z506,Z4932,Z506,Z506⟩,⟨(R u93 Z1498 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z7145 u108 108),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3498⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5147,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1753,(R (R Z6316 u16 16) u80 80),Z1753,Z1753⟩,⟨(R u49 Z2528 49),(R (R Z7419 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4230,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1088 93),Z5494,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u39 Z1998 39),Z6554,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2946,(R Z7660 u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4540 u56 56) u120 120),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1355 u92 92),(R Z5802 u102 102),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2238 u108 108),(R Z6867 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u124 Z3297 124)⟩,⟨⟨Z541,Z5001,Z541,Z541⟩,⟨(R u93 Z1531 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),(R Z7271 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3591⟩,⟨⟨(R Z746 u16 16),Z5217,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1814 u103 103),(R (R Z6344 u16 16) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2575,(R (R (R Z7436 u16 16) u80 80) u92 92),Z2575,Z2575⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4354 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1143,(R (R Z5613 u56 56) u120 120),Z1143,Z1143⟩,⟨(R (R (R (R Z2080 u72 72) u102 102) u103 103) u120 120),(R Z6604 u108 108),(R (R (R (R Z2080 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2080 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R Z3020 u60 60),(R Z7741 u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4606 u56 56) u102 102) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1408 u92 92),Z5942,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2266 u60 60),(R (R Z6943 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3352⟩,⟨⟨Z560,(R (R Z5053 u56 56) u120 120),Z560,Z560⟩,⟨(R u93 Z1591 93),Z6220,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7323,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3649⟩,⟨⟨Z883,Z5263,Z883,Z883⟩,⟨Z1832,Z6386,Z1832,Z1832⟩,⟨(R u113 Z2615 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3886,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z920 84),(R Z5278 u102 102),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1837,Z6412,Z1837,Z1837⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z7458 u16 16) u80 80),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u8 Z148 8),Z4428,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u87 Z1177 87),Z5632,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u45 Z2096 45),(R Z6636 u108 108),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u124 Z3028 124),(R Z7747 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4658 u56 56) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1414,Z5980,Z1414,Z1414⟩,⟨(R u45 Z2303 45),Z6979,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3395⟩,⟨⟨Z565,(R Z5064 u102 102),Z565,Z565⟩,⟨Z1606,Z6238,Z1606,Z1606⟩,⟨(R u49 Z2493 49),(R Z7361 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4099,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 (R u84 Z968 84) 87),Z5437,(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨(R Z1869 u108 108),(R Z6468 u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2719 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4467,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 (R u84 Z1232 84) 87),(R (R Z5689 u56 56) u120 120),(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨Z2171,(R (R Z6780 u16 16) u80 80),Z2171,Z2171⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z7801 u108 108),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z495,(R (R Z4717 u56 56) u120 120),Z495,Z495⟩,⟨(R u93 Z1487 93),Z6056,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2328 109),(R (R Z7072 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3460⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z5126,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6296 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2516 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4174 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1037 84) u92 92),Z5463,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1949,(R Z6524 u92 92),Z1949,Z1949⟩,⟨(R u87 Z2828 87),Z7576,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4518 u102 102),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1327,Z5746,Z1327,Z1327⟩,⟨Z2207,Z6840,Z2207,Z2207⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z511,(R (R Z4962 u56 56) u120 120),Z511,Z511⟩,⟨(R u29 Z1503 29),(R Z6126 u92 92),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2382,(R (R (R Z7191 u16 16) u80 80) u92 92),Z2382,Z2382⟩,Z3521⟩,⟨⟨(R Z694 u16 16),(R Z5164 u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1762,(R (R (R Z6324 u16 16) u80 80) u108 108),Z1762,Z1762⟩,⟨(R u113 Z2549 113),(R (R Z7425 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4239 u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1108,Z5587,Z1108,Z1108⟩,⟨(R u39 Z2031 39),Z6572,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R Z2970 u60 60),(R Z7688 u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u8 Z363 8),Z4568,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1360,(R (R Z5839 u56 56) u120 120),Z1360,Z1360⟩,⟨Z2244,(R (R Z6917 u16 16) u80 80),Z2244,Z2244⟩,Z3321⟩,⟨⟨Z546,Z5014,Z546,Z546⟩,⟨(R u29 Z1554 29),Z6186,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2424 109),(R (R Z7297 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3616⟩,⟨⟨(R Z773 u80 80),(R Z5238 u102 102),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1820,Z6352,Z1820,Z1820⟩,⟨(R u49 Z2586 49),(R (R (R Z7442 u16 16) u80 80) u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4062,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z924 84),(R (R Z5294 u56 56) u120 120),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1847,(R Z6424 u108 108),Z1847,Z1847⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z7462 u16 16) u80 80),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u84 Z175 84),(R Z4434 u102 102),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u87 Z1190 87),(R (R Z5639 u56 56) u120 120),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 Z2121 109),Z6668,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3032 124),(R (R Z7753 u64 64) u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z469,Z4673,Z469,Z469⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z6004 u108 108),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2315 109),Z7010,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3417⟩,⟨⟨Z573,Z5089,Z573,Z573⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6252 u92 92),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2502 49),(R Z7370 u108 108),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3684⟩⟩,⟨⟨⟨Z35,Z4118,Z35,Z35⟩,⟨(R u87 Z980 87),Z5443,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6488,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u62 Z2754 62),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z247,(R Z4479 u102 102),Z247,Z247⟩,⟨(R u29 Z1267 29),(R (R Z5698 u56 56) u120 120),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2182,(R (R Z6784 u16 16) u80 80),Z2182,Z2182⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z7816 u64 64),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨Z499,Z4906,Z499,Z499⟩,⟨(R u93 Z1491 93),Z6084,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7076 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3465⟩,⟨⟨Z618,Z5133,Z618,Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6304 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z7411 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4202,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1042,(R Z5474 u102 102),Z1042,Z1042⟩,⟨(R u39 Z1984 39),Z6536,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2921 113),(R Z7596 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z300,Z4527,Z300,Z300⟩,⟨Z1342,(R (R Z5770 u56 56) u120 120),Z1342,Z1342⟩,⟨Z2212,Z6848,Z2212,Z2212⟩,Z3254⟩,⟨⟨Z518,Z4990,Z518,Z518⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z6142 u108 108),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2386 45),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3566⟩,⟨⟨Z715,(R (R Z5179 u56 56) u120 120),Z715,Z715⟩,⟨(R u39 Z1782 39),(R (R Z6332 u16 16) u80 80),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2553 113),(R (R Z7429 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4318,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1119,Z5598,Z1119,Z1119⟩,⟨(R u39 (R u8 Z2037 8) 39),Z6584,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨(R u124 Z2987 124),(R Z7697 u92 92),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u8 Z372 8),Z4587,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1380,Z5856,Z1380,Z1380⟩,⟨Z2251,(R (R (R Z6935 u16 16) u80 80) u92 92),Z2251,Z2251⟩,Z3328⟩,⟨⟨Z551,(R Z5028 u102 102),Z551,Z551⟩,⟨(R u29 Z1566 29),Z6194,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7301 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3620⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5252,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1824,(R Z6360 u92 92),Z1824,Z1824⟩,⟨(R u49 Z2590 49),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4075,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z929,Z5302,Z929,Z929⟩,⟨Z1854,Z6440,Z1854,Z1854⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z182,Z4446,Z182,Z182⟩,⟨(R u87 Z1197 87),Z5656,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2144,(R (R Z6716 u16 16) u80 80),Z2144,Z2144⟩,⟨Z3038,Z7774,Z3038,Z3038⟩⟩,⟨⟨Z478,Z4690,Z478,Z478⟩,⟨(R u29 Z1471 29),Z6024,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2319 109),(R (R Z7038 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3433⟩,⟨⟨Z580,(R Z5093 u102 102),Z580,Z580⟩,⟨(R (R Z1653 u80 80) u92 92),(R Z6268 u108 108),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u113 Z2508 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4142,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1021 84),Z5449,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1936,(R Z6502 u92 92),Z1936,Z1936⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u8 Z261 8),(R (R Z4498 u56 56) u120 120),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u93 Z1292 93),(R Z5720 u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2186 u108 108),(R (R Z6788 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u62 Z3175 62)⟩,⟨⟨Z503,(R (R Z4917 u56 56) u120 120),Z503,Z503⟩,⟨(R u93 Z1495 93),Z6104,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2336 45),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3493⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5142,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1735,(R (R Z6310 u16 16) u80 80),Z1735,Z1735⟩,⟨(R u49 Z2525 49),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4215,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1077 93),Z5489,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1993 39),Z6546,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u113 Z2934 113),(R Z7641 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u87 Z340 87),Z4534,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1352,(R Z5797 u102 102),Z1352,Z1352⟩,⟨Z2235,Z6857,Z2235,Z2235⟩,Z3261⟩,⟨⟨Z531,Z4995,Z531,Z531⟩,⟨(R u93 Z1527 93),Z6170,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z7200 u16 16) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3582⟩,⟨⟨(R Z721 u80 80),Z5209,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1800,(R (R Z6340 u16 16) u80 80),Z1800,Z1800⟩,⟨(R u113 Z2557 113),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4335 u102 102),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1137,Z5607,Z1137,Z1137⟩,⟨(R u8 Z2048 8),Z6596,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z3011,Z7733,Z3011,Z3011⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4596 u102 102),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1402,Z5890,Z1402,Z1402⟩,⟨Z2260,(R (R (R Z6939 u16 16) u80 80) u108 108),Z2260,Z2260⟩,Z3337⟩,⟨⟨Z557,Z5046,Z557,Z557⟩,⟨(R u93 Z1582 93),Z6212,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2469,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2469,Z2469⟩,Z3642⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5259 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1829,Z6368,Z1829,Z1829⟩,⟨(R u113 Z2612 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4086 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z958 u20 20) u23 23),Z5432,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1863,Z6454,Z1863,Z1863⟩,⟨(R u49 Z2688 49),(R (R (R Z7471 u16 16) u80 80) u108 108),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z194,(R (R Z4454 u56 56) u120 120),Z194,Z194⟩,⟨Z1201,(R Z5673 u102 102),Z1201,Z1201⟩,⟨Z2156,(R (R Z6764 u16 16) u80 80),Z2156,Z2156⟩,⟨(R u124 Z3079 124),(R Z7795 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z488,(R (R Z4694 u56 56) u120 120),Z488,Z488⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z6042 u16 16) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2323 109),(R (R Z7068 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3454⟩,⟨⟨(R Z588 u16 16),Z5101,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1658 u80 80) u92 92),Z6284,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u113 Z2512 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4156 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1028 84),Z5457,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1945,(R Z6512 u92 92),Z1945,Z1945⟩,⟨Z2787,(R Z7530 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z281,Z4511,Z281,Z281⟩,⟨Z1317,Z5737,Z1317,Z1317⟩,⟨Z2198,(R Z6805 u64 64),Z2198,Z2198⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z507,(R (R Z4933 u56 56) u120 120),Z507,Z507⟩,⟨(R u93 Z1499 93),Z6114,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2356 109),Z7146,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3500⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5150,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1754,(R (R Z6318 u16 16) u80 80),Z1754,Z1754⟩,⟨(R u49 Z2529 49),(R (R Z7421 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4231,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1095,(R (R Z5495 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u39 Z1999 39),Z6556,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u62 Z2952 62),Z7662,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u8 Z356 8),Z4550,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R Z1356 u92 92),(R (R (R Z5803 u56 56) u102 102) u120 120),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2239 u108 108),(R (R Z6868 u64 64) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3300⟩,⟨⟨Z542,(R Z5003 u102 102),Z542,Z542⟩,⟨(R u93 Z1532 93),(R (R Z6176 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2411 109),(R (R Z7293 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3595⟩,⟨⟨(R Z747 u16 16),(R (R Z5218 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1815,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1815,Z1815⟩,⟨(R u49 Z2576 49),(R (R (R (R Z7437 u16 16) u80 80) u92 92) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3850⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4355 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1144,Z5616,Z1144,Z1144⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6620,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R Z3022 u60 60),Z7742,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4607 u56 56) u102 102) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1409 u92 92),Z5968,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R Z2267 u60 60),(R (R Z6944 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3357⟩,⟨⟨Z561,Z5058,Z561,Z561⟩,⟨(R u93 Z1592 93),Z6224,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7332 u92 92),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3654⟩,⟨⟨(R Z905 u20 20),(R (R Z5264 u56 56) u120 120),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1833,Z6392,Z1833,Z1833⟩,⟨(R u113 Z2616 113),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29094 ok29094)
