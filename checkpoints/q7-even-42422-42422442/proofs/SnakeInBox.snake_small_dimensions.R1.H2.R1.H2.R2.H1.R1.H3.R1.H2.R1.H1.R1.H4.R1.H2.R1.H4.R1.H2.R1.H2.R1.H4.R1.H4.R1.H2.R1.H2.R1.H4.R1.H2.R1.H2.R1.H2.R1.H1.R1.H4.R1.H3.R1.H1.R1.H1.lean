import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s37262 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 1080987063388209187) (lf 22542605918217) (lf 22542605918217)) (node (lf 130856783577286) (lf 8855401020266358947884) (lf 130856783577286) (lf 130856783577286)) (node (lf 62129856946257) (lf 140751448268880) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (node (lf 11745452175) (lf 1116991671687872528) (lf 11745452175) (lf 11745452175)) (node (lf 8120967255) (lf 963869282075738164) (lf 8120967255) (lf 8120967255)) (node (lf 9298276040563618513108) (lf 114358739402766) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14161191059) (lf 1134993975838007326) (lf 14161191059) (lf 14161191059)) (node (lf 1396180759362289686) (lf 8264925058224903012382) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1990885) (lf 1008922871206674504) (lf 1990885) (lf 1990885)) (node (lf 210014640652382) (lf 130853024677926) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12819095695) (lf 963870381587324982) (lf 12819095695) (lf 12819095695)) (node (lf 1581245) (lf 9150449844055423057960) (lf 1581245) (lf 1581245)) (node (lf 108807751456828358694338600) (lf 16845537300) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3195173))) (node (node (node (lf 1597575) (lf 3539297) (lf 1597575) (lf 1597575)) (node (lf 15637749925) (lf 774706000279355408) (lf 15637749925) (lf 15637749925)) (node (lf 1728595) (lf 9150395804158429397038) (lf 1728595) (lf 1728595)) (node (lf 16175177937) (lf 108860778528776) (lf 16175177937) (lf 16175177937))) (node (node (lf 1006739467) (lf 98959536447504) (lf 1006739467) (lf 1006739467)) (node (lf 12953428137) (lf 1135012667535654928) (lf 12953428137) (lf 12953428137)) (node (lf 1810643) (lf 9298239976024551850036) (lf 1810643) (lf 1810643)) (node (lf 136905775538391) (lf 130851816718356) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14295408773) (lf 810742501865848876) (lf 14295408773) (lf 14295408773)) (node (lf 1564861) (lf 864777994706092062) (lf 1564861) (lf 1564861)) (node (lf 7047258181) (lf 9150548947436481200212) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 127556637229126) (lf 3187075) (lf 3187075))) (node (node (lf 1466531) (lf 954870336271843392) (lf 1466531) (lf 1466531)) (node (lf 15369543813) (lf 9150593959243499175976) (lf 15369543813) (lf 15369543813)) (node (lf 7449976939) (lf 1130537657895387172) (lf 7449976939) (lf 7449976939)) (lf 3391789))) (node (node (node (lf 4630814725) (lf 3211631) (lf 4630814725) (lf 4630814725)) (node (lf 15771984011) (lf 963862685005709328) (lf 15771984011) (lf 15771984011)) (node (lf 134704470319301) (lf 9298023799943902789678) (lf 134704470319301) (lf 134704470319301)) (node (lf 9224480056519836713138) (lf 9002947931467330224136) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 94567463469188) (lf 117658683621392) (lf 94567463469188) (lf 94567463469188)) (node (lf 16308936883) (lf 1080987063388209168) (lf 16308936883) (lf 16308936883)) (node (lf 15101305045) (lf 9150539923744552026166) (lf 15101305045) (lf 15101305045)) (node (lf 8121131113) (lf 107762206408726) (lf 8121131113) (lf 8121131113))) (node (node (lf 12282224791) (lf 1135014320024813612) (lf 12282224791) (lf 12282224791)) (node (lf 4362575925) (lf 9150539910550412492830) (lf 4362575925) (lf 4362575925)) (node (lf 15369543845) (lf 9298276037806919712880) (lf 15369543845) (lf 15369543845)) (node (lf 3211529) (lf 135255903092846) (lf 3211529) (lf 3211529))) (node (node (lf 99517145063557) (lf 123158389325896) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259986953) (lf 7822230229749414133804) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057873069) (lf 15570526312) (lf 132507057873069) (lf 132507057873069)) (lf 3440955))) (node (node (node (lf 4764803079) (lf 3252619) (lf 4764803079) (lf 4764803079)) (node (lf 15906218149) (lf 810743593928343568) (lf 15906218149) (lf 15906218149)) (node (lf 65426780905495) (lf 8855446057362144362542) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104933028083) (lf 6051207674188580175886) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10671480967) (lf 810734798842003486) (lf 10671480967) (lf 10671480967)) (node (lf 103915996881045) (lf 6420241643651337650206) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967038111) (lf 7896161332227578953792) (lf 14967038111) (lf 14967038111)) (node (lf 68727329366109) (lf 114360215797796) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1302683) (lf 1135002774548742190) (lf 1302683) (lf 1302683)) (node (lf 1135012671898681516) (lf 8264916056523206393896) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15638257831) (lf 1130537656016338952) (lf 15638257831) (lf 15638257831)) (node (lf 3211543) (lf 9076897071433748742214) (lf 3211543) (lf 3211543))) (node (node (lf 88859811084653856798556166) (lf 1080980471888609364) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906611397) (lf 8265006130714777223212) (lf 15906611397) (lf 15906611397)) (node (lf 7584211051) (lf 1044942876092203076) (lf 7584211051) (lf 7584211051)) (lf 3293509)))) (node (node (node (node (lf 548871) (lf 3293529) (lf 548871) (lf 548871)) (node (lf 1333088032240467976) (lf 1117015863829921888) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 130856783495310) (lf 9150593961442522431532) (lf 130856783495310) (lf 130856783495310)) (node (lf 1657386792662138960) (lf 140754334629998) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 40133315338247) (lf 10939293712) (lf 40133315338247) (lf 40133315338247)) (node (lf 12819226767) (lf 954863182198259728) (lf 12819226767) (lf 12819226767)) (node (lf 8120868937) (lf 1135006070465953844) (lf 8120868937) (lf 8120868937)) (node (lf 9298262528114529304756) (lf 6051207677487115059220) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7748434236364146507923) (lf 878297596123529256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 7084360459103108497438) (lf 105015642742935) (lf 105015642742935)) (node (lf 1990887) (lf 1008923970718318664) (lf 1990887) (lf 1990887)) (node (lf 141304224686305) (lf 8781541983078813581350) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1581215) (lf 1008913531129298998) (lf 1581215) (lf 1581215)) (node (lf 614467) (lf 1008898681950765096) (lf 614467) (lf 614467)) (node (lf 132506789404841) (lf 10403102742) (lf 132506789404841) (lf 132506789404841)) (lf 3162407))) (node (node (node (lf 1335443) (lf 3260771) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 864777994168942608) (lf 1400875) (lf 1400875)) (node (lf 16309199059) (lf 7822239238048180518958) (lf 16309199059) (lf 16309199059)) (node (lf 17248952529) (lf 130851011411976) (lf 17248952529) (lf 17248952529))) (node (node (lf 11476770955) (lf 100066497314832) (lf 11476770955) (lf 11476770955)) (node (lf 105564794618024) (lf 131948912115728) (lf 105564794618024) (lf 105564794618024)) (node (lf 2056415) (lf 7896071254737473241142) (lf 2056415) (lf 2056415)) (node (lf 136905775308983) (lf 8560226080294565445652) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1237015) (lf 954857689941966892) (lf 1237015) (lf 1237015)) (node (lf 2056381) (lf 8855301933377975222302) (lf 2056381) (lf 2056381)) (node (lf 7852564549) (lf 9298167936022699835476) (lf 7852564549) (lf 7852564549)) (node (lf 3260675) (lf 135253218738246) (lf 3260675) (lf 3260675))) (node (node (lf 55528357437477) (lf 1008911880586788928) (lf 55528357437477) (lf 55528357437477)) (node (lf 12027664485213765386246) (lf 6641611587432091074604) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1126030764565946538) (lf 16845684774) (lf 1126030764565946538) (lf 1126030764565946538)) (lf 3408175))) (node (node (node (lf 13221568645) (lf 3408241) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964965) (lf 1134999473395925008) (lf 59926403964965) (lf 59926403964965)) (node (lf 134704470204565) (lf 1080959575597318190) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329415221) (lf 6124958620587021942796) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 17043571204103) (lf 123158389325840) (lf 17043571204103) (lf 17043571204103)) (node (lf 1482805) (lf 1135039055815114768) (lf 1482805) (lf 1482805)) (node (lf 16980353237) (lf 8855446061760190873654) (lf 16980353237) (lf 16980353237)) (node (lf 141303956300009) (lf 134150485868566) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14429905047) (lf 864786796906020910) (lf 14429905047) (lf 14429905047)) (node (lf 4094074925) (lf 9150548917749667250206) (lf 4094074925) (lf 4094074925)) (node (lf 7986815079) (lf 1130493675550572552) (lf 7986815079) (lf 7986815079)) (node (lf 3195149) (lf 17181884534) (lf 3195149) (lf 3195149))) (node (node (lf 6641602578041397330052) (lf 136352529055816) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047028805) (lf 9297969755648862617644) (lf 7047028805) (lf 7047028805)) (node (lf 139104396091621) (lf 15973179502) (lf 139104396091621) (lf 139104396091621)) (lf 3350935))) (node (node (node (lf 2617434119) (lf 3187075) (lf 2617434119) (lf 2617434119)) (node (lf 130303739076749) (lf 954858784151683088) (lf 130303739076749) (lf 130303739076749)) (node (lf 135804653068487) (lf 9298239972726016966702) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664576181) (lf 7674521152677973508110) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9346855575561) (lf 86866250981406) (lf 9346855575561) (lf 9346855575561)) (node (lf 1098981675319574692) (lf 7822194193255813709854) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101321425) (lf 9298113881832055013440) (lf 15101321425) (lf 15101321425)) (node (lf 14020088509751603462204) (lf 135250937036836) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 156136825323532) (lf 954862087988478004) (lf 156136825323532) (lf 156136825323532)) (node (lf 12819292335) (lf 7895990182247599030312) (lf 12819292335) (lf 12819292335)) (node (lf 16577781959) (lf 16845471756) (lf 16577781959) (lf 16577781959)) (node (lf 3391773) (lf 1153055658985029712) (lf 3391773) (lf 3391773))) (node (node (lf 96218610196615) (lf 1135023662652096579) (lf 96218610196615) (lf 96218610196615)) (node (lf 120960239304844) (lf 954857684640268332) (lf 120960239304844) (lf 120960239304844)) (node (lf 7449927727) (lf 1130537660042870852) (lf 7449927727) (lf 7449927727)) (lf 3227975)))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 1106053) (lf 1106053)) (node (lf 1333122667058069512) (lf 1135030264486920288) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 62127843385361) (lf 9298276000423524368428) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419363561) (lf 81372987424776) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 79791760605864921497911300) (lf 89620801110032) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 131403384938639) (lf 1116992771199516688) (lf 131403384938639) (lf 131403384938639)) (node (lf 1549304248285167688) (lf 9150539922645040398388) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 8121147479) (lf 91269397528596) (lf 8121147479) (lf 8121147479))) (node (node (lf 3556941829) (lf 1008898681950502947) (lf 3556941829) (lf 3556941829)) (node (lf 1107989974220161190) (lf 8855247890182446678046) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1925315) (lf 1080987063388209224) (lf 1925315) (lf 1925315)) (node (lf 141303956250817) (lf 1153052357631524902) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 1335331) (lf 1135007172595253302) (lf 1335331) (lf 1335331)) (node (lf 1728707) (lf 7896161319033439420456) (lf 1728707) (lf 1728707)) (node (lf 136904835899561) (lf 1130533258909286422) (lf 136904835899561) (lf 136904835899561)) (lf 3326247))) (node (node (node (lf 1409359877) (lf 3211625) (lf 1409359877) (lf 1409359877)) (node (lf 3154468875) (lf 1008893184392282128) (lf 3154468875) (lf 3154468875)) (node (lf 16309182611) (lf 9150404811357684154414) (lf 16309182611) (lf 16309182611)) (node (lf 7986896947) (lf 7305793433487435923464) (lf 7986896947) (lf 7986896947))) (node (node (lf 1140957195) (lf 4832124944) (lf 1140957195) (lf 1140957195)) (node (lf 131954281644200) (lf 1008922871206674448) (lf 131954281644200) (lf 131954281644200)) (node (lf 1126021967398977690) (lf 9298023804341949300790) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 1117028513516142774) (lf 7231862349700968775702) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 47832447049751) (lf 1008900885470511148) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466539) (lf 963857187447832606) (lf 1466539) (lf 1466539)) (node (lf 16443580645) (lf 8855446079352376918102) (lf 16443580645) (lf 16443580645)) (node (lf 3326211) (lf 135253889826896) (lf 3326211) (lf 3326211))) (node (node (lf 55528894341157) (lf 1116998271643877440) (lf 55528894341157) (lf 55528894341157)) (node (lf 14430036103) (lf 7822203208151649861676) (lf 14430036103) (lf 14430036103)) (node (lf 68727060930661) (lf 140748629696550) (lf 68727060930661) (lf 68727060930661)) (lf 3375413))) (node (node (node (lf 11074183301) (lf 3391859) (lf 11074183301) (lf 11074183301)) (node (lf 11068532865973856059428) (lf 864785690750451728) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1098995421161226388) (lf 8265096203806836424750) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 66528305913909) (lf 90169349013516) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 25840603750407) (lf 136350381572112) (lf 25840603750407) (lf 25840603750407)) (node (lf 64324987297813) (lf 7084306415907579953182) (lf 64324987297813) (lf 64324987297813)) (node (lf 794719) (lf 9298239977124063477814) (lf 794719) (lf 794719)) (node (lf 140754200477940) (lf 9002902903167637831702) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 100615985488007) (lf 954870335063883822) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389107757) (lf 9298167906335885885470) (lf 8389107757) (lf 8389107757)) (node (lf 7449927751) (lf 882790748243132424) (lf 7449927751) (lf 7449927751)) (node (lf 3244303) (lf 8560226106682844512324) (lf 3244303) (lf 3244303))) (node (node (lf 8412526040113556504708) (lf 963886874261880867) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436416009) (lf 7896026213243641315372) (lf 5436416009) (lf 5436416009)) (node (lf 139104396091565) (lf 16510050422) (lf 139104396091565) (lf 139104396091565)) (lf 3473729))) (node (node (node (lf 10134560903) (lf 3416479) (lf 10134560903) (lf 10134560903)) (node (lf 61026049810471) (lf 1116988373152940048) (lf 61026049810471) (lf 61026049810471)) (node (lf 1108007568553951382) (lf 864790089333997620) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104933028021) (lf 7305649321597894688782) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1224988445433233416) (lf 954870333990141982) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1098981675319459988) (lf 9150359766565317345310) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 17248821457) (lf 9298122889031309770816) (lf 17248821457) (lf 17248821457)) (node (lf 9445872513900345131228) (lf 8560181053094384680996) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1302559) (lf 1008905279020490804) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 810740296735686696) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 140754333827084) (lf 1908841) (lf 1908841)) (lf 3522845)) (node (node (lf 127005875364007) (lf 1008923977362178134) (lf 127005875364007) (lf 127005875364007)) (node (lf 14966988999) (lf 1116987273641525292) (lf 14966988999) (lf 14966988999)) (node (lf 16175194343) (lf 936857584546742342) (lf 16175194343) (lf 16175194343)) (lf 3162443)))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 1597573) (lf 1597573)) (node (lf 11342766217) (lf 1135039055815114819) (lf 11342766217) (lf 11342766217)) (node (lf 1843409) (lf 7822230230848925761582) (lf 1843409) (lf 1843409)) (node (lf 141303419347177) (lf 91268592222216) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11342520455) (lf 94560953065488) (lf 11342520455) (lf 11342520455)) (node (lf 16174669997) (lf 963875879145439248) (lf 16174669997) (lf 16174669997)) (node (lf 761939) (lf 8855446060660679245876) (lf 761939) (lf 761939)) (node (lf 7986798679) (lf 107762072190996) (lf 7986798679) (lf 7986798679))) (node (node (lf 12147925139) (lf 1080971124227833896) (lf 12147925139) (lf 12147925139)) (node (lf 9076653868811560468630) (lf 7822239229252087496734) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8929278100447367282850) (lf 1135039055815114824) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1157563659344150720) (lf 134153572876356) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 417827) (lf 107215269199936) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 8265105207707556298792) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1080992019110461608) (lf 16845668388) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3244331))) (node (node (node (lf 2483134469) (lf 3195245) (lf 2483134469) (lf 2483134469)) (node (lf 11611234443) (lf 783718697226534928) (lf 11611234443) (lf 11611234443)) (node (lf 5704818709) (lf 7896071250339426730030) (lf 5704818709) (lf 5704818709)) (node (lf 16443662515) (lf 7674737322161552801800) (lf 16443662515) (lf 16443662515))) (node (node (lf 3020005381) (lf 116559171977232) (lf 3020005381) (lf 3020005381)) (node (lf 7717969971) (lf 1008923970718318608) (lf 7717969971) (lf 7717969971)) (node (lf 794717) (lf 1116992771199664182) (lf 794717) (lf 794717)) (node (lf 2039929) (lf 9076536757075279380502) (lf 2039929) (lf 2039929))) (node (node (lf 10671546515) (lf 1080971124496269356) (lf 10671546515) (lf 10671546515)) (node (lf 2056363) (lf 1134993975838048286) (lf 2056363) (lf 2056363)) (node (lf 15906676933) (lf 9298239994716249522262) (lf 15906676933) (lf 15906676933)) (node (lf 3514795) (lf 17181769832) (lf 3514795) (lf 3514795))) (node (node (lf 88255274414894044026257412) (lf 116561319460936) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259987013) (lf 9150368781461153497132) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429734148749317144620) (lf 13288824902) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3408183))) (node (node (node (lf 1105927) (lf 3195253) (lf 1105927) (lf 1105927)) (node (lf 11611234469) (lf 1008900880973791248) (lf 11611234469) (lf 11611234469)) (node (lf 7986667591) (lf 8265105211006091182126) (lf 7986667591) (lf 7986667591)) (node (lf 112434676557187077582389332) (lf 135249326424076) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 96217938911371) (lf 138551552344080) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568025196665124454420) (lf 8264898036627138740254) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 778271) (lf 1008911876090298432) (lf 778271) (lf 778271)) (node (lf 2072827) (lf 91270471270436) (lf 2072827) (lf 2072827))) (node (node (lf 10134659209) (lf 1008901980485607470) (lf 10134659209) (lf 10134659209)) (node (lf 16980123837) (lf 6715389554328785485864) (lf 16980123837) (lf 16980123837)) (node (lf 6912794663) (lf 936833943771676680) (lf 6912794663) (lf 6912794663)) (node (lf 3457297) (lf 8560226107782356140102) (lf 3457297) (lf 3457297))) (node (node (lf 30239724199943) (lf 1008922871206674499) (lf 30239724199943) (lf 30239724199943)) (node (lf 15906513093) (lf 9297978762848117375020) (lf 15906513093) (lf 15906513093)) (node (lf 15906676909) (lf 891820488761327684) (lf 15906676909) (lf 15906676909)) (lf 3178821))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (node (lf 1360147563759878182) (lf 954862082686615568) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 6510272597) (lf 8855301945472603127860) (lf 6510272597) (lf 6510272597)) (node (lf 139104664461525) (lf 7305658328797149446158) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1543675923) (lf 1080971123556745246) (lf 1543675923) (lf 1543675923)) (node (lf 65424633258007) (lf 7084333437505344225310) (lf 65424633258007) (lf 65424633258007)) (node (lf 942187) (lf 9150666030031676768320) (lf 942187) (lf 942187)) (node (lf 9335178535360133824700) (lf 108862791794726) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 157236471259158) (lf 1135006070465912884) (lf 157236471259158) (lf 157236471259158)) (node (lf 21475369020) (lf 9150404808059149271080) (lf 21475369020) (lf 21475369020)) (node (lf 62129453998121) (lf 936833944174329870) (lf 62129453998121) (lf 62129453998121)) (lf 3473695)) (node (node (lf 8486285992611741450374) (lf 1117010363385823299) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040730767) (lf 8855392013067104190508) (lf 16040730767) (lf 16040730767)) (node (lf 16040911023) (lf 1130534361642156102) (lf 16040911023) (lf 16040911023)) (lf 3244369))))) (node (node (node (node (node (lf 90117) (lf 3178841) (lf 90117) (lf 90117)) (node (lf 57727112241189) (lf 1080987066810892384) (lf 57727112241189) (lf 57727112241189)) (node (lf 122059750949006) (lf 9150548925446248644652) (lf 122059750949006) (lf 122059750949006)) (node (lf 62129856913489) (lf 1130537662458789992) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7305658333200028598407) (lf 3473791) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12819226791) (lf 1135006070465789968) (lf 12819226791) (lf 12819226791)) (node (lf 8120885321) (lf 1008905279020531764) (lf 8120885321) (lf 8120885321)) (node (lf 9298276040563618513076) (lf 127552879132686) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12013723795) (lf 1135014319085289502) (lf 12013723795) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 8855220868584682405918) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1876163) (lf 1080980466318344264) (lf 1876163) (lf 1876163)) (node (lf 141304224751857) (lf 134151559610406) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 14966579343) (lf 1008906378532012067) (lf 14966579343) (lf 14966579343)) (node (lf 2105537) (lf 9298023796645367906344) (lf 2105537) (lf 2105537)) (node (lf 108807751488355205487591464) (lf 1130531059751780372) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3260709))) (node (node (node (lf 1204363) (lf 3162467) (lf 1204363) (lf 1204363)) (node (lf 128104447385737) (lf 783713199668314128) (lf 128104447385737) (lf 128104447385737)) (node (lf 5839167571) (lf 9297969756748374245422) (lf 5839167571) (lf 5839167571)) (node (lf 141303419314385) (lf 114358336749576) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 2885787659) (lf 98966985670672) (lf 2885787659) (lf 2885787659)) (node (lf 16174653609) (lf 116553870278672) (lf 16174653609) (lf 16174653609)) (node (lf 2056413) (lf 9298276004821570879540) (lf 2056413) (lf 2056413)) (node (lf 136905775538359) (lf 134150351650836) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 14295670933) (lf 810742495423397932) (lf 14295670933) (lf 14295670933)) (node (lf 1548467) (lf 7822284265248361283614) (lf 1548467) (lf 1548467)) (node (lf 7047258149) (lf 9298122900026426048596) (lf 7047258149) (lf 7047258149)) (node (lf 3195139) (lf 129755660517446) (lf 3195139) (lf 3195139))) (node (node (lf 1351717) (lf 963875884313002048) (lf 1351717) (lf 1351717)) (node (lf 1026937276495052932) (lf 9298167911833444024360) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742795) (lf 1130538757407031332) (lf 7315742795) (lf 7315742795)) (lf 3457325))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 1008898681950502928) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 117112149942421) (lf 954858784151896110) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007157) (lf 1153035862943596552) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 123151745048592) (lf 1171471) (lf 1171471)) (node (lf 12282388627) (lf 1117015860944044048) (lf 12282388627) (lf 12282388627)) (node (lf 1843421) (lf 9298113876334496874550) (lf 1843421) (lf 1843421)) (node (lf 1693419988264583272) (lf 108861718052886) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14429708439) (lf 810743594935025710) (lf 14429708439) (lf 14429708439)) (node (lf 4362575917) (lf 9298113863140357341214) (lf 4362575917) (lf 4362575917)) (node (lf 9003074085041038983332) (lf 698134917183275016) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293449) (lf 17181818990) (lf 3293449) (lf 3293449))) (node (node (lf 125906229469349) (lf 131952334995528) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436416069) (lf 8264952087519248678956) (lf 5436416069) (lf 5436416069)) (node (lf 16980484331) (lf 16846225512) (lf 16980484331) (lf 16980484331)) (lf 3473723))) (node (node (node (lf 1543626759) (lf 3277175) (lf 1543626759) (lf 1543626759)) (node (lf 12684992653) (lf 819750793317302288) (lf 12684992653) (lf 12684992653)) (node (lf 103367511432038389123694614) (lf 9150593962542034059310) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905641320661) (lf 6124994650483552600078) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11745222791) (lf 819744752982736926) (lf 11745222791) (lf 11745222791)) (node (lf 134702859460757) (lf 6641602572536254922782) (lf 134702859460757) (lf 134702859460757)) (node (lf 1826975) (lf 8265096213702441074752) (lf 1826975) (lf 1826975)) (node (lf 68727329366077) (lf 127554355527716) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269907) (lf 1135014320159031342) (lf 1269907) (lf 1269907)) (node (lf 12953575607) (lf 9150359772062875484200) (lf 12953575607) (lf 12953575607)) (node (lf 16577847527) (lf 140747891343368) (lf 16577847527) (lf 16577847527)) (node (lf 3227927) (lf 9003056057440805912656) (lf 3227927) (lf 3227927))) (node (node (lf 88859811120682653817520134) (lf 1117009266760155220) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14832672909) (lf 8855301941074556616748) (lf 14832672909) (lf 14832672909)) (node (lf 7584211047) (lf 1130531062973005892) (lf 7584211047) (lf 7584211047)) (lf 3342661)))) (node (node (node (node (lf 548875) (lf 3342681) (lf 548875) (lf 548875)) (node (lf 1333122667058085924) (lf 1117015860944044099) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 1712209) (lf 9298167914032467279916) (lf 1712209) (lf 1712209)) (node (lf 1657386792527921232) (lf 1130538762775740532) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 40134926016521) (lf 116559171977283) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040583343) (lf 963870381587218448) (lf 16040583343) (lf 16040583343)) (node (lf 8120967241) (lf 7896161325630509187124) (lf 8120967241) (lf 8120967241)) (node (lf 9298276040562678857908) (lf 90169885884436) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1220629) (lf 864783498371137576) (lf 1220629) (lf 1220629)) (node (lf 135802505322663) (lf 810734799177547806) (lf 135802505322663) (lf 135802505322663)) (node (lf 1892547) (lf 1080981565829988424) (lf 1892547) (lf 1892547)) (node (lf 141304224686273) (lf 1153030367398641702) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1843359) (lf 1080963977066709046) (lf 1843359) (lf 1843359)) (node (lf 680003) (lf 1080956277062434856) (lf 680003) (lf 680003)) (node (lf 136904835915945) (lf 16845553686) (lf 136904835915945) (lf 136904835915945)) (lf 3211559))) (node (node (node (lf 7158066364012550996100) (lf 3309923) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 86866250678288) (lf 3154485291) (lf 3154485291)) (node (lf 14295916691) (lf 7896026214343152943150) (lf 14295916691) (lf 14295916691)) (node (lf 9445818464107210014928) (lf 134149546344456) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 11476787339) (lf 100060054863888) (lf 11476787339) (lf 11476787339)) (node (lf 131953073684648) (lf 136347495497744) (lf 131953073684648) (lf 131953073684648)) (node (lf 1826971) (lf 8265006136212335362102) (lf 1826971) (lf 1826971)) (node (lf 135805995245751) (lf 9076734914359372414996) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 30238650327059) (lf 963864884028997667) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564851) (lf 9150449838557864919070) (lf 1564851) (lf 1564851)) (node (lf 7852564517) (lf 9150666041026793046100) (lf 7852564517) (lf 7852564517)) (node (lf 3285391) (lf 17181491270) (lf 3285391) (lf 3285391))) (node (node (lf 29139809902597) (lf 1008911876090257472) (lf 29139809902597) (lf 29139809902597)) (node (lf 12027736542807803314182) (lf 6715398563727063498796) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1941613) (lf 1130511269750145062) (lf 1941613) (lf 1941613)) (lf 3457327))) (node (node (node (lf 10000375941) (lf 3457393) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964941) (lf 783720896249823248) (lf 59926403964941) (lf 59926403964941)) (node (lf 1098999269653364932) (lf 1116988373153153070) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727597867093) (lf 78074720927756) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 25839664226311) (lf 131948911812624) (lf 25839664226311) (lf 25839664226311)) (node (lf 29140480991253) (lf 1135043453861691408) (lf 29140480991253) (lf 29140480991253)) (node (lf 2072797) (lf 9150593966940080570422) (lf 2072797) (lf 2072797)) (node (lf 141303956283625) (lf 135249997512726) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 100615985488019) (lf 95662343831587) (lf 100615985488019) (lf 100615985488019)) (node (lf 499765) (lf 9298122870339612098590) (lf 499765) (lf 499765)) (node (lf 7047274567) (lf 747682759421771784) (lf 7047274567) (lf 7047274567)) (node (lf 3244301) (lf 7674737355146901635140) (lf 3244301) (lf 3244301))) (node (node (lf 8412526040113757855906) (lf 138549404860488) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4899512329) (lf 7084369473998944649260) (lf 4899512329) (lf 4899512329)) (node (lf 16175177957) (lf 16846274670) (lf 16175177957) (lf 16175177957)) (lf 3375425))) (node (node (node (lf 4764917767) (lf 3219847) (lf 4764917767) (lf 4764917767)) (node (lf 8707709974640019669132) (lf 963865983540641808) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 135804116066455) (lf 9298276001523035996206) (lf 135804116066455) (lf 135804116066455)) (node (lf 134706483601589) (lf 6125057700878335901710) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 44531361898509) (lf 107212987498526) (lf 44531361898509) (lf 44531361898509)) (node (lf 1098981675319574676) (lf 7895981169550786134046) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 17248821471) (lf 8265105220901695832128) (lf 17248821471) (lf 17248821471)) (node (lf 141304224719085) (lf 17181212708) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 156136825651220) (lf 963869287243235380) (lf 156136825651220) (lf 156136825651220)) (node (lf 12819292319) (lf 8264925063722461151272) (lf 12819292319) (lf 12819292319)) (node (lf 16577781927) (lf 936833944040112140) (lf 16577781927) (lf 16577781927)) (node (lf 3440925) (lf 1153055660864077932) (lf 3440925) (lf 3440925))) (node (node (lf 100616656707719) (lf 1008923970718318627) (lf 100616656707719) (lf 100616656707719)) (node (lf 129756332327052) (lf 963864884029227052) (lf 129756332327052) (lf 129756332327052)) (node (lf 13503521126143666995246) (lf 1130538759554515012) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3260743)))) (node (node (node (node (lf 1138821) (lf 3539291) (lf 1138821) (lf 1138821)) (node (lf 11342766245) (lf 1117024659922944112) (lf 11342766245) (lf 11342766245)) (node (lf 62128917192721) (lf 6715425586424339398702) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194345) (lf 82472499068936) (lf 16175194345) (lf 16175194345))) (node (node (lf 9740205152082650513412) (lf 107212987154448) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8781505959233624260750) (lf 1135007169977434128) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1549304248956272712) (lf 9298113875234985246772) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 8121147447) (lf 7231871355800711905300) (lf 8121147447) (lf 8121147447))) (node (node (lf 5704425477) (lf 1008898686447255592) (lf 5704425477) (lf 5704425477)) (node (lf 1107989974220161174) (lf 9150395795362336374814) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1925283) (lf 1117015860944044104) (lf 1925283) (lf 1925283)) (node (lf 141303956119745) (lf 108864805060676) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 303139) (lf 1135007169977540662) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 8265096200508301541416) (lf 1613893) (lf 1613893)) (node (lf 136905372803241) (lf 1130534358420930582) (lf 136905372803241) (lf 136905372803241)) (lf 3375401))) (node (node (node (lf 2483101701) (lf 3260777) (lf 2483101701) (lf 2483101701)) (node (lf 7181033515) (lf 1080950779503951888) (lf 7181033515) (lf 7181033515)) (node (lf 8929188018558074372242) (lf 9297978763947629002798) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13651122103080490516530) (lf 7674728314962298044424) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 3020005387) (lf 4832387088) (lf 3020005387) (lf 3020005387)) (node (lf 1466419) (lf 1080980466318344208) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 963870381587365942) (lf 1810525) (lf 1810525)) (node (lf 1117028513516011702) (lf 7305649325995941199894) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 10256777031044682629126) (lf 1008900880973979692) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1466523) (lf 1008893184392626206) (lf 1466523) (lf 1466523)) (node (lf 15638241477) (lf 9150593984532266614870) (lf 15638241477) (lf 15638241477)) (node (lf 3350935) (lf 17181573200) (lf 3350935) (lf 3350935))) (node (node (lf 88255274414894044227608610) (lf 1116998268757762112) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 15503777927) (lf 7895990184446622285868) (lf 15503777927) (lf 15503777927)) (node (lf 68727060930605) (lf 140754334040102) (lf 68727060930605) (lf 68727060930605)) (lf 3391797))) (node (node (node (lf 13221666949) (lf 3424627) (lf 13221666949) (lf 13221666949)) (node (lf 11068532857727317475340) (lf 94562832187408) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1098999269653250196) (lf 8855392014166615818286) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 68727329300565) (lf 8560027917512914272268) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 9961376916589078724614) (lf 136352529055760) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11363464594523139899412) (lf 756691603649003550) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 6510338079) (lf 9298276005921082507318) (lf 6510338079) (lf 6510338079)) (node (lf 136905708437736) (lf 8560226081394077073430) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 118209782210711) (lf 963865983540641827) (lf 118209782210711) (lf 118209782210711)) (node (lf 1024061) (lf 9150666011339979096094) (lf 1024061) (lf 1024061)) (node (lf 7449927719) (lf 1130511267736879112) (lf 7449927719) (lf 7449927719)) (node (lf 3293455) (lf 1153035866970128452) (lf 3293455) (lf 3293455))) (node (node (lf 1368103) (lf 963886874261880899) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 8264961094718503436332) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175177901) (lf 16846340214) (lf 16175177901) (lf 16175177901)) (lf 3506497))) (node (node (node (lf 11208302727) (lf 3441021) (lf 11208302727) (lf 11208302727)) (node (lf 61026049810447) (lf 1135002771930857488) (lf 61026049810447) (lf 61026049810447)) (node (lf 1108003719927611542) (lf 7822284277342989189172) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905641205973) (lf 8560027918612425900046) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1225023080250851340) (lf 963859941058854942) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1499191) (lf 9297933719155262193694) (lf 1499191) (lf 1499191)) (node (lf 1153045214564942032) (lf 8855446067257749012544) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9445872513900345131196) (lf 9076843009546522525732) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 52228882882575) (lf 1008913530995081268) (lf 52228882882575) (lf 52228882882575)) (node (lf 21475369020) (lf 8264952085320225423400) (lf 21475369020) (lf 21475369020)) (node (lf 66528037642341) (lf 1130485979371716622) (lf 66528037642341) (lf 66528037642341)) (lf 3359007)) (node (node (lf 127005338427527) (lf 1080981565829988387) (lf 127005338427527) (lf 127005338427527)) (node (lf 16040730823) (lf 1135001672419442732) (lf 16040730823) (lf 16040730823)) (node (lf 132507192058031) (lf 1130517868967493702) (lf 132507192058031) (lf 132507192058031)) (lf 3293515)))) (node (node (node (node (lf 1138823) (lf 3473761) (lf 1138823) (lf 1138823)) (node (lf 15637749927) (lf 1135043456478969976) (lf 15637749927) (lf 15637749927)) (node (lf 1974481) (lf 7896017207143898185774) (lf 1974481) (lf 1974481)) (node (lf 132507057856721) (lf 7674593206973476683784) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11342520453) (lf 94568939094032) (lf 11342520453) (lf 11342520453)) (node (lf 12953444521) (lf 1008911876090232848) (lf 12953444521) (lf 12953444521)) (node (lf 778323) (lf 9150593965840568942644) (lf 778323) (lf 778323)) (node (lf 7986798647) (lf 108861583835156) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295408787) (lf 1134999476013858856) (lf 14295408787) (lf 14295408787)) (node (lf 499755) (lf 8264961087021922041886) (lf 499755) (lf 499755)) (node (lf 1876069) (lf 1135043453861691464) (lf 1876069) (lf 1876069)) (node (lf 1157563658807279808) (lf 135253084520516) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1351843) (lf 954868679756480547) (lf 1351843) (lf 1351843)) (node (lf 11953940565910645915652) (lf 8855401018067335692328) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1117020816129425576) (lf 891802896575283236) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3309867))) (node (node (node (lf 4630618117) (lf 3244397) (lf 4630618117) (lf 4630618117)) (node (lf 15772000427) (lf 819747494782369808) (lf 15772000427) (lf 15772000427)) (node (lf 7852433429) (lf 8265006131814288850990) (lf 7852433429) (lf 7852433429)) (node (lf 16577880275) (lf 8560181037701221892104) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887652990688889487364) (lf 116553870237712) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 92487031301390908245950482) (lf 1080981565829988368) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8389369941) (lf 1135007169977581622) (lf 8389369941) (lf 8389369941)) (node (lf 66528440393833) (lf 91269531746326) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12282159251) (lf 1116999921515298860) (lf 12282159251) (lf 12282159251)) (node (lf 2056347) (lf 7896161313535881281566) (lf 2056347) (lf 2056347)) (node (lf 15906676901) (lf 9150666047623862812768) (lf 15906676901) (lf 15906676901)) (node (lf 3547567) (lf 135255768875116) (lf 3547567) (lf 3547567))) (node (node (lf 99517413531813) (lf 117660831105096) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436416071) (lf 9297942734051098345516) (lf 5436416071) (lf 5436416071)) (node (lf 13429788191944845590572) (lf 16845946950) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3424567))) (node (node (node (lf 1006706695) (lf 3228021) (lf 1006706695) (lf 1006706695)) (node (lf 11611234445) (lf 1080958476085461008) (lf 11611234445) (lf 11611234445)) (node (lf 5839052823) (lf 8855401021365870575662) (lf 5839052823) (lf 5839052823)) (node (lf 112434676557187077582258228) (lf 17181016076) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10671480971) (lf 878294296917508126) (lf 10671480971) (lf 10671480971)) (node (lf 99517816152213) (lf 8855193846986918133790) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101321431) (lf 1080969471201968192) (lf 15101321431) (lf 15101321431)) (node (lf 2056435) (lf 8560036937906308562980) (lf 2056435) (lf 2056435))) (node (node (lf 1237129) (lf 1008913530592428078) (lf 1237129) (lf 1237129)) (node (lf 12685058221) (lf 774711499716657192) (lf 12685058221) (lf 12685058221)) (node (lf 16040927463) (lf 1130517864806744072) (lf 16040927463) (lf 16040927463)) (node (lf 3178773) (lf 9076734941847163109446) (lf 3178773) (lf 3178773))) (node (node (lf 56628540203047) (lf 1008922877850550356) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027366541) (lf 864785691287486508) (lf 14027366541) (lf 14027366541)) (node (lf 16980484269) (lf 1130512371275055172) (lf 16980484269) (lf 16980484269)) (lf 3195205))) (node (node (node (lf 13355835527) (lf 3359103) (lf 13355835527) (lf 13355835527)) (node (lf 1360147563759878158) (lf 963869282075574288) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 5839167561) (lf 9150449850652492824628) (lf 5839167561) (lf 5839167561)) (node (lf 139104664461493) (lf 7674593210272011567118) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3422740499) (lf 1116982328389730334) (lf 3422740499) (lf 3422740499)) (node (lf 65424633159703) (lf 783713201413275678) (lf 65424633159703) (lf 65424633159703)) (node (lf 106994141370981130044981282) (lf 9298239982621621616704) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 25636552814) (lf 114360350015526) (lf 25636552814) (lf 25636552814))) (node (node (lf 157236471259150) (lf 864791194952532022) (lf 157236471259150) (lf 157236471259150)) (node (lf 2621505) (lf 864783492264230952) (lf 2621505) (lf 2621505)) (node (lf 66527500509225) (lf 1130485979774369812) (lf 66527500509225) (lf 66527500509225)) (lf 3490079)) (node (node (lf 8486322021408760414342) (lf 1117010368419266646) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16040845511) (lf 9150539918246993887276) (lf 16040845511) (lf 16040845511)) (node (lf 1080995317913796782) (lf 140750777180230) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3293521))))) (node (node (node (node (node (lf 155653) (lf 3211609) (lf 155653) (lf 155653)) (node (lf 57727112241161) (lf 1080987063388209219) (lf 57727112241161) (lf 57727112241161)) (node (lf 130855843971214) (lf 9298122878036193493036) (lf 130855843971214) (lf 130855843971214)) (node (lf 62129722695761) (lf 1130537662727225452) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (node (lf 11745419407) (lf 864791188308672528) (lf 11745419407) (lf 11745419407)) (node (lf 6510256201) (lf 1080962874132201524) (lf 6510256201) (lf 6510256201)) (node (lf 9298276040563618382004) (lf 135249460641806) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14161207443) (lf 774711505823563816) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 9150368773764572102686) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876131) (lf 1117009263874179144) (lf 1876131) (lf 1876131)) (node (lf 141304224751841) (lf 135251071254566) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 14966841503) (lf 1008906383028650038) (lf 14966841503) (lf 14966841503)) (node (lf 565315) (lf 954855485617012776) (lf 565315) (lf 565315)) (node (lf 108807751488355205353373736) (lf 1130538756333289492) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3309861))) (node (node (node (lf 1335435) (lf 3195235) (lf 1335435) (lf 1335435)) (node (lf 15637749897) (lf 810734797835190288) (lf 15637749897) (lf 15637749897)) (node (lf 5839151123) (lf 7084369475098456277038) (lf 5839151123) (lf 5839151123)) (node (lf 17248952553) (lf 127552476479496) (lf 17248952553) (lf 17248952553))) (node (node (lf 2885804043) (lf 98960543219728) (lf 2885804043) (lf 2885804043)) (node (lf 16174817453) (lf 117653516124176) (lf 16174817453) (lf 16174817453)) (node (lf 1810587) (lf 864791188845625398) (lf 1810587) (lf 1810587)) (node (lf 136905775440087) (lf 135249863294996) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 117110136283269) (lf 864785697394393132) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548459) (lf 7896071241543333707806) (lf 1548459) (lf 1548459)) (node (lf 7852630117) (lf 8855446078252865290324) (lf 7852630117) (lf 7852630117)) (node (lf 3219847) (lf 130855172161606) (lf 3219847) (lf 3219847))) (node (node (lf 29140078370853) (lf 963875879145463872) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 9150666016837537234984) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 140748495478820) (lf 7315742763) (lf 7315742763)) (lf 3506477))) (node (node (node (lf 10000343173) (lf 3309935) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 1080956277062172688) (lf 1417261) (lf 1417261)) (node (lf 134705007206597) (lf 963865983540854830) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528306159669) (lf 9003056017858387312648) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 17043571204107) (lf 123156241842192) (lf 17043571204107) (lf 17043571204107)) (node (lf 16308953267) (lf 1135030259721961488) (lf 16308953267) (lf 16308953267)) (node (lf 16980386013) (lf 8265105215404137693238) (lf 16980386013) (lf 16980386013)) (node (lf 141303956300021) (lf 114359276273686) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 12282159239) (lf 878300895061114926) (lf 12282159239) (lf 12282159239)) (node (lf 532541) (lf 8265105202209998159902) (lf 532541) (lf 532541)) (node (lf 1892455) (lf 698136016694919176) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 135256305746036) (lf 3326217) (lf 3326217))) (node (node (lf 99517413499013) (lf 131954482479176) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874309) (lf 8855247897879028072492) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104127639725) (lf 15838961772) (lf 139104127639725) (lf 139104127639725)) (lf 3506491))) (node (node (node (lf 2617368583) (lf 3424633) (lf 2617368583) (lf 2617368583)) (node (lf 15906349229) (lf 864786790262095888) (lf 15906349229) (lf 15906349229)) (node (lf 135804116164807) (lf 9298167915131978907694) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641320629) (lf 82472901722126) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11745353871) (lf 864780749256523806) (lf 11745353871) (lf 11745353871)) (node (lf 134702322458773) (lf 7084324430306089467934) (lf 134702322458773) (lf 134702322458773)) (node (lf 1843297) (lf 8855392024062220468288) (lf 1843297) (lf 1843297)) (node (lf 1711436585662906428) (lf 129753378816036) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1269899) (lf 864790095440904244) (lf 1269899) (lf 1269899)) (node (lf 12953575599) (lf 783718698971414568) (lf 12953575599) (lf 12953575599)) (node (lf 16040911047) (lf 698136016963354636) (lf 16040911047) (lf 16040911047)) (node (lf 3277079) (lf 1153049061915164752) (lf 3277079) (lf 3277079))) (node (node (lf 88859811120685952352403462) (lf 1117009263874179139) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15906414733) (lf 9150449846254446313516) (lf 15906414733) (lf 15906414733)) (node (lf 7584210991) (lf 1130533261996294212) (lf 7584210991) (lf 7584210991)) (lf 3162439)))) (node (node (node (node (lf 548883) (lf 3359067) (lf 548883) (lf 548883)) (node (lf 10920940888539839889416) (lf 1135030262339436640) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 62128917192777) (lf 9150666019036560490540) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107241) (lf 6124958618387998687240) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9740061023700435124228) (lf 123156241842243) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16040452239) (lf 1008906378532012048) (lf 16040452239) (lf 16040452239)) (node (lf 12691900407449786155080) (lf 8265096207105371308084) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 2023543) (lf 7305649324896429572116) (lf 2023543) (lf 2023543))) (node (node (lf 3556941843) (lf 954855490918711336) (lf 3556941843) (lf 3556941843)) (node (lf 135801968320663) (lf 7822230222052832739358) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892515) (lf 1117010363385823304) (lf 1892515) (lf 1892515)) (node (lf 141304224555201) (lf 1153035864956862502) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1843393) (lf 1080971125167358006) (lf 1843393) (lf 1843393)) (node (lf 1614019) (lf 1116985074618269736) (lf 1614019) (lf 1614019)) (node (lf 136905372803301) (lf 1130511268676403222) (lf 136905372803301) (lf 136905372803301)) (lf 3260711))) (node (node (node (lf 1089541) (lf 3342691) (lf 1089541) (lf 1089541)) (node (lf 3020251147) (lf 954849988058529808) (lf 3020251147) (lf 3020251147)) (node (lf 16309215443) (lf 8264961095818015064110) (lf 16309215443) (lf 16309215443)) (node (lf 1990771) (lf 135249057988616) (lf 1990771) (lf 1990771))) (node (node (lf 765696608578928779) (lf 105564055535632) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 131954281660588) (lf 138546787188752) (lf 131954281660588) (lf 131954281660588)) (node (lf 2056403) (lf 8855301946572114755638) (lf 2056403) (lf 2056403)) (node (lf 135805189939383) (lf 6125057705276382412822) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 47830836371475) (lf 963864889196724268) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564843) (lf 9298023791147809767454) (lf 1564843) (lf 1564843)) (node (lf 6778560549) (lf 9298239993616737894484) (lf 6778560549) (lf 6778560549)) (node (lf 3293443) (lf 127557308317776) (lf 3293443) (lf 3293443))) (node (node (lf 55528894308389) (lf 1008913531800387648) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821732469624815622) (lf 7084333445201925619756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68727060930667) (lf 1044926383417786406) (lf 68727060930667) (lf 68727060930667)) (lf 3506479))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (node (lf 59926403915789) (lf 810742494416699408) (lf 59926403915789) (lf 59926403915789)) (node (lf 990909030104334484) (lf 1135002771931070510) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727597867061) (lf 6051207673089068548108) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 25840603766799) (lf 131952334995472) (lf 25840603766799) (lf 25840603766799)) (node (lf 64324987412517) (lf 6346436652957855711262) (lf 64324987412517) (lf 64324987412517)) (node (lf 1826911) (lf 9298167919530025418806) (lf 1826911) (lf 1826911)) (node (lf 1153058410315284712) (lf 17181098006) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 118208171532435) (lf 954858784151683107) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107765) (lf 8855446048566051340318) (lf 8389107765) (lf 8389107765)) (node (lf 7047274535) (lf 10402988040) (lf 7047274535) (lf 7047274535)) (node (lf 3326221) (lf 8560181070686570725444) (lf 3326221) (lf 3326221))) (node (node (lf 8412490009117514285188) (lf 138546787188803) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259970569) (lf 819749695013699628) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507057823917) (lf 16375832692) (lf 132507057823917) (lf 132507057823917)) (lf 3408193))) (node (node (node (lf 4765048839) (lf 3375485) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 1008901980485435408) (lf 1433647) (lf 1433647)) (node (lf 1108007568553951430) (lf 7822239241346715402292) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104933028069) (lf 90169483231246) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 44531361898505) (lf 954852741804097566) (lf 44531361898505) (lf 44531361898505)) (node (lf 1098977826827436180) (lf 8264916051025648255006) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101305041) (lf 8855401031261475225664) (lf 15101305041) (lf 15101305041)) (node (lf 141304224653501) (lf 7305793448880598712356) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 156136825651212) (lf 963869282075697204) (lf 156136825651212) (lf 156136825651212)) (node (lf 12819226783) (lf 9150368779262130241576) (lf 12819226783) (lf 12819226783)) (node (lf 15503777959) (lf 1044920335097200652) (lf 15503777959) (lf 15503777959)) (node (lf 3473693) (lf 1153056760509939822) (lf 3473693) (lf 3473693))) (node (node (lf 127005875314855) (lf 1008923975214694486) (lf 127005875314855) (lf 127005875314855)) (node (lf 129757137731724) (lf 1008900880974020652) (lf 129757137731724) (lf 129757137731724)) (node (lf 16175194347) (lf 140750642962500) (lf 16175194347) (lf 16175194347)) (lf 3293511)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 92919941079177) (lf 1117024662070427760) (lf 92919941079177) (lf 92919941079177)) (node (lf 1513271052884049936) (lf 7084360467899201519662) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 17248952559) (lf 90169080578056) (lf 17248952559) (lf 17248952559))) (node (node (lf 9740205152083120300038) (lf 92369915805712) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11745468585) (lf 105557948629008) (lf 11745468585) (lf 11745468585)) (node (lf 1549304248956256328) (lf 8265105214304626065460) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 7986896983) (lf 9002758786880050085908) (lf 7986896983) (lf 7986896983))) (node (node (lf 5704687637) (lf 1008898681950724136) (lf 5704687637) (lf 5704687637)) (node (lf 1107986125593821334) (lf 9297969747952281223198) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1990851) (lf 1135030259721961544) (lf 1990851) (lf 1990851)) (node (lf 1157563659344281824) (lf 114362363281476) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 319523) (lf 105564055601216) (lf 319523) (lf 319523)) (node (lf 11953940565910847266882) (lf 8855392010868080934952) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1117024664621465828) (lf 747687708499165220) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3457321))) (node (node (node (lf 4630585349) (lf 3309929) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 1116979577059786768) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1744981) (lf 864786790799114286) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 8560172030501967134728) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140957189) (lf 13086818320) (lf 1140957189) (lf 1140957189)) (node (lf 3691421747) (lf 1117009263874179088) (lf 3691421747) (lf 3691421747)) (node (lf 6510321749) (lf 1008906378532159542) (lf 6510321749) (lf 6510321749)) (node (lf 1117028512710705334) (lf 8560027923010472411158) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10256777044238822162438) (lf 1008913530458210348) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056371) (lf 1080950779504295966) (lf 2056371) (lf 2056371)) (node (lf 15638241445) (lf 9298167937122211463254) (lf 15638241445) (lf 15638241445)) (node (lf 3449251) (lf 134155988795496) (lf 3449251) (lf 3449251))) (node (node (lf 88255274378863047984037892) (lf 1135012670153392192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035945575395639430) (lf 8264925065921484406828) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68726792429613) (lf 13154607172) (lf 68726792429613) (lf 68726792429613)) (lf 3424565))) (node (node (node (lf 13221798021) (lf 3539315) (lf 13221798021) (lf 13221798021)) (node (lf 11068532865973856059404) (lf 954857684640038928) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1761367) (lf 9150539919346505515054) (lf 1761367) (lf 1761367)) (node (lf 68727329300533) (lf 1153011673955860492) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 9961448974183116652550) (lf 138549404860432) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11363716799950764785700) (lf 7822176178857304195102) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 778327) (lf 954868679756546112) (lf 778327) (lf 778327)) (node (lf 140754200477928) (lf 9076734915458884042774) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 7896026205551422750854) (lf 1008901980485435427) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953559221) (lf 9298239963929923944478) (lf 12953559221) (lf 12953559221)) (node (lf 7986798663) (lf 891797947497889800) (lf 7986798663) (lf 7986798663)) (node (lf 3375377) (lf 1153049061109858372) (lf 3375377) (lf 3375377))) (node (node (lf 30239724216359) (lf 963886881576763476) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047028745) (lf 8855256905078282829868) (lf 7047028745) (lf 7047028745)) (node (lf 16980484325) (lf 2097307) (lf 16980484325) (lf 16980484325)) (lf 3522881))) (node (node (node (lf 13355786375) (lf 3473789) (lf 13355786375) (lf 13355786375)) (node (lf 61026049777679) (lf 864790088797028368) (lf 61026049777679) (lf 61026049777679)) (node (lf 1108007568553853078) (lf 7896071253637961613364) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905641205941) (lf 9076536752677232869390) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1225023080250851336) (lf 963857187447791646) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 30239992635415) (lf 6641611579735509680158) (lf 30239992635415) (lf 30239992635415)) (node (lf 843877) (lf 9150593972437638709312) (lf 843877) (lf 843877)) (node (lf 9445872513900345000124) (lf 1153055656032239652) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 157232243326990) (lf 1116991674574110772) (lf 157232243326990) (lf 157232243326990)) (node (lf 21475369020) (lf 819747495990444072) (lf 21475369020) (lf 21475369020)) (node (lf 66528037642313) (lf 10403037198) (lf 66528037642313) (lf 66528037642313)) (lf 3408159)) (node (node (lf 6715398561535624495238) (lf 1080981571400237142) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14027382927) (lf 7896161321232462676012) (lf 14027382927) (lf 14027382927)) (node (lf 16175194287) (lf 1044943975603830854) (lf 16175194287) (lf 16175194287)) (lf 3342667)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (node (lf 128104447402121) (lf 1135043453861691459) (lf 128104447402121) (lf 128104447402121)) (node (lf 16175079633) (lf 8264952088618760306734) (lf 16175079633) (lf 16175079633)) (node (lf 16175177961) (lf 1153012773199069192) (lf 16175177961) (lf 16175177961))) (node (node (lf 92368171745412) (lf 95668450738192) (lf 92368171745412) (lf 92368171745412)) (node (lf 16174669993) (lf 1080969471201902608) (lf 16174669993) (lf 16174669993)) (node (lf 1558297154291384394) (lf 9298167918430513791028) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 7986667575) (lf 114359142055956) (lf 7986667575) (lf 7986667575))) (node (node (lf 117110136283283) (lf 783720896249823267) (lf 117110136283283) (lf 117110136283283)) (node (lf 417835) (lf 8855256897381701435422) (lf 417835) (lf 417835)) (node (lf 7315726437) (lf 8265105231896812109908) (lf 7315726437) (lf 7315726437)) (node (lf 1157561459784024256) (lf 17181474884) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1368227) (lf 954868685058244672) (lf 1368227) (lf 1368227)) (node (lf 15369674949) (lf 9298122875837170237480) (lf 15369674949) (lf 15369674949)) (node (lf 1117024664621465768) (lf 1130512369127571492) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3326251))) (node (node (node (lf 2483200005) (lf 3260781) (lf 2483200005) (lf 2483200005)) (node (lf 11745452171) (lf 92363808899088) (lf 11745452171) (lf 11745452171)) (node (lf 64327135043605) (lf 8855301942174068244526) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 1153030365385375752) (lf 16577880243) (lf 16577880243))) (node (node (lf 11610988683) (lf 116561319460880) (lf 11610988683) (lf 11610988683)) (node (lf 12282405043) (lf 1117010363385823248) (lf 12282405043) (lf 12282405043)) (node (lf 761941) (lf 8265096208204882935862) (lf 761941) (lf 761941)) (node (lf 8121147509) (lf 7305658333195195957270) (lf 8121147509) (lf 8121147509))) (node (node (lf 14429642899) (lf 1135001675037114412) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150015983770) (lf 8265096195010743402526) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443547845) (lf 9298240000213807661152) (lf 16443547845) (lf 16443547845)) (node (lf 3383707) (lf 17181802604) (lf 3383707) (lf 3383707))) (node (node (lf 95119098552453) (lf 123156241842248) (lf 95119098552453) (lf 95119098552453)) (node (lf 7047028807) (lf 7084360466799689891884) (lf 7047028807) (lf 7047028807)) (node (lf 139104396091627) (lf 13959913552) (lf 139104396091627) (lf 139104396091627)) (lf 3359035))) (node (node (node (lf 1543577607) (lf 3277173) (lf 1543577607) (lf 1543577607)) (node (lf 12684992677) (lf 1116987273641295888) (lf 12684992677) (lf 12684992677)) (node (lf 7986667543) (lf 9150548926545760272430) (lf 7986667543) (lf 7986667543)) (node (lf 112434528969722038816768052) (lf 6051198666989325418510) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11745222795) (lf 774708756708950046) (lf 11745222795) (lf 11745222795)) (node (lf 134702322573477) (lf 9150341752166807830558) (lf 134702322573477) (lf 134702322573477)) (node (lf 1843423) (lf 1116998268757803072) (lf 1843423) (lf 1843423)) (node (lf 2056427) (lf 107763145932836) (lf 2056427) (lf 2056427))) (node (node (lf 1220745) (lf 1080971124630487086) (lf 1220745) (lf 1220745)) (node (lf 16980091061) (lf 7822194198753371848744) (lf 16980091061) (lf 16980091061)) (node (lf 16577798375) (lf 1044920334828765192) (lf 16577798375) (lf 16577798375)) (node (lf 3277077) (lf 1153035867104346182) (lf 3277077) (lf 3277077))) (node (node (lf 56628003266567) (lf 1080980466318344227) (lf 56628003266567) (lf 56628003266567)) (node (lf 15906611409) (lf 7822284272944942678060) (lf 15906611409) (lf 15906611409)) (node (lf 9298240007368016167084) (lf 936856485035114564) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3227973))) (node (node (node (lf 11208417415) (lf 3383707) (lf 11208417415) (lf 11208417415)) (node (lf 1360147563759845390) (lf 1008905279020367888) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 8120885333) (lf 9298023803242437673012) (lf 8120885333) (lf 8120885333)) (node (lf 139104664330421) (lf 107761669537806) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5570224147) (lf 1116979577060089886) (lf 5570224147) (lf 5570224147)) (node (lf 1396146124410372118) (lf 7822203200455068467230) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1892581) (lf 9298276011418640646208) (lf 1892581) (lf 1892581)) (node (lf 25636552798) (lf 127554489745446) (lf 25636552798) (lf 25636552798))) (node (node (lf 10671546511) (lf 954863187500105782) (lf 10671546511) (lf 10671546511)) (node (lf 1581247) (lf 7896071247040891846696) (lf 1581247) (lf 1581247)) (node (lf 108807751488355205487820872) (lf 1130494775867523092) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3522847)) (node (node (lf 8486322024707295297670) (lf 1135024764781297750) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966907023) (lf 9298113870836938735660) (lf 14966907023) (lf 14966907023)) (node (lf 1974385) (lf 140754334302278) (lf 1974385) (lf 1974385)) (lf 3342673))))) (node (node (node (node (node (lf 155655) (lf 3277145) (lf 155655) (lf 155655)) (node (lf 57727112224777) (lf 1080987068958376032) (lf 57727112224777) (lf 57727112224777)) (node (lf 130856783577230) (lf 8855446056262632734764) (lf 130856783577230) (lf 130856783577230)) (node (lf 1657386792662171728) (lf 1130538762373087342) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 22541129293831) (lf 3539327) (lf 22541129293831) (lf 22541129293831)) (node (lf 16040452263) (lf 100060390408208) (lf 16040452263) (lf 16040452263)) (node (lf 8120967253) (lf 1116991671688036404) (lf 8120967253) (lf 8120967253)) (node (lf 9150688575524852891828) (lf 17181032462) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14161436819) (lf 878296496611885096) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418983) (lf 9297942726354516951070) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925351) (lf 1135023662652096584) (lf 1925351) (lf 1925351)) (node (lf 141304224751809) (lf 17181229094) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 8191210140077751713934) (lf 1008906378532118582) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 581699) (lf 963862685005971496) (lf 581699) (lf 581699)) (node (lf 136905372803303) (lf 1130493676490096662) (lf 136905372803303) (lf 136905372803303)) (lf 3326245))) (node (node (node (lf 1597579) (lf 3228003) (lf 1597579) (lf 1597579)) (node (lf 1044928033423917192) (lf 819741997224149008) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14430150867) (lf 819750794525327406) (lf 14430150867) (lf 14430150867)) (node (lf 16175145169) (lf 129751499767816) (lf 16175145169) (lf 16175145169))) (node (node (lf 9597722763) (lf 107214463729680) (lf 9597722763) (lf 9597722763)) (node (lf 16174817449) (lf 123151745351696) (lf 16174817449) (lf 16174817449)) (node (lf 1827027) (lf 7822284278442500816950) (lf 1827027) (lf 1827027)) (node (lf 136905775440055) (lf 17181081620) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 954862087049461892) (lf 954857684640038947) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548443) (lf 8265006123018195828766) (lf 1548443) (lf 1548443)) (node (lf 7315693605) (lf 9150593983432754987092) (lf 7315693605) (lf 7315693605)) (node (lf 3227907) (lf 134153707094086) (lf 3227907) (lf 3227907))) (node (node (lf 24741763391493) (lf 1008911876090232867) (lf 24741763391493) (lf 24741763391493)) (node (lf 12027736550504451858498) (lf 9298239969427482083368) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040960235) (lf 11141341222) (lf 16040960235) (lf 16040960235)) (lf 3359023))) (node (node (node (lf 11074084997) (lf 3375473) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 1116985074618007568) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510330671253) (lf 1008901980485648430) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329415253) (lf 1153049057083326472) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 25839664226315) (lf 123151745310736) (lf 25839664226315) (lf 25839664226315)) (node (lf 8929043885775664726162) (lf 1117024657037197328) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1810645) (lf 8855401025763917086774) (lf 1810645) (lf 1810645)) (node (lf 136905775554793) (lf 127553416003606) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14429642887) (lf 819750800632234030) (lf 14429642887) (lf 14429642887)) (node (lf 8389140541) (lf 8855401012569777553438) (lf 8389140541) (lf 8389140541)) (node (lf 7449944167) (lf 738675560167014408) (lf 7449944167) (lf 7449944167)) (node (lf 3178765) (lf 17181868148) (lf 3178765) (lf 3178765))) (node (node (lf 125906229502117) (lf 136350381572168) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120437257) (lf 9150395803058917769260) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726061) (lf 16846258284) (lf 15906726061) (lf 15906726061)) (lf 3522875))) (node (node (node (lf 4764852231) (lf 3449251) (lf 4764852231) (lf 4764852231)) (node (lf 15906218125) (lf 95662343831568) (lf 15906218125) (lf 15906218125)) (node (lf 118211661586583) (lf 9150666020136072118318) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664576213) (lf 7305586271203111387150) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 783713206178758790) (lf 864777994370547742) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 846776247694688404) (lf 774706002158518302) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1585320401457348688) (lf 9150539929242110165056) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1711436585126035516) (lf 134151425392676) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 156134677839884) (lf 98966985834548) (lf 156134677839884) (lf 156134677839884)) (node (lf 12953575583) (lf 7822203205952626606120) (lf 12953575583) (lf 12953575583)) (node (lf 16040911015) (lf 10403020812) (lf 16040911015) (lf 16040911015)) (node (lf 3375389) (lf 9076897076931306881104) (lf 3375389) (lf 3375389))) (node (node (lf 100617059377319) (lf 1135023665269669972) (lf 100617059377319) (lf 100617059377319)) (node (lf 129757137731780) (lf 9298023798844391161900) (lf 129757137731780) (lf 129757137731780)) (node (lf 7449960495) (lf 1130534361507938372) (lf 7449960495) (lf 7449960495)) (lf 3211591)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333122667058085896) (lf 1135030259721961539) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 53331750363153) (lf 9298239971626505338924) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194349) (lf 78074452492296) (lf 16175194349) (lf 16175194349))) (node (node (lf 9740205138888510980100) (lf 136350381572163) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 96218744414351) (lf 1080963973643681808) (lf 96218744414351) (lf 96218744414351)) (node (lf 1549304248956272724) (lf 8855392017465150701620) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8121147507) (lf 8560027921910960783380) (lf 8121147507) (lf 8121147507))) (node (node (lf 5704425491) (lf 963862690173468712) (lf 5704425491) (lf 5704425491)) (node (lf 855784546461073558) (lf 8264952079822667284510) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1990891) (lf 1135024762163740744) (lf 1990891) (lf 1990891)) (node (lf 141303956250849) (lf 9076870032243798425638) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 15033958558) (lf 1116992774085738550) (lf 15033958558) (lf 15033958558)) (node (lf 1630403) (lf 1134999473396187176) (lf 1630403) (lf 1630403)) (node (lf 132506789388457) (lf 1130531059885998102) (lf 132506789388457) (lf 132506789388457)) (lf 3309863))) (node (node (node (lf 872488965) (lf 3178857) (lf 872488965) (lf 872488965)) (node (lf 7181017131) (lf 963857187447488528) (lf 7181017131) (lf 7181017131)) (node (lf 14430134419) (lf 8855256906177794457646) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 17180983304) (lf 7986913395) (lf 7986913395))) (node (node (lf 1155085) (lf 105557613084688) (lf 1155085) (lf 1155085)) (node (lf 131954281660584) (lf 963886874261880848) (lf 131954281660584) (lf 131954281660584)) (node (lf 1728667) (lf 9150449851752004452406) (lf 1728667) (lf 1728667)) (node (lf 1117028513516142806) (lf 90170020102166) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 47830836371463) (lf 1008900880973791267) (lf 47830836371463) (lf 47830836371463)) (node (lf 2056383) (lf 954849988058873886) (lf 2056383) (lf 2056383)) (node (lf 15906709733) (lf 9298276022413756923988) (lf 15906709733) (lf 15906709733)) (node (lf 3318163) (lf 134154378182736) (lf 3318163) (lf 3318163))) (node (node (lf 29140078338053) (lf 1080969474624847936) (lf 29140078338053) (lf 29140078338053)) (node (lf 15503909063) (lf 783720897994670124) (lf 15503909063) (lf 15503909063)) (node (lf 68726792478765) (lf 1130537658029604902) (lf 68726792478765) (lf 68726792478765)) (lf 3326259))) (node (node (node (lf 13221601413) (lf 3539313) (lf 13221601413) (lf 13221601413)) (node (lf 11068316684945203691532) (lf 819749693805658128) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1098999269653364884) (lf 7896161322331974303790) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 66528306044981) (lf 6125057699778824273932) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 25840603750411) (lf 131954482479120) (lf 25840603750411) (lf 25840603750411)) (node (lf 64324987412501) (lf 6420223629252828135454) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510338135) (lf 9150666024534118629430) (lf 6510338135) (lf 6510338135)) (node (lf 1153058410315284712) (lf 7674737329858134196246) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 118209782145171) (lf 954858789453594670) (lf 118209782145171) (lf 118209782145171)) (node (lf 499757) (lf 9150593953745941037086) (lf 499757) (lf 499757)) (node (lf 7986864231) (lf 16845438984) (lf 7986864231) (lf 7986864231)) (node (lf 3162383) (lf 1153030369411907652) (lf 3162383) (lf 3162383))) (node (node (lf 8412526037914533249156) (lf 138551552344136) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047094345) (lf 7822239236948668891180) (lf 7047094345) (lf 7047094345)) (node (lf 16980517101) (lf 16846323828) (lf 16980517101) (lf 16980517101)) (lf 3440961))) (node (node (node (lf 9597689991) (lf 3391869) (lf 9597689991) (lf 9597689991)) (node (lf 25841409253391) (lf 1080959575597105168) (lf 25841409253391) (lf 25841409253391)) (node (lf 999917328870719638) (lf 8264961099116549947444) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104933028053) (lf 7231862345302922264590) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 44531361882121) (lf 954849988058832926) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002857884217955877012) (lf 8855211861385427648542) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 17248821469) (lf 9150548936441364922432) (lf 17248821469) (lf 17248821469)) (node (lf 139104664527037) (lf 8560172045895129923620) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1279072875734794252) (lf 1008905283517022260) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 864796144030826654) (lf 9297942731852075089960) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9076870068535266164902) (lf 140747891376140) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490077)) (node (node (lf 100617059360903) (lf 1008923970718318659) (lf 100617059360903) (lf 100617059360903)) (node (lf 129757137633420) (lf 1080958476085690412) (lf 129757137633420) (lf 129757137633420)) (node (lf 132507192090799) (lf 140754334285892) (lf 132507192090799) (lf 132507192090799)) (lf 3342663)))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 1335429) (lf 1335429)) (node (lf 128104447402149) (lf 1135039058432458864) (lf 128104447402149) (lf 128104447402149)) (node (lf 1513271053890756624) (lf 810743595270570030) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16175194321) (lf 1153011673687425032) (lf 16175194321) (lf 16175194321))) (node (node (lf 9740205152083120300036) (lf 107213658325008) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12953444525) (lf 954868679756480528) (lf 12953444525) (lf 12953444525)) (node (lf 778333) (lf 8855401024664405458996) (lf 778333) (lf 778333)) (node (lf 7986896951) (lf 9076545763175022510100) (lf 7986896951) (lf 7986896951))) (node (node (lf 10182981059645083369476) (lf 1008913530189774888) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1107989974220062870) (lf 819741998432305182) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1990819) (lf 1117024657037197384) (lf 1990819) (lf 1990819)) (node (lf 1157563659344281792) (lf 127556503011396) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 352291) (lf 105557948653632) (lf 352291) (lf 352291)) (node (lf 11953940559313576148996) (lf 9298113868637915480104) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9150666052579048063144) (lf 11007123492) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3162411))) (node (node (node (lf 1409392645) (lf 3178861) (lf 1409392645) (lf 1409392645)) (node (lf 11745468587) (lf 1134993975837704208) (lf 11745468587) (lf 11745468587)) (node (lf 7852433477) (lf 7822284274044454305838) (lf 7852433477) (lf 7852433477)) (node (lf 16443662547) (lf 1153029265873731592) (lf 16443662547) (lf 16443662547))) (node (node (lf 3020038157) (lf 116553869975568) (lf 3020038157) (lf 3020038157)) (node (lf 3691405331) (lf 1135023662652096528) (lf 3691405331) (lf 3691405331)) (node (lf 8389402717) (lf 1080963973643829302) (lf 8389402717) (lf 8389402717)) (node (lf 1112522164304265398) (lf 9002749780780306956310) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 84023517546408279781031942) (lf 1080958479508570156) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1400987) (lf 1116979577060130846) (lf 1400987) (lf 1400987)) (node (lf 16443613413) (lf 9150666042126304673878) (lf 16443613413) (lf 16443613413)) (node (lf 3482023) (lf 135255500439656) (lf 3482023) (lf 3482023))) (node (node (lf 88255274414891845003001860) (lf 1135012667535679552) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4899528773) (lf 8855220876281263800364) (lf 4899528773) (lf 4899528773)) (node (lf 13429788193594314408036) (lf 16845930564) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3359031))) (node (node (node (lf 7231862348606289805445) (lf 3178869) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11068532865973856010252) (lf 963864884028997648) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7986667603) (lf 9298113871936450363438) (lf 7986667603) (lf 7986667603)) (node (lf 68727329169461) (lf 91268860657676) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9961448981879698046982) (lf 138546787147792) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11363716799950764785684) (lf 7895963155152276619294) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 6376054815) (lf 963875879145504832) (lf 6376054815) (lf 6376054815)) (node (lf 140754200461544) (lf 9076897045045469675542) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1237141) (lf 1008901984982138926) (lf 1237141) (lf 1237141)) (node (lf 12953559213) (lf 9298275992726942973982) (lf 12953559213) (lf 12953559213)) (node (lf 7986798631) (lf 1130512367248523272) (lf 7986798631) (lf 7986798631)) (node (lf 3408145) (lf 1153051260133146692) (lf 3408145) (lf 3408145))) (node (node (lf 30239321546759) (lf 1008922875703066708) (lf 30239321546759) (lf 30239321546759)) (node (lf 1486246156182241290) (lf 9150404810258172526636) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 139104127590573) (lf 2097403) (lf 139104127590573) (lf 139104127590573)) (lf 3547567))) (node (node (node (lf 10134610055) (lf 3506557) (lf 10134610055) (lf 10134610055)) (node (lf 1360112928808026126) (lf 98960878764048) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 9076798001593970114710) (lf 8265006135112823734324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641074869) (lf 91268994875406) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1225023080250834952) (lf 1008893184392585246) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 65424633258023) (lf 6715398556030482104350) (lf 65424633258023) (lf 65424633258023)) (node (lf 942181) (lf 9298167925027583557696) (lf 942181) (lf 942181)) (node (lf 9445872513899808129212) (lf 107763280150566) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1288081172555022350) (lf 1135006073083625524) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 21475369020) (lf 8264961092519480180776) (lf 21475369020) (lf 21475369020)) (node (lf 66528037642281) (lf 16845488142) (lf 66528037642281) (lf 66528037642281)) (lf 3440927)) (node (node (lf 8486322024707362447522) (lf 1117010366271782998) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14966988943) (lf 8265096202707324796972) (lf 14966988943) (lf 14966988943)) (node (lf 16040943791) (lf 1130531063107223622) (lf 16040943791) (lf 16040943791)) (lf 3211601)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 11342749833) (lf 756691601501437968) (lf 11342749833) (lf 11342749833)) (node (lf 16175079633) (lf 8855247898978539700270) (lf 16175079633) (lf 16175079633)) (node (lf 17248952557) (lf 107761266884616) (lf 17248952557) (lf 17248952557))) (node (node (lf 1138699) (lf 107214061027344) (lf 1138699) (lf 1138699)) (node (lf 16174817455) (lf 1116998268757737488) (lf 16174817455) (lf 16174817455)) (node (lf 1827037) (lf 9150666023434607001652) (lf 1827037) (lf 1827037)) (node (lf 113038991888536552793096246) (lf 129752305074196) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12147925125) (lf 878297596391964716) (lf 12147925125) (lf 12147925125)) (node (lf 172627352502314) (lf 9150404802561591132190) (lf 172627352502314) (lf 172627352502314)) (node (lf 7852597349) (lf 8855401042256591503444) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 114362497499206) (lf 3162371) (lf 3162371))) (node (node (lf 1400995) (lf 954868679756505152) (lf 1400995) (lf 1400995)) (node (lf 14295801989) (lf 8855446054063609479208) (lf 14295801989) (lf 14295801989)) (node (lf 1117024664621449384) (lf 1044925283906158628) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3375405))) (node (node (node (lf 4630683653) (lf 3342701) (lf 4630683653) (lf 4630683653)) (node (lf 15772016811) (lf 954855485616750608) (lf 15772016811) (lf 15772016811)) (node (lf 102762974726246480931749908) (lf 9150449847353957941294) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16309182643) (lf 8560226073697495678984) (lf 16309182643) (lf 16309182643))) (node (node (lf 11610988677) (lf 117653515821072) (lf 11610988677) (lf 11610988677)) (node (lf 12148170899) (lf 1135024762163740688) (lf 12148170899) (lf 12148170899)) (node (lf 1024093) (lf 8855392018564662329398) (lf 1024093) (lf 1024093)) (node (lf 8121147497) (lf 7674593214670058078230) (lf 8121147497) (lf 8121147497))) (node (node (lf 10671546503) (lf 1135001672419401772) (lf 10671546503) (lf 10671546503)) (node (lf 1548349) (lf 8855392005370522796062) (lf 1548349) (lf 1548349)) (node (lf 16443547813) (lf 9298276029010826690656) (lf 16443547813) (lf 16443547813)) (node (lf 3178761) (lf 134156391448686) (lf 3178761) (lf 3178761))) (node (node (lf 125905692598437) (lf 123151745351747) (lf 125905692598437) (lf 125905692598437)) (node (lf 4899528713) (lf 810742495758942252) (lf 4899528713) (lf 4899528713)) (node (lf 16175177963) (lf 16846028880) (lf 16175177963) (lf 16175177963)) (lf 3391803))) (node (node (node (lf 2617319431) (lf 3309941) (lf 2617319431) (lf 2617319431)) (node (lf 11611185293) (lf 1135001672419213328) (lf 11611185293) (lf 11611185293)) (node (lf 65426781003799) (lf 9298122879135705120814) (lf 65426781003799) (lf 65426781003799)) (node (lf 112434676557187076642734132) (lf 81373390077966) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 96217938911367) (lf 878296495940796446) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702322573461) (lf 9297915704756752678942) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827031) (lf 1135012667535720512) (lf 1827031) (lf 1827031)) (node (lf 2072701) (lf 108862657576996) (lf 2072701) (lf 2072701))) (node (node (lf 10067542152) (lf 1116999921649516590) (lf 10067542152) (lf 10067542152)) (node (lf 16980091053) (lf 7895981175048344272936) (lf 16980091053) (lf 16980091053)) (node (lf 15638257863) (lf 1130531058946473992) (lf 15638257863) (lf 15638257863)) (node (lf 3162391) (lf 1153049061244076102) (lf 3162391) (lf 3162391))) (node (node (lf 88859811120685952419553314) (lf 1080980466318344259) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15906513037) (lf 7896071249239915102252) (lf 15906513037) (lf 15906513037)) (node (lf 1957999) (lf 1130517868833275972) (lf 1957999) (lf 1957999)) (lf 3260741))) (node (node (node (lf 13355901063) (lf 3408255) (lf 13355901063) (lf 13355901063)) (node (lf 11745452199) (lf 1080962874132037648) (lf 11745452199) (lf 11745452199)) (node (lf 6510272585) (lf 954862082686779444) (lf 6510272585) (lf 6510272585)) (node (lf 134705544077493) (lf 108861181181966) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10134659219) (lf 1134996726899245086) (lf 10134659219) (lf 10134659219)) (node (lf 1396180759362289702) (lf 7895990176750040891422) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1925349) (lf 963886874261880904) (lf 1925349) (lf 1925349)) (node (lf 25636487262) (lf 129753513033766) (lf 25636487262) (lf 25636487262))) (node (node (lf 14966579351) (lf 963870386754863158) (lf 14966579351) (lf 14966579351)) (node (lf 17248559295) (lf 8265006128515753967656) (lf 17248559295) (lf 17248559295)) (node (lf 108807456308923179341512744) (lf 10403086356) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178789)) (node (node (lf 1384489) (lf 1135024762163740739) (lf 1384489) (lf 1384489)) (node (lf 16040648847) (lf 8265105209906579554348) (lf 16040648847) (lf 16040648847)) (node (lf 62129856946281) (lf 1044949473161969744) (lf 62129856946281) (lf 62129856946281)) (lf 3424597))))))
set_option maxRecDepth 524288 in
private def p37262 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x413e2a081d0a09b110c258504b814e0302824c6350d05411e31a853d0d0541161b4830ea08713f427f85fa9f333e6413d50418a723f420dac8690fca0eaa01cc193007209340da46b5814e039a359c6b30a121ad280ac31f202a21b281fc19d03fb15ac0fe503d910e1f1e18f87d70f8d40ee180903991021eee43387baa06f1ac4357830d08dd40d6214864090b31f9c4358858a067067c11c802aa063007c28c502f8ab20eae1c383aaa05b0a2c2fd502b8d823d12814c38700da0eb242ec84310b9409e15e833ca04b06742b38518a0470c9c258502189ba100a80fc86b0e811fee40a87faa03b1f94434873e8fff219c3ff43a380920e8a80dc5190db618ec25850198ab6165a80bc31f0f96405643e87bc8f0b064c3c281b890cb0d141bb47358e6a21921cbc385072d404e1c383a6a02321a43f2500f832606d2805c6db201540361c28521078a0e5a805c6370961402629083c90b0102ae05580e6a00f19f437a4fd7828613840c34f0b8cf2199c28c4ec589ce3b0e1bc881d103e1f4a75ec6d9099219bc37c4e7f887605aa37bc4cb0ded1c9621783f508dd1c8e00787250e4539e627386ff1ccb3e0440b47878012000475e42178a6a085c2cc4087870618a4157405780ae017404380611d85021e02b80ef00ba3b143c3805781de018402b8f1f00ae017c030805b010e39e40be8f0a888b110422284b0851f13940c7408780ae018402d80871cfd02262b081fa810f015c030805902fa0a3c043828501ce008c0b2815506120c146dd808887ef06742b0821b03f1022619e8f2b0702400a043c057010e0224030828507f206740a48fd707ed0a3e055828f01cd015e02b80ef00be399477d5005898e0fb2800c29b031d399602b8e649e6319dc3694ebf871e157c1da4e69857a0c42731c34706f1201e79686bf1e611cae39588070921015e2b6805900ae3fcc1c780591cc5015e02c80570ada0e3c731c1490769015e2b68059033a07ec14a8057011202dc5e6405781de017403080571d860bcc02e805f00b601643c38ebf1cd23fca3c3c05d00b61e1a02bc0ef00c2398c78f8e6300ae017c0308ef89fff0e341d14e67871a066c02a802a8727109c25840579cc6015c179806100b60e4c73f83f7833a01640fe856b02fa039c1fb80130046055423684271e26142c27e83a287270e4c731c2f301de017c02d80591cc63fcc77d82f31ccd398e02f80ef1cc63bec732c05f00b639927fac4c70961398e077805b1cc63ffa42fc355031d1cbe397885e9cc715b41798059071e0ed40ce856d03f60a6c0a18419031d015e02b82f31cc603bc0308f1f01de017c02c8ff31df5398e02b82f300ba01847fa8ec305e6015c7fa805d00be016c02c8ff307ea398a7fac0870112017c03080591fea40040be80e7004a0fe47eb8f0b9e160e0c801c4f1031d3f5e02c81fd0ad615847908fd71e491e0643587809faf3ca435f8fd6a003018402d8e7e9feb017c02d80591ccf3fcc732c3f51ced015e7fa82f301de017402f806100b6015c7348e670f0f0fd473247338e661e1a02bc05701de017c02d8efb1fff0a147404057815e017c030805b00ae0e4c73c8fff02fa063a7ffc05f00c213c4785439380c2016c1428e7e80af055c1c9805f00b6021402c83f51cee0e3c0ce827f0ada07ec1da8213027a015c01580ad82ca02b2141c28304fe0cf275ec4911fb60e62733ce67050a3af27f0c843100d1dce7f087729cd339a41428ebe9feb03bc0438189016e3fd27fec4c308320fa27fac05d00b6063414b8ff505362d840ba84b909a61cf63b9873d102e139a7fdc56b03f53fe608d812100553fde263844c9fc73f8c2734ff5852e0a6c5664ff3833a15b40fe474b90c21d2a7ebc5471fad1d76421875c9077218441d4ff18c6a1a027f7cfef1a7a174c6054fef8b9e176c6034fed898a0d747f5c6d90ded3fa643587da9fcf15b40fd4fe58ed220623d0c8710f413f8e43788189fc321f443648018e6a20023c2c7e1102a1e127efc4cb07dd3f762488fdb8fb621ac4024fd98f6a219c3b54fd78012000429083970b023f563ed886b10613dfe2dc84fb1efe20da7e9c64d069a1b927e8c5a70bb93f3e43d860690e71ed443388729f9b15742ca459f89fa1ac22cec59d09fa167a7e5c73910ed3f262b186b090f721ec43e8846909704941cf84528e6f1cdc4254faf869e3eba7e3cf8110d93efe1a58fbe9f8b0c6419882929f87067c0d0833c9f831b641af85db0df13efe25f864d0dc93ef639b875901e53eee3e6876990e21da23cbcfa506e91c86390879704693ee61a3834317e53ede3e687b390e21eca7dac39109613ece05f81c504d53ec60858643089d3ebe25f8fad8b661b9a7d5c2bd1f5308dc1ad833c9f4f12fc0b54fa590de1f327d1c1bb055d3e8615a83009f3f12fc3724f9d8a7a0e8a3c4c8690f113e6e7bd837a8fab0dd439dc73b0fa9208e390882309f53e667ca86fe9f2f09ec7cac8830f5721343d547a790fa1e9a7c9c0ff00553e46213844e9f1f07041134f8d8c0e1b9c424886f90e221ba7c5c3791f1305ec7c3c7cb1f0b21f43b94f83910a1dee40f877a9f0321f443d4f7f90d2208a7bec3791ef721ec43e87ca9ef30d141bc80b71eef1f4c0b687398e721dba7bac0b702da03cc7b9c76910e21d5a7b8c4b9068a05aa7b7c4d302f1) (ReplayFast.packedGroup 6 0x3a3c43e80f9079e3ad2455c315145e289c34e8ee890fb0c5443e8e8f1ca6028401b88aa9d1f0f3c74748ab80ca22ac832ceaf05f63ba2455c1951156078c81bc72d0f1d401e297860d0b31393e07582191c9d3dd67ea8ef09ddf0f3c1e18eee9ca70f3c7294ef18a4215fa73fc565210939ce1e78e7290fb0f3c76d4871a05e41dc83f486b8dae18d436a4869894e100a433c28710c7159c0fc486187860eec7764855893e100a429c75d001d21461e783bb1de1213625c8e7e820b3ed4082484b8ad640da099c06b02651f861e587e090870f04832482d869e3dd2415c3bd219120a62ad90c0904f14bc848481f871a41aa230c06d08c1207636c9006902b131c42541b3832606ca0dcc193037106de0c981b6872b0e141ca439b870a0e6a0f2c19503c90eb61c383ac83c306540f041df832a077a3ebc3c921c51df63eb877c8ee31f5c3b847c5903e1f123e4c81f10390aee3e482ba8e531f2439447318f921cc23a6c7c90e991d163e487448f7f20543df472d902a1cb2404c81510111fb640a87ec8ea720543a94795909a1e523acc84d0eb1204643388108f6b219c3da480f90e2203a3e1c8710f851e6e438879a8fe321f43f847b790fa1eda409c84310c51e6643087988ff321843fc474990d61d223e0c8690f811c7e434871e8c672154319481190a618ca407c8510c6513ee41684fa901b20ac27d47f5905213ea3f9c82709f51276409849c8fe3203424e47c5902212723e1c80f09390f5e3fa83d68f831fc41eb47bf8fe60f5a18fc7c5063d1ebe3e0831e8f3b1f0c18f479b8f7e0c7a15dc7af057508d63cd82348f331e6411a47298f3a08d2007c729001d1c9e393800e8e3f1c7c007472d8e5a003a398c731001d143e28785dca12b019c84a507f80da41fa18bc38f062d424e1df9092a09f066c82750358db640d201cc527007140be036902e9faf05847eb46f78db21bda10bc561042d04260b181088c831b6c3204243833e090a0fcc19d03f107de0ce81f683a3066c0e841cf8336073a0e5c19b039507360cd81cc83eb06740fa45a98dba16a237ac6d90de91bce36c86f28de31b6437842c783420b1a219c391086507260cd81c8830f05840c346f98db21be27cfc3531f3d3fee03e8ffa88d715a4235509f80f2427a7f9c0811fe53f062658fc0a1f3153486d506f86620cb418843a78a960e1c83783a6a1ef109c23650f5827200aa86dc3c921b543ce38e866f0e3543c616f833ca1df01cc0ce8219050a07e2876c53d088a0e8a875c073013943a610c809ca1cf11d47ed8494a1bf17fc2be478d893a0c7c86f88108ecb01a40ca90a10eca1e32834c3c920d1439626f8406a1c700fc83450e1855e3ea41584fab86d23eaa3b7c76f063e437e40f87c48f231f243c850dd8b4e100286dc03f20123f548344ffb833a0c347fd50d989be11c286bc26d01a943562718400a0d30e142909068a1a73eec1b950ab870e42aa868c4410961041680584b1020a10ca867c2670561433604083b5871e15b41da4101820212c2826c4cb0e35111e223904c87330e141cc41e3832a078a865c0e9012107f603e819d061a07f21d5c54b0755432628f86c120a1431e0188092a18b037401550718a9641c284bc469212d0ff61fe84b088d70e3c03f846a904b17ac27d884110d62092861c4c7089d430611290bc9cf3134473c50bf86c60c4a85ec6130b3120e64358838a1770124112809c887b14a421e865c8e9f21a43a747bd90fa1ef418f50b98546030285bc439007e045a85ac35b05dd42ce31a86ae8fb71f6c84a50b18e8a1f243f783a8a15f0d741734fe7833a3f9a229c6a9062902260ce808888a311442508452a15b1aa423947db81aa1d443f440978fb621ac0368096a157116c1d650a980860272853c03f087203e41cc81350fb21d7e434875ea14b09b42f548058fb610e443588050929428e2d085b8a14303e409a509f850a0fda84ec50b0a1a00aa230c38705f6118483f9077a0ee1fb284dc05f0125426602e8092a12f1194258507989be12c23f2d02f20f21f9284ac5510755424e030907ca123086c30e859686170c1c185833ca11f21ac41284fa83f706740fd47e1806a10dc23a86590e5f1cbc3f0508d8abe407e299859a84b7407c04740978fce40ba04ac04b0152096c0604001812a000404b446b88d60ed2845c6110b2942263b48774a10f08fc19e5085871e0ed280fd01f0fb5420e01a8474a10318942cb507f832a15640f1507d870e155422c83aca0f7014c0af507990d21cfc049426384c6096c19e5077902a1e3a0dac1b50fb141d628785faa0e714742c0506fa0de1602838c3ab20df40444174475870a14a421b839887530e1c1d443a3871e0e8a239c473094e11d2836c42708e141ae31a853d0a3141a621c83989f3b0e347ce5067806a024a830c2fb20c104ce1c383ad02660bc43f544618aaa11841d65065a0a2018441a80930e8720543a143178ad201d41da4315862a0cac18b50638d020b043425061832a1e323a8c8610ea11e362a6806903c51d963c682f190861d92092c1c1024a0bb6178832305d9417e268905d8dfa416e7c181789fcf02047f35059828613842385057a0ae31f41a88bbca0af0d1c1a0834317911a2e0cd804d03911a1634585010d09415643a87a3909a1e8a829c64d0ca233a2828c54b0b01)) (q (ReplayFast.packedGroup 6 0x478e3d38276a3c315ac0fb51df8762100a8eec3591fd5476e03c81f4a3b308ac0ea8278a3af17948eac4d90dfd474e3da82d4a3a314ec0e651838216460a83ac50920e9473e34982b5207a1bf28e6c63b0865472e33882e88f5b1eb413d51c98a76072a3d6c77b0f59471e0ea8276a38b0c7416a51c38bca1bea8e0c4d122bd46fe1158254a37b195c43951bb876610128dcc705236f19c437a51b58bbe1bfa8d9c1ef208946c6396880c8b8317342e08518a35f13548c751ad8c863e7a8d5c87922cd46a61a686570dc9456626b869122b2459a8c8c35f2321469e2f286fea34b0af417551a38a723ffa8d0c7970dc9467e34681290629467626c915ea3373e943735039a0721bf28ccc123089d21ce1a688730dc946462629190a32f159c0fb51658d261bf48b286c2a32b3e0437f5193885604228c8c70922f5463e34886fca31b15dc305518b86a612fc8c4c5ab0dcd461e0dd82e8a30b109c23751838c860baa8c0c1d505fd45fe2f28fcea2fb0ec40a38472a2f717447f54fcf9f9e1bfa8bcc2b503aa1e748bbc7ab04f145d637e91739f0605ea8b8d00b0d0d45be39484fa90e721cc16b516d90fe21bc7e9516b884e112a8b4c4bb0c961b928b3c64b1f3d459639a8880a2c71f1444251618d3a1bf28afc6930df9457615a87bca2b704540b751599f8e1bf28abc53f0395455609491538d1a0c4a887c535039540763ac8778892b017c1df8559012640741d6403f887212547f0803f0fbe443a7eec439007e3f741cc51518a6a453e02381cca29b14cc2cc514b8ab2078202bc057012545263d5879c852301e414851478f7a1e7c12a5145809a07328a1c2210b3145063e58378a26f150489b513f8c720b1a89ec0510a7e0b940e7513b850a0aaa865c02f00b6432a89cc383055d015e02b8000a26f01547ff47838f0606da864c275219111260298448a26b14c43658594a26714b41cb513188160faa897c12305d544b62af8598a2570af418947838f06045a894c8610e7d449e050827501a9449612280baa24715b40fc5121805e03a488fc05b212a407404747478e3e1d1c05d511d8a7e073a87dd0fb1061446e15e83690625446624f8470a22f048c7c85115827a0422889c535039944462139078a21f10e41cc510d88b60eec1d6508b8ab6422a885c541039d44263a58726a20f189c2cc5105843201cc85451038a820732880c25f039943fe7ed845b0e571cac3f550fd89be11b287dc781036d43ae03a809c8f071d743c150e980de0272871c57f10623fa41cb50c98a9a08140f050c180be081486350ab957a2b0c853c4791569417e1f48f75893e1002148c29110c500ee7ba803aa0030dac189463d886218f40844e759cea404a7edc06b21553f1633085189de70e0c0c74eef8f461e72776c2bd05cd3b6e2b581f89d730b1481a4eb7847e146275ac4a7080d3ace25584029d63138c0c34ead9faa15f2746c55b0a5e18342cb4e898a62406273acfe10fd539c63b48f709cdf0d14455c3791ef61bfa402c8050fad1d9617d845d0ec92186808902e8c0b1474302857e90a33f6c1ca458589860f9a01dc03b2019124e271836b030d06d60da80d481a739b4428886111563b7c770822501a6019c22d83a9154a10143f586131fc2167468586b90925034e455815b10a221840ae80d3008639bc76f8e891d5a40bc3f38fe90b0a14cc2988eb11d6e393e01f8474915722ac03980d3008643a2249c413092522ae430885101a6056c0ae8e6d1dc210147578edf1d163b8c76c902f0ab2116c07c87e7154a04cc7f480cd0fae311476e85f507ca342c3028ee490c301d473f83b5062e2144069804302b6393c04e88ab10c239c4271840690c305c44304e7194563b845998413166a3986153818e9157137420348619d5e0c5420384dd115603348008c2702623112428cee110c239844284e6f843a43aa735c55d0d8e42ca428cee110a214cc2c24e619dc201d475f83cf1dc539761618108836b1d4439340d381a6056c7708861036a39bc7308e4f1ce2116c0ae8e5d087233fc43ec4c707d106d60da8d9d01a621541f441b59dc2056c069887d02ba2154434844d1d7206d2726c21900e6219a0dac861036a393422d8aa49c9b05747768e8d08722a8a0dace4d1d6a3acc758854b00ce00ec0da900c90fb3b84069886102b601d418b83b502ba0c5475780631cd63bcc76d82fb10f939ae76e8e8b1dd23b641c2852105f61174853486190c201d475f8eee81a7034c7364e4f9cc201d418b83b51cea39ac17d845d062a32ca069c0d30a6636742c2487d88ba32ca2c2c8290809034e7e2902101a5160e2c284f50b05034e7e2887d0092056c7708edf20be074c039809d1c9e2a94553845b00ce3ad406983aaa0bf39440758aa5154e417c22d8eaca0bf40bc22d80d38fd21d440338e4d0142116482f80d2a12301cc874507781421c8a835c53907d911262248f9c9f8b01d473f840709c60ed418b887d02b63b844558eb981d63942455c31511562a9454381310d3a3ae26cec0751d7d21f66ce80750132012443e85331ffe131c202855b0b3218341f64e8f82ba113a6ced0bb10fb3b8443e807510a121f6024887d0139366e6cd8d9d096139ce178800e9ca70da47e2487d9dc221447398ee11ca6056c84283170a8a21f2729c0eb1ca521f610c81ff02ba) (q (ReplayFast.packedGroup 6 0x4a9e25f91f8a54b0af4951c14106254a867d784bf1f9647e294fc1f106214a76198826aa537042c7d352998346094a94bc6a30d4e1462924c2b305d517ce2f9862aa47b1e9c3e550238bda17c428c5001857a40022f9c5630bda14622f7c5ef0be61462756c4cb2045210e1dc88428fb70f5475643c58a9a48f2033c0670fb500ee1e2803a900b0f2440250df8a8e437a899d2492265152628f8548a23f14ac88f51f1885e47c2903c4cb240d461e1ad9186a1830f54860510d80d64432864c05f21910aee0cc82ba846b065c11a4729832e1ca2390c1970e411e660cb879887af0e241eb47bf87121efa3e0c3890f814a5626c86fca50f1374943526989ba49a2937c35d24dd49b61a9926ca4d7130c935529380ea42a28a5c06d229546a625d91a8a29b157c8a650838796420a413c561104d40ae35f902aa4ff138c93f5249871e4922881c055220545461119150a09f015482750238db20f648118feaa5233e147c084d90dfa05e4346812908e147168e2824ea51f21e439d8e62a3070d4c25f876910de05ac8c18f9ea51b0d74091867d05d54a2e0f39044a2c313548b052898d461a9c90d52878832101a942c4c324c54a0e1a18372a50312f48fc527f86da03940c3527d8ad21194842527b8cee113a835d06b07d149e628c86db05823ea2249c153092549a62619268a4ef3e0437d82f70f7940760bd901d01e9214e050803710a549d673286fca4e7127c25391998cee4662938c14106d60c3a937c6710de549b625f816ca4d710641f65269883213ca933c16d24cb1dc443c86e6a4c71074279526180f240fa92ad255080d497e25c84e6a4bb176c37b525b8e7a05ea92cc5d324af106c1f652558d6a01ec20043e187c212c2421c0350a42152c04988430e821cfc7f49011073211f41d652538066148c4214ead8a42420c3608eaca1bf147486f52378ad607ea91acd9d09be14cc1d18393898e0e4a899c53301023ffc75f9123898e44422a4c5490d76160288fc2d1036d435e33786f4a0d301dc0aa4df1843641a26cacdc5009636523c6c0410f19376686b8df10786376286bc3b707763772818c15b08e13f8e02091329beb0104296900e9b3f0084818460d8c1a17ea3c6cfe9226509a67f186e684b7013413441cb9b8a096c6fa81cb076a36b20e5cdf503fe1e340288d9f0a5e09840e5861d21ae141c2ee86710b39435e30e92369beb07fc8344de180a21e326e4c0550f19367e1da81ff064e0ccc6d682eb04c2443a12dc25b1b8935e603c923484b70ed412d8d6d9b3e353212dc3b51a9607fc3c6826100a20134008802d00aa219c6bc8621227635341da8d4b03fe35d46e4805b04b635b46f083cb014203a4047911f0e7e37d43a790d71ac9096e02d83d51afe359c6da87d701d2096a6bccd4b03fe00444338d789a97352c6a64dad9b5a35326cac165224535e62558d79080d351e6ca8d471ab910f6397843c9b5b369c1008d969b3f37041038d969b2b36546d682011b3d365610282071b29352e6e082051b4d351e6a582031a8d48d60b28161050a039a891c267018109a629d826903990ed60ad815d076a07fc891852f095602740378075105320a4204512383fe012430e90691b1235fc6da8da700d210e489692370b3a36e42ae86b9076e48846e850698c3a14bc2b08598876b48d402383b51b821d7e6cb82031b4d0ed60ff8dc11b1235fc0088e4d1b92151c0248db5005a41a41e487d920221d7c7ed8db922463f9c1da828505e611546ba8063214148d66e081ff02c605949298d970406369c0ce8073245e48d40155253808e1e32896c61d0a5e44b23c6c26123a105ce0b9878c8f0714ac1688782a4a3189c8a6524f87e60a4a8a1c5350c4e450a926c2a5031d492e8a683eea493058c0b2819d010200aa923c4ab02ca0584073828d0801491625281650182013c1f34d79850a01e44338d788123080404852439aca100a920c0af07d948fe26c817aa47b1474102857e9af312ac6b284009ad712fc1a986e69acb02048914d458f461f426a1cd451a8603a40758d589a87350c0768d6a9a8b35146b280ef1af148ee0b0818ea4730dc40c7500382c2400a429c853022d48de2978598892b116c24a5235871e12ac25284af02ba056c2268d7f08de36246da8db90872116c4ea5233871e1002918c1490d520c4a917c16302ca0e34024802aa45b1984320517589b245d2915c14902bd48a61df83cb1bb14846028921080af00bc02b43ad80c20eb2913c5a7204948961cf844ca13b058c0b2909c8fc314a43f047858e6613ea1cbc785072d488e1e68396903b13241ae881ca4431164395907ca43f12142438aaaa43b121c563521b8b7e172c28c521987220e3c237521789c21aa40a984708f9f1eec3e752158dba12c2909c4d109721f0a908c2e503a1483e1c683e6a41b17242de8518a41719a433d8518a413142427e8686a40f173c1f75205897247e2868d0d107cd480e25c91f924033f942734257811603da129c2570636094a8ffcf811f0a47540bd85df018610228fec4df081147ee20d8406a3f30d3c05b816ca3ef0d9c38e43c7878e0f147234f559ea638dc1e98f54a0c7418c17351f5868646fa0e8c53f03a147ce2c986d4a3e3137c09e8470a3df01ec84251ed8b9e0f9a8f5c68d062147a64248608a3cf0dd48f2cf7b0df9) (ReplayFast.packedGroup 6 0x34f47f780af083618ac20083eb0546423294cc0b706860d743b487a109964e3c94c53af8ce23f029d6c4cb0de94eae33a81c305d94ea6605822b016e0d141bc8f790f9a12f43b487a11a524e3c127867726c14e9e86993a58216048c0b584bd1a514e8e89b83eea37717e401580e323754b3e5ff84d7259d47d611f85a89a8b4a0c6a291f4a7433a1c9cfd1db1e0d4e762d586f6a737434c94053998e3a4e5e1ae925ca72b135c7c55393809e03020e0c1c105d94e460d182e8a71f042c091816b02ce12f405b8bf6a71b1e843b4835d180e4e1c05b84cb0cfa048c94c538b815e05b29c4cbd3250232f29c3cc07250234929c1cc09250208ac9c18d26a70b0d745da80b72502059c628810b0cfa4a6637c82ed0b564a629c1c7bd05664a329c0c71d24b94dfe334867b26f54df60f39270a6f7063c0b0814124e20dac19e83130ad608ec6cf81f8a6f30d749bbc5cf0ded4dd65d181d518c94dce25e816ca6e349b42e9933188364cc29b7cb6b019a2b629b6c4970df94dae34686d0a6d32bb49508b4ca6cf4d7c0c75353a542332299ed35317a526262028fe7052501960328989068e4cf415e837906d21f2c3e68f851f021da4980933b09b2455694a915502f14b5e27185f525ad4d9625083eea67b01944c4818f068e0de43e687690f963e0499b916126be4cf29b1d271031d4cd609182bf26694d860d182eca6b3030c8fd532d8f9a0de296bc0e523f51d4e0d092d681474b4c9ac818e80cb26249818989052a1b7c051871b1312063c1a3936102e20de43e6886f0fa21e543b4823706b6091413684bf265a49b437385a5015e02c42d5826b046a068c3a980e51d0e03a406b806504114d861b683790f963e045bb9161173203947eb535f828649fa051c9890bfa09b4051535d893e0fb297ad23b1f554bc69788c60931326241568989068e0de43e692e990de46b43b492e91f4d478e9798fd69313262497a91e2a6b7074c13b931581863ac28f1c34706f21f343b49339068e0de43e58f8525361f343b4933b068e0de43e58f81057a0dac938814103a60674189868d0ad61bf437d84cd09aa177c0c380c300f2478c0fc8bff0d564c5297ad2f513114d660b0836b02820c4c94b93578dba08ec19e52d386b6071c33a82e89c373e143d392d30f7926264c4834706f21f343b48e1b26714d5626f91faa6a730248ce8aec9c3726241a383790f9a1da43e58f851c364d4699d929b89b24b1a93bd27704f1386e70d8989068e0de43e68769266e4a6c1a383790f9a21bc8d687cb1f0245843b482ed254e2ffc0a1932f843e057a70dc2a91313063c4c48e1aa1eb04fc87a4e1b8bfa028e1a380a29313398c3e68769068e4a6c73187cd10de1da44c480c306b60d1c15191ad05d60cac2718eb1265a49b48fd841b02b609bc07580e9232e386a4c4c5fd068e2624051c379097e0d6c12287cd265a1da4437926d1f3e1b9c0518525265d26261a38e630f9a1da494d8e630fa21e543ac87cd10de1f2c7c0835b054646b498f82eb05da068419582bf03464d4c9a88cc5196a26245bb84d501161bfc07a85df08164d3e271934ea6a345845cc81d526a14d4e7eb814321d2057a9a8cd091732022c104534fa5e6101a9a6c5b3045609429a5c7ab04f94bde97b8c60a5d3042c9745349a1a63e9a9a3c15d05d94d161ad833d05ce071481953438cea163436b5341838e19d41765315868e398c3e587cd097e1e9c3b4886f230609dc0b586e50dce0c9408586430b5616a417681c326293ef67de8778a67f164c154533da54e2ffa99dd2a715d94ce69538bb4a66f4a9c5e953358272464a979c0e125e54cce09884d71f0f0dcc7c381788423022c2bd8210a66302bc802532f8b4a1ca441f85b8a65b1f343e5918326570acc3de5329863a09c417f532797c243169508cf281c7038c862532582c60afc7d45187a30e4c8e17393218c86042c06fc4bf06a64c6c0b540d981be036298fc1c5023e0bb298ec1a305cd4ae606692b8a6373f2c7cf53198f461db298bc7691f4d4c5650385190456256a989c61f04d517361ad85cd038e09aa97ac2bd068e4bd2988c379261f460c3e6530da3061dd2985c07d03f1478e731822b23c61f2a984c4bf1ef14c1e34082eaa60b440c1735303831e4c060a0927ea5ff3e1c1bc52fd85da440c22852fb8b52146297cc143031d4bde0668b4ca5eb0de43e6835b23054bce06d802aa5e34a845da52efa35a1b4a976c2bd23054bae114833ca5d33e8c17652e79a764a8460452cf97a62ffc9678aec866f0cc419283371d6d4b960ab82eca5c70cc419282e881b3036401552e1823200aa320c2c10c8110f621e8e4ea5bf0b0496ec2e905d64b6e02881cc940f24c449a85189407280c5038518a5b31e5c37352d7857e00aa96ac35b1f523f0c1608518a5a709dc17a8174a4cb0d4425f9265254d4b46057876924d94b3e0988178a48b129492283ec9d6f3f0c75b833ca59b013488952cb99c604a48368ceaa59308a4135484585820cf23fdc7fb10894b1e066817aa58b318c0668b4ea5870cf47e1823b0a314b0603981f4a57f02bc0d1826aa57b0c7413c4fad89763eb295dc0af24d94ae626b817aa56f0dac19e52b5847616a2880c04d22014ace15e9270a56304c426b8178a55f048c22852ad8f9a1da495352ab8d4617ba954c68d0da5)))) (q (q (ReplayFast.packedGroup 6 0xd6c9f981c504b226a44d693f0a7e74f844d489ad06b6057417383310ba64efc02193f09f2b3e5438053f182c2056c0ae8eb125e60afc9f7c109095a0cf29f6c7191e0d4fae189856b03f201e475852e983ea476c930c07d1d613826969929683fb1bf48c1887e83d70a840c791e904364f8415082a319e630ec4d681bb06b6058438d85e503fa0af40f581ed05ce4d5c08c85fb1c124d120fed3e10e364f8c65581fd24c21b5467a526198764fac67941fd83fa498475851e98542063c95993e105420a8c6798c3b03764f8c2f292e9010a089c2b891e8a5d30a84151871b27c233cc61d85e527da33d49f18e2f044a1b54974868d10fe1bea9f6d3e1054230ec65582a319e64f8c9f5d3a910fe4ba61a992e8a3d333641a992e9082247a29a5c0cd253617949a58778a7d3030c8ba53e3a7c233dc9f18b51052e0a949f38c64a68b0d6c19e9345023e40ca9f3d3df1a794f9603981faa76f4edc71753e3a7c2062467b41698ed205a29f0c37100c94f7e2f2929b1f0647529eed3570a324a5c0f68310a7b710ec37253d9886e3c729ebc4d5234d4f561b68fa8a7a71aa40a98312a763465c9d853d18466179c13c53cd90d211ba9e5c2b305cd4f168f08ff303ea01f423953b19fe6476c2024e179c2e080c7235399a5362d429c6c4c71f21077e3c881dea7131f347315375a6ea33329c2c3470dc94e0e10982928f5b17943d6531d95da4a6c5da52f58f960dea94ccc6325362d3a10ac7b71f024a549d882fe80cb4bd41a28065042a0de43e687690f963e049c1835d0db24e3c94c82bd06d20bac33886690cf61c7437b923b0b860cf4114931d1812281c8d781f117fe05248225299a5ea0d14032821509960de43e68769271e1f2c7c08f8527060d7436c93850ce24a6437c82eb17a617542e18333058245845038bff222217e41d7935f09be10249e780c3247d4e1697a8345042a01941bc87cd0ed21f2c7c093830e3a20749c493c522c202dc9b38bfea707132c1a2837927061f2c3e68f851f021da43d0938d057a4a349c2929b0bca4f3c37d915382820dac8a95383868a0de43e6938d06f21f343d087690f963e047c29385271e4a6c2f291a70df6125c26a868d1ef22f4c5ff8aed0d26050c9c1867105da1b4c8a8815e842b019497a8215068a0d7426593770b9e1be4381867d06f21f2c3e68f810ed24e641b482bd06ba0de43e687690f963e042e784cb0df219f49e5928b03ce050418893cf0d1a4a529e5c35d057a0de43e68769271e0b9c2e784cb0df219ec33e81cd009a4e8a9ccd389273247e46048693252a4b5c9e74215a5ea0d141bc806506ba132c2e786f90cfa4f2c9e682bd09961f343d087690f963e141ae938f270a0b9c94d93cf028249c410a815ea79f2bb49408b3ca79b0d742e784cb0df219f49bb8703068a0de43e687a10ed21f2c7c09399270a3de49c18bf709122fb29e5d2f505514f2604580b717d94bd697a93af00c94f1e2e8870324dd4d662ef9358a78b05b49ccc4bd1a4e125c25e86fd0d2632f2920c41b24814bd697a939900c94f069798186a6ff1f349bdc76902d54db60ab927ea5eb0a64151806525ea4db415e835d0db24dfc7e0536d8246042c1bd87cb0f9a3e043b4834526f64db434986fd092e05aa9b6d36d19794dee693936d897a05aa97ac0650db24db497a806506ba4db415e82e703760bac33d86690db24dea9c0d08925354db69b6806506ba0a649c0536d80ca4db41519398a7531a4c8e153a7a6521bea9b6d3a900ca0dec3e68769055e4db41a2816d097a3f0433e8cbca6db0dec3e687690f963e049d38c630d260d149b653a786f61f343b487cb0f6e3e041ae834527824e9c17382ed056619f48c0869326e6349a9d3c5d104be4e9a9e0cba10d264db69b6816ca7632c040ea8ad8a753019415780af0ba24efc9d3c4cb1f8219f49d1406580ca4c0c9d351319746302c17681a32206094c2d586d722263454026913104ad4e9e9d38064814719dc97e406580ca4ec405193a918c94ee633b93b382460bb29c5d2811a514c7605b87cb0f9a1ef43b487a105664e3c98e824e81474ec40328a11141a0d6c051938b274f01941a28ccd06f21f2c7c0916126ce34d29c5c35b276201945088a0d2716028e15e80a2a71701946328345274e4e2c5a892ff25354e9e1a293a6a7170d141bc8065199a4e2c63293b1068a284450687cb0f9a3e043b493b31a7a469c2f29161092e1bec69a816d0d1a050c05793b923e2057c04d809925e600ac81980aca7670d143e687690fa21e5466693c102da12f4694867705464ecc9e1cd1501162e8a9e0c2a327714efe1ad929d05cd4ef6042815ea77333349ba93b927424eee0748e2ea77333349ba93b7a5823c1a9c5c06518ca4ec41a2871b06f21f2c3e687d11f0a3e043b48795253645849d28b511a6a4d040a185d302be02149d986770d8a34a482c8473097a12841d1938b07dd4ece17682a303462e8c9ba8208a76301941a28d3f2762302c1bc87cb0f9a3e043b491af23f24a0469a84971a521bf4213868d20b2063a9d8c71900ca34fc91d8345276231949d98ccd276b375c7d553b38d260ddc3e58f81235e4a5469a935f16a14ec669f834506f21f2c3e68f851f021da494d91af16a234d4270814327621a34349900119994ec612286fd0df6125c2ef85e502da) (ReplayFast.packedGroup 6 0x39ac283824323c6352c6bb833c900b1c4440281f907ee1a9c36a48058d720c443638e831cbe201473e4e4ba84616aca014e0d83aa39da01dc1330a7e0734023804d002600440739103034607d415585fd272e16ac310861d280639ec9b98e0d03b607547418e4b1cfa00ec740540398ca2ed499c80b70eda1e8c1295397a8460aaa9b9cccd266e4e0458d52e99f0a4a6a70dce1b0ecd39ee0668b5126762bb41a98e498eda02dc11587a3049d38367248e7b01de3832704cb7715b24dbc70445f3a05e3caa0bac56b0d9d04ce0ba835b24ba4e5c2f9813305461c7284ed42f031d3ea61a293729d773f9c204443d8c5e10f2361c43b0d8507ce05685f9005607cc14942df8346500a099d39702ea1b64032942d02660af40c7816124e23ea484e413382ea4e5c032942d16fe04cc9cb8065053205d40c78fc102ea1b640b08fa905824e5c679867119ea15dc67a8cab0e3a1a4c7a494111e7104ce9cb806502ea50b44d489ad06b60abc2e8818f247604cc98f86f30c2a021ca1282bf269d04ce9cb806502ea19f4671867b0cd20abc9e3942d031e48eca12833105be05c46558b7f19ea30ec0ea89a9135a1a4c974942b1e0a3a4478094150d6615a42ae810f0bd211540a18ef91dfa3aec2bd8132a84b4e5c0328175135226b436c9425023e0464a17c15727e950b60c7836b06da0abc2e8835b031e06040c2942d0de618540438406a85b0abc9e3866919ea2dfc6558c3b03aa0abc0c78181030a1a4c8fd942ba32e3f24782542989c63ed28d9c145236550961ad833d04b20b9aa0ec5670bf54e5e1c19396a7db4d5c2fd5397a72e05d29f1c5610b2d47f68fe8b6aa0bb136415e831128261a34094905ca5671c2c9bb45f3a75e05d60ba85f306ca0db40c752379fce057c2398073246d461e2ef91d48be705d419593e306b617cc0dd91868be74acc15785f302ea50741b58181030a465c8fd5313821647a61a98fa68be747a49f092b3187605d41578b7f283a0dac0c08185195607549f685d302ea0cac969835b0be64c7c17482eb04be048ca1245f382ea0cac969832d0cca4c4c2f994278c52508630a8406a62719dc1ad826b038a50922f9c175065a4f844d689a906564b4ca1093e3015e49b43b687590be6102c98980f68be717cc36a54259ffe508e20d83eaa843184c2c39414a83f1b14175541da566063aa0cc42d0d42199432054158b824bea393c7990e4d4ed67048ad8a5670df40ba50e18952061a0bad415031e0584a0a817521c20a6438d93b5052a3f9c142828709c6102293cc4d920b7416c8ea50e1a82a063ca0c941d256650549f08cab02c205d414a829924f233d43498dd71e9243842b182c10d6149e6a0a93e102ea26a44d6816124fe17dc2fc8157268249e2a0ec175046e506e0728292a83350540ba941785321c6aa0ac29702e9504e15e830ea4cf0d4c25f9266a81b4c6c936540190f21ba2951c86d1f02458284ed09d057a07e42b592a2a7eb4bcc75853efa2c233aa930c49f081147f69ef8b9ea3c71a349b7917515b1427603c92609c3b1a041744e1790de3e7a704cba11adb1a4c8ba41fd9c2e38720f5c4df080105d69f181eb23c60a940ba819d03fa0af48fe93ef07064274189856b03f2008403c8073057a0d6c6b68e090b2e071c29882e89c1335b415e835b1c121b1c9ab93f505d135b615e835b1ada4d5c7048e8725ee4b149fcc5771e71382615e8e089adb35b49fac25f1ac73a1c6b180e91add42768f1838303d605d40fe82bd00fa07e41ad815705ce071412c909d27e7375c19e53458ad601e40fc51fd854a2dac5cf93f5054a2e7c0e9835b057a17948c1887f0f52469c13e84d50186124c5cc41fd83d605d46b291e3054a465c8f091db03fa50347b6cf6d23fa4fea7b6ce8727f24bdc06691fd0bca2d1434e8f6c83fb05d40f592e882eb478c9f181fd02ea4fcc1c19344a7774eec72d5345857a0c3c188835b028a04ec0a4815705d60b9c31a81c50d5e142c84e8dd726894fce15e83110d524b4c346830f06b6056c0ab82eb05ce1b1c0cd8d4b26ae4fcc94b417583fa0af4187812927de07ac9f1835b26de2b649868174a7fb075478341fda8024ff49f791e3054a4f8ca06940906b607f2a01c10b05cd07f6a018c6118c62c0434984d90aee07f47a48f39058250462ae86b0a3570d4c7d387712355503e037809d0026039aa06c38323c5502e20885750c1150269fc8c2ca80f10cc25853fda7de478c15281eb27c60e0ca0082c927fa500c4aa8959185a2c04783835303ae3b3417d82f5025645d410a876710da49b47cf8fa70876214a9fec1291e0e4ff458084d902f21dd43bd886f110a46b4a02d36b2529500e9fe8f06a803478c0f593ef27ff0a949fb53fd83aa4fe29fdcc2d18b22c0426bc4d722c204c482d53f999924f7c58d53f796d62e7c9fad3df15b14fce4f884d503f94fc648b8913252d4fbe0c491e2a7d70b6c19e53c18c861b4a8f1c18f03d6478c15e814127d649c28f1c1eb25d24f840f58b7f187632ac15793f127c24f8c0ea8161135226b41ad91e3038a09649e086290c2a4d3c15f811902724fba9e0ce1d2627022c66c51e39e0e138c4d489ad06b6478c173811902ae047c9e051e3935226b41ad8331057e4c4c057926d0ece1dc47c0887922c246b4675931f23c54fc69f081eb055e)) (q (ReplayFast.packedGroup 6 0x4e5e43c93970e760de4655539b9ef645829cbc86d10f23e0439d916106f233aa8a2c17f228a0b9a9c8c64327214ade17b8276a2ab13647c28f8122a946ae30a925482ff0b9c29f82ea820b05fc08242bb857613ea704c41b080e17b47045055a0aa1ba2735c2bd256d1eb606687ad253506de174853b25b900ee0db835d00764e5c9cd834f016e08ac8d5932b1cd54e6e9f0939aa823132ca085397a7c24e5aa08c5cf0df14bae9758e6aa7c30e0c9f054019f024a529f3c4cb0df14f860db835d00764eb298cd31904a94f460e983109fa314ec7e852778f4e49da0e0c11f03814f2e0a99412836f4f840db53c98b56076e20d900483b3076c0ec91b0a3570d3c3b3879f02ce46ac1274e6b869e0ba417581a3021639aa9d3cf810f6e4e9c3de5399816e4d86115824ea5f74f5c8918bfea5e31a3437d4e6b9cd6059a8d5c10b26c144c61f6909d87ce39f6027904a836f00ec09981b719ee30ec5f08351254e02dc11587670eda1e8c12781a305da047c08c932b05d20c844d489ad2139392e8918bf69c37042c09191ab17ed06de09981b70efe062497d477fa5e231920dbc3550efe06dc0c4803b1c3608ac72582b31cdb08ac1a787bd0f361d9c3ba92a72731392e05b834f02660ba417581a31cd64e3a70dc1331c360af473641b78e221dfc1aa803b026606240db8e4b03420acc19882c1054e39f411580b7069e04cc3de87670f3e4a9c9d291309cfb24d436b858d1cf91dfe1aa803b0266319499c87670ee23e0443c877f18c6459c628812305d60af4616919d03122c023bfc71118ca04cc99c87671f0a0d5401d81891602352c26c80c302f2106c0db82bd185a04c462c90e50c261b5a0dbc2e905d6047c36b8593222500ee01d877f036e4e6c05b834f0cfa19c41ae80651876338c940876d0f4646fc2d5871d0ded4e5e0328c3a836f1dfc33e803b02664e5c9cd80b7069e19ec334867d059201944d689a919c64a040db80c3019a2c9c2718f82a73704cc0328be0a72f30ec5da8c5127030d149cd477f80764e02293c6b50022412a0dbc22b0ece1db43b487a70f7a1d643d187cd04f609dc0cc80f104aa093c2f485e700be08042938033036e1dfc3c481e305720dcc4d58822a7174a9c9c553879f4a3e7a9c0c6430266019467b8e8317c14cfe99f862a9f2f17947cb91a6a6d3131c1f35353892e1bfa9a8c4e323f547ae2708153030d3e0e81191fa8077062401d8f8326a208ac33e867106aa04cc9599369057a0d8c9a993cf169a1d9c2f28f810f4e09e437d81d323d54da69a98b4f279e2d3458d87671f024ea29a9d2e90ece4f7c9c353519f0619f43388c5125021d9c7c08f8518c62c0426c817902524a543468693185a42fe15e90be9f0704cc5768bb51f060d54959533d8ad61ac201dc1890075215639c88848077190c099803b25f6215299dc75501e64c6e2088d14a61b190c74152fb8266478c87dd0fb080a032a8f1d3e716a143ee5768f83a7be301a741d31b254d00ee153803a9d0321b48d64e6da63a3e0c99e4e6ba632093a70dc13318164c3498e4e0da6a62f4a42acc65176a318499c84bf06a616cc121c771280100ee099803b0555032e9b48b508077062401d40c798ca4c6c99c403b80760d5406382bd06c60b9c0658157057a504c9a28312819704cc3218243018e0d8c42a80cb0c1f2e8c5b08ad9080b4e0495340cb8c86090c063836310aa383401d8355057a0b9c3218855057a04cc0ab9413062606746b2856b1c96032c20285ed103e183a706c1330c8603345a8931b267521560998c6516024ce425f835309b21d9c3b88f8510f205e437481290b56504c20d83ed1aca2152065c40b0195183e30783ea819703cc9e480f4818f04cc06380c31a96476c1c1937301864ff406542b78a6e14c431541a7816e302a063c03b06aa031c1c18e86818f04cc0d380cd16a22bb499d8e6b018d069e0998c65185a2c0499c84d90ece031c7c0867722be4b12065cba316c22b641a8822b1c364a9a063c13326de0adc73d9373019a032c06381a6856f255c4ad8b01018a0ada121c189026600ec1aa837d04860af4173811f0182006c0ab94131db60c4a704c41b080e17c428c921b0a7a0f9a121c3550076090c09980af1a964dcc72580f301e23a0400980190022005c08f80e703ea0b9c7068331058239b47044e81815e04cc6a593731c9603c4079904b0182006c0128027015207d47068e090cca39b616486b90cea39b40198e7d1d0639dc103854d0a460f4c87d85809cfb18742c3861325f5392e3aa8f8527321d5c3b487551f0a4d42121c1330186106c72580c10032005c08f82e70566090c0668b5115da4cec1a9822b0edd392e20d80c302660094013809f1c9603345a88aed056e4cec735c35304561d9c3de81232795392e01380250485352e6328b0126722016844923e856f04cc9b7841b048639ec9b980cd0196069e0c981d516a22bb447b93cf06a608ac0d381a90ece1ef43d382b705724f4413c87310bd213ea121c13318ca30b4580933909b21d9c7c28f8102f246740988c6318b219d4332902321c900ee0c48133055600ec29f8133039a004c00880e705ca011c026837d05ba440c0d183551c9639ec4028d4b03f2142428386810486397c19e84af094a113272fc4ad094611326a5c13328260c440a486350d5e) (q (ReplayFast.packedGroup 6 0x392e25f9373056a135c6ea8dd710e6386c08a8e4aa6e700ec64e8c99178602dc2d982429cdb08548bc8e6d055145e601d8b7316c22dac5d18b77056a08ac8a4c3510ede4a9a736c1891cd939260d28e489cdb085401d917922924afc15a9373181639b46325373856a190c9fe834d176a4ce40d2934ba3a61daa95fc03b193a30745878405178545e69b98c2c842b08540c792bf22f14b961a6865ea57f00ec1b6823702c2375c19e913f0207040c93f5179842a190c01d82af22f22dcc5bf8ba316ee0d341b982b50f961f343de87690f6608a493682d50ba64afa8bcc03b042a452432192e500763f641a6917920294bae9368fa7015e04540ed8ce2a5cb4dd47835179a7fa197c6555149a3c207dc2b0850909fa1b5434150158cbe30ea7eccc771edb0d1c32fd38706e5085614b8189042913de7ec82d6842b0a9410a93f704520a94321803b0266502427b81d50cbe2c3c5a6834d0bca45e232fc0cd21c209dc1a682b5229113de60e834d056a40547cf421586fa0a9427b865f04d64fdc2d581cb007604cca048f6d03ea4ff410a50e180764f7c64c42158c8630746eb82b51f3e0cf4783886d227e040c76682fb04293db601d801d227e4fca32dc65b03aa4e7a6b1c6730a31197e0578643281a04ca32dd40927fa3fcc8f091971ed913de01d825f223a011c00980150022039c89f8dd71ac60cf2121c4bf06a6090c936413398ca4dd45a8934b1a7902561c8838d08950196a0087ca809b197c27b865a80770254026835d0db200ec099818f02c20db40328fc317c226b405b937926fa32ac87092e5279e070497582bf01b23f5c675871d026601945f0834f016e01341ae916110fe1da43d0938f25020bb467181a31d7a16ac12953cf809a19c438e52e5812a019401d818f26f204cc5f080b7135a0db4026835d0db205847e1881d19c64a043b687a3279e1bd40e086f325d6127c2d582bf04a603640d192e5030d4f3e032804d103a338c01d867119ea4d7c23e8ceaa6f304cc04a82b121c302540c7804d06ba00ec9bc82bd21c14de6032813317c2013401d8cab26f2187c1068ce325021d9c7c0916126be33aa9bcd37900994f0e02982e6a0bb0bac02882e8812b00ec14d8094940f009c00c80c086173ffc7ef4095826600ec026835d06ca025415e818920ba06dc334867b0b860c2c05b8a06861700ec1b2804d06ba04cc15e81b70dd61b641858e5aa28b13640bc505d809a0d746cac3830ded281e5768a0703e24172185c2bd228a047c0ab80c1208a0c4c0b2823d061502561c18094841b0d7433e84c90df10256026835d03124f0c26586f50c861bdc36f8133284602dc026818927860d7404a86f71cb600ec1ef825b1e663bac0768e87041a4ed204ad3c3031201341ae86df0266132c37b86f50c86508c05b80951cb526260ae931a812b04cc0c4804d103a4f3c061835d0dee132c37a86690b56175401d83650db20f7c04a81a1066236544c4801928794f3e07887550eae3e143b4923f279d365682580c11312009ca1e4095a28a02546ca833ca8473fbc5768bd316c2302426c857722c94f0e02693a586ba19c438393aca717131c1f7531b839a011c17352dd9f024672967d2a1173d46b603e82929d773aec1494e1b9a6228469508bfe811317d48fd404d9c36508c0c48e1b2846386c5a881331c36302c1a7803b05360e0c0448355142228341b482bd20ba45541428767274a0b9c0bf81cd008e46b40268d629c37386c01d9301011143860b08369028249c414290e10505386e70d818ea35b0af41b4908703e209fc42285189c3700ec14d829f070602241aa8133019646b409992e700760da415e8e1b22aa512a8d6c2bd026646b4321803b06d20af48aa886d1f3d46b696e82e90a6a1b5a862c46b0811083610082851e0d0226044806519ee04cc5f0803b2886063c044c08900760a7c14d820c8f2714d429882ec841b4f0c10692a1173e022c688420d82662d840458bec811304cc044806517c233dc862803b25ae063c044c089031200ec14d829f070604cc1068ccd174634fc5a88d3d0aee136471791651e720574321915105d9083609982c91c1a032c973869309b246748ba887f110a3e04064876910de1dec0bc812b289624cc49783531f4e49b48b38852811300ec14d829f0266022460581a71a7a4e2c3b68759263603da044c13300760a7c706818901960a6c1b2838306aa1364106944b1f0a3e040bc92951c5e1a3417d86d51e0e01cc044420d89b204cc7068b61180e2fb42bc8411203a030c1068f851f024b3c0bc92951c5e04a417d815d246e3c1a106c353007604cc3b38793108e21b49c78609235a0bac17685df0662068c14981d30419512e3b392a6a79b137c9e654498a6e17720bac58702e9511e11e80aca2e7475426c9172839b0b9c0bf81cca88b14ec2ee5443a5424b5c67954418d3a1c02a1fc8550dfd421e36e9086a87b17dc2fc8518a8770cd489154398a0e17729c5c34f02664e2c9d280a29d033e048ea414b82a2052c0154e1b857a2bb470d91551d020baaa1bc5610da54df615e937c85f3136494a82f902f1211636d8844a86b2d847418ba2a76b4ed45bb54338ed247e2a18c6350b3e1a02a17c42f09613dee7bd9282a85b04a4a15c1d3061d509629d82e8a847019467b53d386d64f4a9f0c41b0805) (ReplayFast.packedGroup 6 0x31e063813281a716ac1f540c7a57e0d4c25f80d3018e352c604931d0ee63f4a069d2bf06a6034c6a58353126224d49c3926d271e02bc5fb84c724ae4a2430e86d49a97392495340d3a57e0d4c01d93391a962c045da8fd90ece1db43b584d90186069405b85ab1f0a3e043d187b502f2093c20d812904520c749229243066a034c16c86432809034e20d810b022a3144263912302be495c34580d2a4870cf418784a92485031e631864d018d4e6632186d0a70f1d9c3b68f850f464c74777c1a52731196e0a4832789be41b2132c5d303b504ce01d813306460c8419f832706523bbc5b98ba30cb62dfc1b0826304ca0dcc3e68769271e2e4c9f98299270d4fce2639257055d4df6324865503b13bbe099833f1dde196c0c7937d199a33dc1b987cb1f024e5e8b0935f1a694df6099803b0cb60d84777833f26fa31bc655829904ba0dec3e6876910de3e9c7cf82d10e363baa9bec1331dde196c0c7803b06c20a649be93878e3600ec1b0825d031e0cfc77593871f4e0b447cf935f272d4e1e3b88879270e3e7a9bec03b26f94bbe023815ea5970bf417f81290d1a1a7467584e120b241b436886d50c6e14c43445237884e131c7d38fb11f3d3bbe0998329064e0cfc19083230076196c1b08eef193a33dc1b987cd0ed20abc1318265271e076c694501589c641b2777c1330076196c1b0818f067e3bbc157808704ca09743129237202a32ac1b987cd0ed221bc7d38f9f05a23b8477183cf1969405615a92eb0e32405496583730f961f343db886f23021a349775237807648dc63752ad8b4a1c9a80acc3b18a240541b986430f961f347c0876922c23e9c62c84c702163e42777c1330076196c1b0833f04ba3bbc9568cab276f0dcc3e6876910de4e867d38eeb273f0b447cf53178ce61b5a956c133067e196c190803b06c23bbc12e8329064e0c8c1318e5b1dd64c5c0ea92aca62f4e8407493b6a55b30ec80a837305a24c5c3e64eef807631bc60e81d51ddd196e1c08133807604cc32d8b7317462ddc1a682b5097e0e0c5bf837325d61f2c3e68b930f7a1da44378229254e49b43738b61015e4ab29c7c34b097a04540b552ad8b564e7a32dd2ad031e196c0999417279d4bae25f81152379443e3268e828cb704cc01d92ad031e058432d8c9d199a4dd467b82b5068a0ddc3e58f810f6e0bfc34682af0c4a185438c91610f7a34d411484e323f647c49e281810da644fc6d4833c8cb700ec956818f02660abc15480870c3e196c6378cab069a0ddc3e587cd0ed221bc7d3926d23523e7c16780af197a1ef49c58229221d196e15786250c3e0aa491b834d056a196c96583770f961f343db886f23021a349778718a59707541a684e325d60ad41a687670ee23e043db93a710f2458417e868d23524b2a91bc2af0c4a00ec63b8c1d068e0ddc0ea87cb0f9a3e043b48fa70216458464a8143246e3bec77e83cf19054ab61c18132a2f34a443b350e1807630748708b0e84af12fc10ad16d233904ce0998ba304ae45e45bf821510ca4ab45b0421582662ddc5d1825722f208549c75179853e0a5c9678b6084af04cc01d8b7316ee0ad45d1834d22f2095c5bf83730f961f343de876904523e9c9368115015e2e4c15785d3273f4e2c887c26b073e0e740e74257826645e40c493fe82670854099910f031e4e7c67b834506e61f443ac93f3034e345412b841125ae34f29f9c03b193a4e1c7a3539fa21e063c099939f279f4b5c158539f8076443c0c78133042a4e3c7a3938718dd4e3e0c7803b1e8e4df49c3c0e524fe3a1c0ad81571c5e3a9c07482d11cb6097c775537d98ee0d1c1b987cb1f024dce9af91611929443e099803b052e443c9a5cc9d1816069c0d293379cb61a2c77552598aba1ada887c133052e0a7c10a818903ee0d3401d80cb1e8e193497386d10dae1a3488792951dd621fc25f82d126f507de01d8bc325423262099c215007604cc0fb8c9d18ca333467b82b5068a0dcc3e587b723021a3434986d11a7d07de01d813303ee31bc655834d06e61f343b493371f4e49b408a80af197a131c92c82ae83ef04cc0fb82a89fb300ec7ec8c1c83ef04cc157865b03aa00ec0fb8f06a58b0b4474841f783ee07d42b084fd0022073c77593b72217081c79c4eef807631dc1a383730f9a4e849db876901d249b232dc03b183a30ec15a834d06e61f2c3e687bd0ed208a47d3926d0ba60454057826b18a24e2c0bac055221504ce01d8175193a319466682b5069604cc1528c0b034e06941158eef049d04ce0c4813282eb00ec32d817518de2f4c6169337069a39220bac65b042a06240ba51c38ed61ed4169417585564afc7a3864d238607549d081751e0d470e326803b176a318c0d286d7221e3baa7eccbb5034a500a32dc65b054a0624a044e6da3863322725c08b2039196e72581891cda0a9432b865b18a2375c9fd8dd5224505d6962817503ed39b60c4803b183a075458780cd2741392e7a382158c860854a1a82150c8600ec7258c6f17a6333499b834d034a02dc3b6876b0f461ed48e24e4b807608548ab8e6d0c86392c7ec8c9d181633dc15a81a506923ede1b98fb705a93f663218fd9069a0ad49a58f6d17c13f6601d8fd89c97190c14f93731c964de46054e4b8c860a7c0c48e4b01954de60d28eea9c974dcc1a682b51c964d2e0d2934b254d))))) (q (q (q (ReplayFast.packedGroup 6 0x1f2c26593df180e3fbc407870b22dd203e8ee916e8597078c165818e8d1f175433686f08c9f132c37b86f50b8617547e242cb834e0d6495981e300760b2c5878c99183a08ac3d646458d1e203c43f929485973e0c630895912aa078c58080b7069e069c1ac92cf018a032494c928123f2059c62884b3021a0444391878b0706256a0d8c5e10bc619148e281b109f60b2c347929510222202322c6450c9e13ea408d1c5102206c427d52e789b23e147c08179235e4a54349813492b72c04064895b12ae2dac36c86f70dea170c785854503c23754783911103da4fea94ccb01069e0d643b3876b1f0a3e043da929923aa2c0463092cf019203149735299960213640bc81290e0e4a5494c868d0d221a4c62c940909be0d8c189906d0566314408a865105ad4b9e26585e30bc21dac3da876d0f461d9c7c08f85160225644aa80b7069e1bdc37a85ab0c860954129831d03620b5c08a873118a213ec33792990d1e4a52967c0b709b205ec3bc875901e61044623528b8abe14627c1c22b03c6183c3d4877510fe0d3c94d8b4d0bca09e40e98f8323f2125c8d34f838ece1ef415982b516360d8c978831083c7069c0c481e325162f8401d8bc306960de401d8bc3126224d436c87cd0ed24e3c2658bf70b9e05847c1528b83c62ed40c48be102c2069c36c8c0700762f0c1a583790f961f347c0876925f64e3c5fb524386f21f2c3e68f810ed247f68d3849702d944c626585cf24ad3a2626585cf2261351620585ab267d078e7448189034e078c5b58c3b0db200ec60e80b7069e4a0c3e587cd0fa21edc3b4860f0eb24a040b3831d18a2042c6a28c2d23fa057c0b08085013203c407b80c30816138c89184031cfe47ea8fec12902860c0434e8c589a8b0dac8fe41e39d1206240d381e30076351463b51478cde1bc26a2c03b12de25cc05b81610db24a0c6a287cd0b561da42659281191a3e0e271841b24ae0f9c258839f073a10a48258f8283c7078c115879d8c1e09ee3e6928283c706241158e890bfa05840d386df04f6078c655427b8c1e21fc1a786d9056a0c7c39c928119c6448c9f741e38456183c3d48757016e0d3c179836b02823ac4061827b04ee03c42f485e703a6017c0f192710f160acc41c879d228e1e8c12781b10b6d452e021815e8c1f02dc30750fb8086012c0af4e8983120ab2706c7670ed23e043e6837919e617949eb92770f7a33ac65582b327a5183e1a787690f423a243cd41a78c1e383473081a69d13059c3bfc2cb049d069e706818f0efe38345a881a70c1e34f4744829b18c940de036903722953a260668e89267541be3218f908eff383491c8e0d0c1e398487d877f05364c9a706c60f031238340d38c0b20de33dc1a7803b193a490c66682b525061f2c3de822b053a3192921ccf7069e0de41b5834f0f9a1f443b4875902ce042c8fec14102be021498a80f0a0df383460581891a7a33dc94187cb0f9a3e043b491f9092e469c6329301272e3332706c1890c1e41bc70651e3845609dc3cd81d3056649c28a4c4e102a641b2837c353007641bc63b8bc321a64a9a837d06f23c61f341a9837b22de452496b8c3aa2930d4c115837322920ad4655506fa0de478e1a984bf0ed221bc953926d271e1b9c5fb80af27914626161928aa0df1f3414e906ea2df0de45f0506f86a60de45f08c3b254e1d9c3d3814106d608ac8a482b326b649c2706c1891c19386e14682ac9c1b07dc870906f1c1a04a40a182b51dde386a870c14120df49fc156503b8622074c13c4fd9816a04349be4eef8d3a40ec8b04731821a0444398460f9dde183c0c74eef974612fc5b091f90ed21f3401d8b730696062473dc37316fd183e0638ba31cf62d84307829f259d183e3078b6a9cf7062456c8297054a47f2063c1890706031a497c535039d032e16286632069031e06380cb052e00ec9a5480584fe41ba065ce7b018e04cc1b182970266032c1368eef100a0d4c25f826d0076301c5e18933125e45bc91f8fa724da4e3c3ba80af17ee21bc2638fd323c64b9a777c03b1dde02dc99b81a503ed3bbe062803b180e2f0c499892f1bae37547ec926d271e03a45fb8e2f2246056c70d8ecd08ba116c7a483171e55201640292a69d133e1491f4e7b853e031a688c3332875031e0c480c6969f17947a140c7818e3bbc0998363018e0e0c87082ab048a490c6888e7b27be2d3c2f2864d0aee3d0c7a38e891e7139ee68884bf069a392c73d8fa724da4e3c05793df168a2cf49eb84c710fe21bc8f14d11897e0d345a692f709b24a6c3ba876910de49b49c780af1a4a131c8c48d10a48712fc1a6895512b22c046308dd71baa45bc7d3926d271e02bc62892432246318c62c92bf9f7e3f1c8d75243898e13647258c5923c621b47c28f8102f2117437e51e3869a1b9c37285ab0c860b441f786d10dae3bac2a086a70b3145be3b38fd91f0a031491f4e4b8d5205242298d6508e534461f6840b1c9634427ecc4bf069a1d9c3b88f8122aa21e48ea82b30dce1b942f185e10f7a16c4324916e9ddf478c6324e7b8ece3e1494d8b4d0bca1d9c3b88f8110f2469c9eb86fb235213345a2868d167a05248364e498c021b9a063c03b054a031c64e8c6518160d2c0d28eef0f3e1e947c2873923f2125c0c48b511cf605ea063c381054a0e0c09983630312031a6a5c68d0da9) (ReplayFast.packedGroup 6 0x2dfc1a2803b16e62e8c25f8fc52076398c5c987cd0ed221bc93686e7098e02bc2d5843f24ae2e649eb8b9e83bf0d7c36c834103be30b4631869306e61f2c3e68f810ed21bf49c784cd24ba3f046288ba10e39077e1a086d906f2132c3e587cd0ed23e041a0938f03be46bc0d782d9197906be15a81ae85b3444466241df9996349c8b081de83c70b640c481e30f0a1c720f1c1a7206e078a4d3c6d90992109c1fe846e83c70b640c4803b03c630746318c3b18ca0fde1a287971f7d078e1fb803b068a0de43e587cd1f021da443781e3193a326c7cf8fa7235e459c321810b192a4e3464641e387ee0d141bc87cd0ed221bc0d3938f0546078c6938fbf1a51078e1fb834506f21f343e58f8110de05846eb89a71f7e448c0f149a79a764f5c0ef43f7807631dc67a8cf706963efc81d886d10ee338c7c08739235e3e9c675810b084e131c227844d208e416216cc189034e00ec1fb82d9183a30b461d834506ee1f2c3e68f810ed221bc8b0938f18b23144263843f18ca1ffe3378fc0887f3e9c7cf810b20dd0b661fb8189034e0b6421f87ff0e0626b4381835f0db2058401d834506f21f2c4d38c9918de179492191230bb6132c93b80af04524e8c13549a7868a0de43e687690f964e3c24dc34506be176c7e08ebd0c8632f4692849b056a490c0d187bd015e4b223ffc71b0f0b0a8c0d3443f834e40dc21f449b856a3eda247c769271d10fe16c83f7034e0a8c01d834506f21f2c3e68f8110de10fc64e8c991f3e1794321936b0df510fe1a283790f9a21bc3d987690f964e3c7c083450d7210fc15a9161274e1ef434681970462123c36a86d11016089410d86431c5e3c1c7cf82d700be283c398443f999a39b47cf868d27310b661fb8189034e00ec63b8cab1fb2435c3818cf30bca0d7c15a834b1356269c12285db1f823af43218ce3271e12f408a87670ed638347c087b50ffe08cc8d386fb05b2126c34d8697087e14b43c28df4a1af0a8c38d503ba71e3f2c8d44fd9a06e0a8c01d8cab19e617947ec9161234e1bec67584cd0d1a050c82c86d50da241b421685910d113f6667b803b18ee0ad41a589ab134e21fc440876910de1e6c3dd926d1f4e3e7c11882331fb24b2a4adcfbb271d0fde1b583f70db205840d3835f1f86062401d895b183a30ec1a283790f9a1da49c78d3318a1256e1fb836b0312069c01d903b0e06256c4d684e123d6054c3548453018641b40e990d719320d142f28379247a09f286bc34106f21f2c3e687a70ed209f42f2938f1a4926b601d89ad193232541a28f7d27ad26b61a083790f961f347c08769271e26b4868d0f31f8126b669293d71a39256e1b586d902c20d7c7e1803b18ee26b41a585db1f823af432186610cda338c9ee938f022a0acc19882c30ed61ed416c81a312b609aa81dc1a707ee40de1af925c9fdf05047584fc586a63df2180c0c3060121c635486d487ef06240d382a30e3600ec0a083f718ca30747e28c3a87ef05040c481a705460dac01d83f7193a31dc64c8e630bca1f2c7588f810f4e030c9eb827d192a074c22943f7828206240d382a30e360dac17986b91fde17947a18eb101c20ffc1fc8f2b1e6610444388f0707ee084c10c8f391dd6494c7174fef9a7a33cc7e2c34b1cc61f343b4886f1f4e3e7c08582d1265e3baa7d0c4c921ad3e0e18e82b3207513de08a84f69a67058436c84e3099612c47da8fc10bb610ac220895b1fbd2e862e9841b098e43424adc0bf017a052c9fa491785860c4a322c86d0ece0d2c7d382cf1f3d0c060e9827c83c734f49eb8d34835f1a4c9d341a7835e078c0d38301031e2f84980864517a524562e786f08c8b00ec5e1834b0db20dcc3e587cd0f6e1da49c78bf702c249fc891812917fe126634e8fa0860306bc24c8b60835f06bc180818e8c1f0e1c81b430186020d3c32283790f963e040f1803b0c1e4dcc637460f8c8a078c1b684e324fe03949af812903c6203c30743018c8a06bc01d8c7703c60db4271927f01ca04a49af880f06011a9e7c28f81247e475406186a69223092c3de47afa3a61eba408c38d140e481a347c4cb0d1d1e769cd83788c1f0d3c0d781e306021e7411482930bbe0de43e587cd1f021da49a991f8860332ac67582b50d3a135418087b90f76183c44082290d4e1c02407c287219a10223d8c66f0da119160d78645031d1a9e2ef82928c8b4c040f146398d4e193a2b9c69127d106be1c181ae89330a6c0f141dfa24634ca0d8c6350d6106be0d3835926ee078c0d38189053602dc56c8917122600ec5b9834f06b2132c37b86f50b8617540d7928123f2059c5c98499021a044433786671e1650f42a28ba115b22e7c1ac84cb0dea190c26c891100762dcc48a81b116ee4ed415a91cf22ca03140648645045e15cc8d841b18a8a2e7c4888b73122a09b417981f10c723d0c783879f0f62077c0d841af86b2132c37a86430dee16ac05b803b16e60d3c3b3876d0ed63e143d187b5247e095412980c501920c740d7880f05ad18e626c8f8502f204a491f80c31f020d6437b85d509961bd41b286d910222e848aa91af066618e45cc91230d0d204637b85d50b86132c37a89171226198432793f1287a07c4729480f9222245408a810d17261c8c337876125ce2e82165c5ab23b9078e16581a703c62bb45da803b17860d2c36f929b1f0a)) (q (ReplayFast.packedGroup 6 0x1d4e9da871109ca063c9da87030e224e5c1ad84e502c2138c07280e10836174c2009233097218941518d6526de4d6c00b84a30ea60f9a9dad397054a4e5c1ad84e50e32174420d84cb28224d2c1f6867b273f013c7ff5397a72e1c443128629051e138c072923305524ce49b7539ba26e0fa23fdc42f0ff54e5e2728e8907061c62744c41b1d114e1e0a49412a6fb14c429a82e8a6e714cc7ff50398d261a746774303a0720c0a9b7d2f125ed453e8a78481090e2cea8a7cb4108f22d22733c35d24161be23a9c18f01b64bdc3a9811925e2399c1748e250c86453a9adc18f03024bdc7e192f0a697132c1f3533b857e0cd41609406a673066c0ce8226a66f335c2458ceea65f4ac44d1514f9236468448551158a76453a3fdc2bf222910563fd8414a64f19ac81a42e5a2061134172844a8027004c00880e6a5870d6c961531d82464bda98ac10b1ee13dde7bb8378a5c3012c970530780ea4bee023809c9dc7011c8744e259c4a3b8c10182071c313b8e70a82051db138967718efd0402389297bc17d02bd4bc608f811925e54b9e1a2816ca28f451c677848719c14b3e0a1846ea5970d0c1a3893ca59312dc9c252bda43e2ad42458aa2a533142427e86809c3b066c0d08e1ca4bb01dc037815ea47b190c8d0520996ae121c5a151a1868e468270ec5170a0a38728d8d1b12387339c2428cdca363122c2438cd4a3133e1497a5147890211e4673463585d618d40bf9306a2130d0c1a38a5e9f7742249584fa7803a00440934d638cc6358a7c1c407096210a4a1e4bd39f764a0a345cf7d235d0c7e26491468597440c8e4868b07d508c625282cb039506b68ab8f4682670c7c0c480c714862b0453e81ad046204ca31cc11523864e3a099c0c7158229b45468133148506b60638a43158229f40d68231852e29640d2823125922b12118ca7d148629640d28bd2835b0d8c0638a3114862b0446188c7055629b412283570bca3e9c56281ad158615dc7a186391e7106b653684d90696290c46188c71c962ae47d08ab1022a4e3c3b3876b0ed246247c28f810f6a3e0c1188233247e05e438082d301a204b434c8695035a06ac8d84fa78bca0d2c8ea887f110a1da43bd926d1f4e48fc0508111021a02ec068910897a716cc5e951eb8ca213da8b7cfc70dcd0c7e0638189146213641508a59053629b41158ac10bca29f41a491eb151a0ad418f87c70f361dec44387a90e0245bc13c51eb85420a6c0638a7d031228c426c8a5914da08ac56085e506c6475443f8883110a3f643d5877b056609e4a168178a3131d9c3b48f830f7907be15a8fd8828b05140f7831483ef14fc34141df83ee077c64e41f78c9a07da013ccc5004e1462834d18920d146fe9dd8e86a313008c00e80e6804f367c01380e6a2b714f4344504f8bae19b43795019869612f48ad4e8d83aa4af48c04c8d8992112a5a7c13b231124d633b912e826707545a791971e0d031e49a818f026640dc0634133a47a04cc9808935247a0aba49ac0c7206e497231cce8d203214c437942558c8613da063d23d018e0dc415841a7a3921a2c827938a818f48f401d80c7034e31da0fbc64b1919069e01d8b7304aa07dc64e83590dee00ec64d939d03961b6426586f5034e32542418c8284ab00ec0fb8c9d17860d647d08c8d25021d9c7c28189161e13640bc812900762f0c1ac939d016e0d3c7d08c8d25021db43d191bf183a0d9436c8b7303960954114833d12de25cc31c9298834f14dc8f540c7926a48f4158923d2596301c06383590db2069c60485770076375479c84cb0dee17542cb855d0dea48247a491230d222ffa5e9cf3d23923baa49ad23d056248f4967925d06b23e8449a8bd30c864eb249ac3591f422fdc9c787671f0a24c449a82ab03122bb426c8179025218e2967d23d2597069c01d81a5018e4b261ac8eeb22ae47243795299807631bc5e183591f42323494087671f0a1b6426586f5227e041c0c4803b161e4ac483c8c94818f031c0d3463986b218e432781f1062949760d3923d018d2f4e5e98bf724a70ad427b524386b23e8291ec1ff034d47ae26f911122e1474e3e59282a38b137c948516f85f605e28b2c15324fd435e1d88082a08f1a84823506f8d4210b423650478d4a486a80dc56920353e0e43f87a90e021a347c14fd984560d243cd4fb7869a1ba273dc6571e8d0b363d0879b059a0942736c7750ef21e6c3d582b327a209da706d00b0d1137d61af833c87f30fe41f64ccba73e3e9a27bc34b09ee4e3a662c025003e039a5bbc31d056650ac13b478582820c52180c3010629077e3288d28834f1e140ef8b77198a2dfc0d3835f00762dcc1a5829906f21f343b4938f24ba3f048798b92998b0a5c0d34b7783be069c5bb8297031d2dde3c28ba303be062401d8b7320762e4c1a58b7f1f8a4c045bb916106e62e643e6876910de48da5d0c69300c926b615a82d49227127c203478583be0a540d341e39f8a1bfa0efc03b03be078c5b9936f15b20d2c91f8f850f9639ec9ff81a689370d041bb443f86be1c1c92e42d989aa51020f1c1df034e0a840c741df834e00ec0b0818903c62dcc4898b6b16fe0d1416c849b087e077a24dc1a706be0d145b5803b16e61e141b987cb0f9a1da49c7925d0e06126a3c2c345122600ec5b981a7087f0dac1bc87cd0ed24e3c6998b9285b3) (q (ReplayFast.packedGroup 6 0x3cac7179293271506ae2c680a50d9214cc64793d90b6d029636486c70a6a163429785330b2200b434780a503f22e2c66d81ab1cf6340a0d5cf47086a3c7479e86e128c63bac0d584750fbe3f84394868d0d72439c246472988a2042c39484cf24023dc2394c6b916bd07e636485330a6a164478e83b7079607e42dbc6c90d8e3d1a0fcce2f1dd63cac16880751d4e011404e40a5805a1644299852f0b1a14d428d86c70d9233ec5d38d1903f21eb469693b91942029466886a91a7211fc26a8d3d2626062c2058b551592022c80e946505620abc06190cd046e0da492740a5974e0d0468c82f3056a2d74a328e1f1c4e38547f383c3034a386471181d506e60fd43e58e0f0f7a16940528729107e16da5aecf6b07963f9c76e82011ded1eb668c87ad01162b223d6ce1f086e38aa0fcc6c70b1a14cc0168cfb03f234b40ae8793068a32840dcc95b06e500b6016858d0d8e14bc364945f16ba34643d6855d0a6a14cc2c88ac9011614047328d390d5206e477f8fe703f601cca324eff9e06386477b8437076e34b477c8451024243aa732c47f031a34f20dcd45f1a322b240458cd103aa31a414b81b91c3e35347158d4f086e3f9469641b9a68e328456481b9181e069405b8e5096bb45e436486c70a3614d429785330b2200b4732945f031a2b142068b5d1dfd45e60c69178a8cb387c1db8e20a2f3163436480c70d8e146c29a852f0a6616443d6802d1cca10440458eff9e7a38bc7998f1d1dd612141db80411e560e6c94983f30fba396c7a1883b049a16842dd4e65a8be2ab4346818d0312345459c84130972395626984e71cca4a52016c6c90d8e14cc0168733a8ca3c72016c02d0f5a14cc297858d0a6a1b1c36487331caa114408593b9031a3bfc25b9179190a0d340b587691032518ca33c4d109cd518e2059368a2f3063477f84b727721144085847f031238bc0458f6b14fe2aec519846908ca0d348bc816a9ed70f2c1df8f129cab1a340c68f6b1dfd1cce016858d0d921ccc0c68efe8e6700b43d685910b1a14d436386c9268e518c3998c8f052e2acc5fc81b9034a02dc72a5463810a16340c487331a06314c5598b3f081e0334269901ca8c3136c8c253138982112c854c4a709e53f9689186b69ed7340c559840f1fc93d5e7ab8f6a9fcb12dc8734eff818e2b02399c5330d8e07e60ae84508373006c85440599c4e3b941008efe805b1b242978f3d005a1b2429a855d0b1a14cc2c887ad1fca0a5ca3081b9173e3bac71780411fc608043f18f070e8a07e402c808e83731b24363851b0a6a16cca308eeb1e8e010421b839b0fc61ccc0dc82d102ba3a9a016c6c90b1a1b1c28d85350a6616442d9818d018e4c4c2428b9f28c20edc0ae8f2b21d600b41cd87e30e663bac7a38ea705a206e2989c6c90d8e146c2c685330ae23f9414b86b926265184a319465886e3d1aa31c8510921518629986c91e394c4e0638479018e133c20984b709ce206c39b8609262617946215313818e12dc27388190ed245ae98984509fcb16cc0c68fe5096e45ac52984130d1a439a8b5c5b31fca12dc346840d21cf134493a4fe5818e296275dc4c708952e7e5ae8e2e973b43343548fe696bf10dc87347ad8d9249a43d64b5d87963c723d6c5710d921b1c29a858d0a5e14cc2c88b9d173e3cf42d98ebb0f5a12145ad818915a628f49ef829716c91eb679e85b31d762d7425b82970f5a02bc5af84c708a2112c085842726d2102c8b584cf09ce0d4c7f2816ea2d72da41a9816f0eda1cdc2f2860896bf28fc5b3818927be2b523d6c35707de09ac2638229147e2d9c0c487ad15a92d765ad8b5d08fe131c8b58b5e9d77031c5214b9f8d8e1634299859117162e7c242847f172a3aec5cd4f57886e3d5a5cec5910d8e14bc364945f171e14cca308b9d174551863649268973b11fc2428b9d172e3aee263916a87e30c94190859107ea0fc475d82930d524332a2fc3590de5517638686f4a8b713047c85459857a44ba8cdc3470b66466c94154578e0e4772a2ac67127b9514e2e7831ea5670d6495952438e0e490a18fc703063d51461a0868aa89f170c2d446798baa19e437c503d845640f48d3544d869605aa421c06110854dbe1a2936ea09f0d7c827511f807a447aa21c0dd288d47d62fb91f4a3ff13648ff4269896e09a2a20c3451eed50ee174943588920b9aa16c3510dc950ae1a7816ca15b052485654239ffe0f9a051c1230145505e1908312a6df0d3c9b7541593aa26ec23c89b893ab11fc24289d4a313462491f47fb82321fea9cfc533273d50362548406a813137c237524d89ca4932a03c4a70811500e03f90848037006c00880c0a0b7453c269905aa7ff15b428c47538ea64ff62728ef2a7f7315c23c8c5ea7ef11e459153f39ff611b2120c2410b512e465c88b8508f22e1a5c8c48508fe2e429f8c675038e150a11dc519047650529f7c4d127694fa627e90848ea71d4c2719426a7bb0d7437c5275a4ea139a9e8c3451ce30de473887cca777134437e53b5868a3b127f7c36b1fdd05a60b4887ea32f0cac19082e882a3465c0fc836b02a23ac29cbcf7917e14d6e1a7931d89a23b123a9c6150ea61c4498e828e8ea71d4c272935aa6df0d4c5f3411d802a0afc08e81cca63b4c743a9535b8c3e0e0c1068718a64f0b049934e6b82c239aa919c5d10419) (ReplayFast.packedGroup 6 0x1a4461544619b52362c6dd84611ba5154634e8dd289f313e46a983bf1bb513e61db83cb1aad11a61de8dba888f0fcc6ef44158d7e374a1fdcdbb00da36a21d4c6dd0db6066c1c685410a310e5e290851f1bd10e561ac945c84eb11642aa869e849b15342c0421d8bca39e20b9c413019a039a07ec4d31d8903be1a885b304d1039e26984b724b502962698268813f0d7426291b881231f34047c76910de016e4268f9e807300e402d8e3c811b014c024815e80e705f4834400380063d741e18f4e80b70f2c7a74039876e0efc71b4003874a0eec0524001805a15743648dd71baa05cc0008003007238bc91a8f2b077603f201cc55d07a20242001c00102e61b240ff855d044a38bc1e883bf1e663cac1ed83d907ea396c13a8f3d1d0e00bc02d808d0e821e0401c839480031b240008e2f0006056c766405d85e61e2483f40038d92375c0b98dd5000238bc91a8f2b005a1b1c7a380e7071a157435c805d0b32023c0398002811f1ae487f85590aa23c1c7a1819d27ca4aac76d405d843a000e783855921fd00060b986c90aba027c766805d0002396c0178003011e015c07781ff0123494479940038d92027c766824d1e56116c02e90b080031b2404f8ecd049a3cac22d805d02e60fec1cb8e8707521fa43f587ef0ea20bc43a2808f0002000c00281ff01aa04d4048826d05e64784783439787f61b240b983db1e66027c766824d1e56116c3638f47005a1ae407383971006202c808874507e244340008f070aa207fc1488f4281230fc43f78745012216ec77543fb8d9205cc1ed8f33013e3b341268f2b08b61b1c7a3802d0d7203b4743909f1e0e0fc43f58fe101ce1242126c6c9013e02140b98dd51bae00b42ae907b1ffe093413a83db1e6603b4743807b2246421213ac0851cb646fc07783f51e6509363648dd702e6021404f8ecd20f644cc783805d0aba09d479983db07b20fd472d8f3d1d0e00bc050808f0e821d2405d824d072b450c77542758d9215740168173013e021483d840b277a3ffc6ea8dd7072a0f9479e844708d2421403d83fb1d0e3d0c2a986010b4209d420a85ea872b05cc01686c9010a027c766907b1ffe15749de8443098e01746ea8dd71cb60fb401783e1011e11a439f90850e9e01ec1fd8e87224e3d0a073c43508763ffc0298ea6813f1b2404f846b1e55027e36386c91e8e027c21d84f8813f1b240738f07013e218442b40e784363fea04fc1730d8e1b247a3802d0aba1ae4894809f0fde40ba04fc0610e9a027c74380e71e6603b41ca8e5b01223bac2f9c2210735024601980908b77097c881439581da00bc86580a103fe080477591252205039e1ed92511cb607fc865409f80ee1d341c6817d072a07fc1008eeb24a2066c88180551b923ccc122825f039e3cf472d82c90a4a03bc017865d017618b404f851923ea039a1cac061072913e60ab8ea6872f116c248439582ae431c75341738d923c743638f47072a38bc84187e30e8a00d40b984f91e660e5c766805d0126023c0ff80ed01de3a1c72d909f1e0e0804775839b84be4b321cbc6c91e3a1b1c7a383951c5e420c3ec901102e611ac795839b04360e5a27cc6c91e3a1b1c7a383951c5e420c3f18745006a05cc016855d0c4e16640ff821b21363c1a1cac1730d921b1c3998f1d1e8e1ae4112852909f211546ce8f2b08b63b347fd8f070b760e543f345bb9b3a17ca27cc4910a5221421cacfe907290fc62ac902887373fec1cbd02f1e0d05ce3648f1d005a15741e583c31c5e03f679980d7844a441a052cf53076e3d72026c04d0a661b245cf402d805a013429986c91e3a0f2c717804d0d921b1c29785331e3a0edc1e18385014a164429a851b0e663ccc7958eeb1e7a3d1c1fa846b1b3a4a4c0c980410b5a16cc37186e11d0e3b341f986a91cb60e6c03180a11e863f9c3ec871f1e0e1d3c3e080fd01f609d406b872102e500b602685330d922e7c0168397009a029429985350d8e0fc40ae879308a2324c2288ab708223b8479782d11d390fc6364858d0a5e14cc0268397005a12142c284f8805b1b24299804d173e1b242c68591005a013415882af07e214cc79583b71e3913e60638ac487e308dc2c8852f0a6a4a4c1f983f104d50e5e364868e809b0e5c2c886c9009a1a3c5c7404d8d721b24363851b0a6a14bc2998397009a3d1c78e8f3d1dd61ccc02081a507321f743ef883b10ba196427c85ba809b146c35c8f471e3a3bac3998041009a1cbc1cc4397814a14cc29785350a361b241cb86c90aba1b1c29a858d0a5e14cc2c8802d014a20fc5ae83470a361a3478e8f471e7a3bac1c286490b5a064c1ba8fe30f961f647c088230bc61bea5afc4bb0cae46825aec5010d1a31c45ae8b5f16424a5443f876910de46a48b58cd496bf050493f82ae96bb1ccc66a84c70896109c35b483f8a0a140c28087ad107e0bb408592e30d1a4ee466a84bf06a63d5c2d98bdb06b609ac05780bd02de4b8415787671f021adc0a3929524fe2c8241fc2bd25a62f6c2d98f3c872f3c7479e8eeb0b6601041cb47ad85da042c1a393488e533dc42dbc769271107e626a81aba3ca398a052c0a50d921b1c299858d03561ccc68140a5814a1b1c29a82ed0d9214cc2c8811f1e3a0edc1e58f2b21d638ba0d5c5352772029629981ab0b1a029464286c90a5e164478e83b70796)))) (q (q (ReplayFast.packedGroup 6 0x160028521000a00d412d83f31b9504de3608dce806b096c00280350392353c09b8fe9042600bc6db8dcf0fae44f46c0421384b6072400280351a9e04dc7f490831b6d04de2a385ff0b4211a4017883110820f146d490a51ac900160028dba806b00142ab8dba800f11d47ea83c0800b096c234802f000a001c2a58137227a00d435c8db72012436c41790111fb635ec1098d851ff640bc6be42138a96084a09bcdb7026e0e5e21b8dce826f12b4251844b000a11a40178b84800f00141cd8469005e128c2568de3000e112c70184371709001e1cd8de3000a11a4017913d1cbe360c21c8b84800b0e6c6e18005074a1b6c25484ad000e1ae436086bf006a35847058205109636ba01ac53f0c1d001e2a5800508d200bc0038d53040a36ac30b80351bce379486f882f2022424c7ed8deb1ff63632003c54b000a353c01a82051b8e36a40038dcf0fb617f42ff806b8dc2372a003c02f094614fc88083ee800b00bc002913d1b6e3604234802f0736011c002913d0a7e183c88e82c900d61f5c3ec90110fbe1d7485b8007075501ae35c8de31b0610e40ad8d8f08b643fc27a8fdc800b0e6c6e18dcf000a01ac09b84690a963f6c3f68835095a0e94254812908de1b0436d832f066a0c3c35b85631b96437c0e4c0351b8d04de0ad8d8a80d70e6c25686c10946112c369806a800b1b042a58005026e10dc6db413788d243fa02bc4590f0e4882002c4a9074a12b4251844b072e001423686c1073611a436980351c9a015c2a487ed106a437c09b406b89520e94256846d1ba601ac6db405787361b4c25483a5095a11b436084a3089600d4726854900ae04de7038de700d711643164057872e011c234802f06520cd486f85ff212a1684418883900ae056417581c9048a16e202bc32f066a0c4c6b98285258100162a58469005e15ac7fd80051fb639348778d93212a35ca002c02f0ad64f9417984ad074a12a47fd846f0d1a1b042a5840b08d21b643f387eb0fda3fa41788fe1106a15f4371806b0e42015c21b8475000a04da390c6c10a9617fc87f84371c9a379a371c02f1ff61b8c2ff8e4d1b2504de22d848d1a4604dc25b8e548dc700d46c846178c2e1b8204bc0971c9d1b8636e8287283919661c1871a8c5b10dc6904549895a128c22584a9074a11b47028de50a923cea313c6bd1a41183e01786db0db244f472f86808c0b2e2c2f28b648a9310dc35e84591a410e6e12d802f094600d41cd83ee88d318142a48469226e13e212dc02f09460fa412d83e688d3183c234802f00a2048c497461b8c36355c1e88df28c1f11a401786270b3a0e6c307461b877e0eec6ad460f805e128c307910307d2186c1f746278c0a1524017862702ea13e2313c4a3095a49ea307c4a30ba6189c1f6446988d218142a48d5f077e37da302c60500de12a401085490dba1b6c0cd862d08d237dc29a860f0a3118b61de862c88d31524234462d9b8618140378549095214d4414460f8ab61022302c02f25f515fe0ca860e8ab315641e183b71be515666ed83bb1bbd15260178549260e353a2abc02f260d155601784a31b9216ec1f6454987aa14862308dc28177215c42d88230e96002c05d44958e6213ea230c19b0a6a03fa223c6dd0db60e3c9ff421388b2404a017c213005d0c3636d856b061a1ada1f8c6db07a715ac35743c18d8240221c2c73f0e86404441a83f10b06115435c86b283ef1c540c6871681ff1b7436d838f2515015e6f280358c421562018c38f203500be017821f03fe353c6d480311b6e0ea41c28dbb0abe15946e18dcb006a0ea42b28dcb0abe370c03f8055071a066c0fb882f106a1e243a190c91aee0f548608d8101fe00ac05380571ad107de1d4855f1b860f540fb4385870a08846e14385806236dc1d4821f1a9e36a402f81ff0782078483881f7878a371c2ac861f1bad07862a285fd0ab2371c2ff8dcb0ac6374c35f907120e500c60188dbb0442370c10f8d4f03fe210a018c6dd0db6066c1c780311b8614d494540319b5200bc10f8d4f08d6374c2ab838f03fe0f3401885651b96118477880358bfa17fc2ac8dc6806314842ab821f1a9e00d41c2805f032a07fc36e86db0336146429d853f0386371c6e784470c5e20c4417908f1fd21e242d0900d03c2372c6df826d0c2e17ea017c21f03fe0cbc19a830f0442353c6d48dc31b16017c2a6802f1ba60f4c0188db703ee148436d8ef10b0217f435c85591f9218b46e3446180be07de41a87430aa900c610f8d4f0442370c1e9805f0dba0cec25484a303360e342a0901b1b7641c4254819b071a128c36e833b0a82406c6dd821f1a9e08846e183d30a9a07fc36d86d91056373c01881bb04c207dc6e386b920e500c6254819b071a128c36e833b0a82406c6dd92111b0200c424a43d3879a0f046db8dbb0ad20ea2017c21f1a9e36a402f8d8b0442370c0ff90610f1e1e243a1882f005e0f542a48dcf2422431c6c0402f8442370c6d481ff1b1641843c4882f0a9a087c6a78261005e371c1e98604888f1b6c36c8521079a16042a486b903ee373a017c2211b8636a40ff8d8b20c21e2c7f4821f1a9e098412f8dc71ad200bc1ea851d1b52362c8308789105e1a342a684610afe111c316c5ff1b9500be017851d2445156636e86d90ab1111e2b283a9088d156613094448aab0f3483345539862) (q (ReplayFast.packedGroup 6 0x1d149fc874c8fb70a8424f47d9882608723c3c297093d1d3628585110a2a140c013874901a63a1a3a4c2a5093f11ec31184b9093e281c0c487e90fb2102c23d8623071a1d2444988d3112e006426988d91022233c2bb84e710361cdc410860a8e93127c3ec840b08f6188c3a484d30f0e139c49d943310311d260c487ed0e921d3447c47878fb2102c23d862309a6139c40c8769102e3e047c287ed093e4a6c94a91af10061a3414f87db0f0e196c4fa47ed8fd211ec31184d10fb2102c27388190ed2202c40d8737093e06243f68a07071a47e449d918d104316ac7ef480ba3f2241a3c3c4b909d20e3c49c89e1105a030c204847909be27d224fc47b0c461f6420581890f0e1c1c921849f0972134427388190ed2202c8fc88de901711ec31184b90816134427388171f0a0e3c72a81790d1a04a423983c0893f12e41c784d1112622f42738817103247fc3b4849f271e1f7c453478788f61f6420587868c5b140c28a838d0c591e1e31184d10f0d200e44f91f9123d1fa6153829b0fb2102c23d87e90c451d36385874c8fd312e43f4889f043a233a3f6c74909a61e1e25c801924021e1a3f4c4d109ce205c40c8f810ed2481449c91a7123d1f6e50a91c113191f66274838d071e281c82f44e989d211ec31144e989d2177c3ed44e98fb2102c274801911b2103c4e747e3a2de47523c5c38f080613743c58622878f0f1c7aa47df86ba46da3ecc47b0c4612e43ec840b08f6188c3eec5df1cf11f66288850b0fba1f642fd47dd8bbe11ec311800311d6134c3ee8e81102d1f7623d862309721e2c27347db897239e23ecc38f09c6039420140d381a6233a3c7c4b90f1d1e5e25b834701f90f061e094148f1f0d1407e478b8f16233c20789c48f17104c20688b48f13190c39f478791b248144a0474da06e20423a5c00313311d2600c89028e8b242446d889727be246235fc36b25490e461c783910d7d1cfe1af85d10de51cce1af917a89d3132c274472f857a1b8a390c35523491b8e338835d05d51b0638e80c68d7f1384967462d88a2183c341462380062702307c38d07221566264844c8aaf0af42aac363061d15260dd82ec8a4304a4346847287373e0426886fd0d1a0e6a27cc677255d13b643f886f1ad513a61c691ec839f088c0e7447b800611ec0c6899888f710641c784dd0806030c0018345031623ac26c8f8a88c300644e743a98d121b5a069c8f9019a257201cc2b525d5008626d846e8007000c01c83a900420e341c8815d1fed00e61c783910072502204ac4c509b613ca01cc15b00430e341c7855708c2034c28585030042165401c8001226a0e6c04a4021871a0e3c2ab802108c2188c01c4461877e0f541e58f4c878319bc1c683911919025604a83a993aa27c423d89da87370e3c1c890fc81a70e341c784f900420e6c1db83bf1aa2034a1cdc021071a0e3c27c839b1aaa034a1cdc021071a0e3c27c922901a70e441e0401981a60064001c39b071e0e341d480031bb213c41db8dfa87530e6c1c7838d0ab213c41db8dfc80070e3c1c683910752000c1e0c4ed09d212c21cdc38f071a0e441e0840b000613bc27585591bb212c200cc38d071e118400c839b01a614841e18021079e08947a6452180420e3c1c68f4b079208947ac439b81a600841c683bb076e0ef41128f5080430e6c1c7838d0a910066290801900420272290c46101a60e3c1c685210a93152471883bb1c6515261e183b71c71148623080d307370f2c1cd44698a4247a2230c4610a9211a44ed454988c2102c069838d0a92205c40c88211f0a1da4437873b24da35ac05785ab07de4e2c24f88bd0aaa155c074837b247e26840c488f08aaf0e3c1c694648aab056c90c89d48a9312fca334541832e06643cd446181a6121481d846088d30e341c88ff7264202562638094878311a427884ed078111a61c68f531bbe37741d44461919200ec4b943a989d613bc7da40d3871e11844e083a90816034c43f84691eea177c27ac4d10dfd0ea623089c1097e0e3c1d484e709ea133426984cf137223ac4dd814323090ea61d4881881a7102c1c6876910de49b46b580af01a514867e58d6a88c30e341c884c308d213c423089b908964c847fb4461898611a423083c089eb10d425b83a9282a206427384cd09a648640a188ea88d30e3490783e90b5602bc9334461886e10e406f43c1871a37b46f784e91f690ea64378769071a3e7c8f48643021610ec22889b887370e3c1c683d1077e3d2a033c0a101d2019a1ccc67d28b10e561a885b3096e1b9a109c04107310786262839480e315a440f40058426106400286b90782375a02ec03b148500be352846c800b00141d48469005e01746e184610aba15846dd8dd307f644dc21a9220805f00bc00283a90a8a01542349307013a44dc6dd8071086a43fc6c5405d805e00140ba839b0a8211a40cd8d4f00ba36ec2238da9226e081433b8b8c80bb00bc1cd913d000a36046a78541071a11a436e86db00ba374c84987ef0fda1d1441a90c107b236a46e3902521be372a02ec061005e0e6c89e80051b020ea4234856b1b52430410281e100b90f0636c86290e290e6e002839b226d0eae7ed8d8a873700bc002817506520cd4897438586a61e5c6b5425b8c5e41f442c865c80bb1cfc02e83848427155400241c98c02428a01ac2852819) (ReplayFast.packedGroup 6 0x6cc36d86d908da3434369853d0d1210d473a8490840f018402084ad000a12a42518d9b0366006401a800701fe15c41948335040e1a342368d0d190250d436942078006018402084ad000a12a42518d9b0366006401a80ff033a1b7436d8da30ad6146428d83a68367001422a845908b6368c1868d868083000c00c852300c200d407f86db0dba067400380410a7a14642b58dd31b7611641d34041800600642918061006a001c07f819d03a615c400286dd0db60ca42548335095a0ba402085390a3215142b5858108da1b4c4178d0d171a321c80884d503da36ec7ed8cb908b20c0a020cdc70032148c030803501fe01046dd85150a96414441790111fb6055c6c54041800a0cd419482e90032148c030803501fe15c45b88c870da61a3402081b3177e1e0415188310dc2414486f8df8808303fc36c8c891bae16cc642870f0e22320c63884d11ef61bf2003c0ff00c200646eb800700be36dc01a85230db236ec2a58041040e353c7268dcb043615f4301860e8437152c418882f1fd240443eb8fdb1b0205646c540418a96148c421905121b6353c4178d8102b240441d540358db612a425686b910961052003c05f00c2067422380ff0032375c01a851b1b6e353c0208207000e0dd430a821a86eb0104003851b0dc2086e6e5854721c5001e2fe86e11b96151c2ff80071b8e14dc6e740ff9bae03fc00c40358db213a401a40618032086c03083d51a9d018600c8571000a086c11380611bae0e441ba85fd0c3e0f045c68dc71b32353c6d48137078a1124418878d1b6d0f061ba8391021600642b880050436089c03086d9171e375c387871117121ca45bd43759bae1b6432c8dd7070600642b880050436089c03086d9171e375c19483350e2e2dec1ba8b7105d219dc3218b85097646821bac0190ae2001410d822700c21b645c783470d7213941c8810b07820fec5ba82b510e636a45af83750a3e15343e585811f0220cc8b08fe109190fee00c8571000a086c11380610db22e3c197833506221aa434681f9170d0f0636c801900c215c4002821b044e12fc5c74391803215c4002821b044e018436c8b8f1bae0ca419a82e716e21454321839107821c4c9728b7a8783375c00c80610ae2001410d82270db22e3c19a832905ce2dc428a864307221964387871117120e3c5bd43978086412a030c00500c23662126c4d716f1086e00c8dd70436056c12643918db6128c36c84ad0d061a1429e844c849b36a419a805f00c2001436d83290db215346c5815d05ce3604126853d0d061b143b28dd2849b3604002833506520b9c25186d9095a36dc226839121b5086e0028d990032375c07f8061078204dc6e78da9049a20c43c0911f02ba360207fc6d909d20f3c6df4093852a0272030c2031b5100666eb8dc30c4a0064112859d0d9601840ae851480c3370c6eb8625003208942ce86cb094612b4030853300923a3c7ff4061866a370c6eb8625003208942ce86c9065e1b2c0308311000a0ca417484a9094612b422580ff18da024c896846d0aa2322a049c4a30db2024a07fc3971b6d024e27483e680c308942518561220a37c492540199a9e006402fc0051b3100666e18dd70032086c0ff806101fe0fec2af80330c4a373c6d4805f08ea1d040494475800614ac36e86db0db23fa43c08475201e36dc12285330a0614646e389c30b66272a1fdc0331b7636a41fd87e481ff370c6eb86250db21b2c0fb40619bae1b6430d8dc31bae189436c81f70c4a157c89a80190dba1b6c25484a3095a1b242c880ff1b3e005c75f84710a423ffc0ab844e803318942ce80190d96188c20583d10b3a1ae4251862d0e8a374c6dd806124411d1621a8dcf087610dc6c08db700a64dca316d14d225a0f9a30dc4e90c35188e36c860f89d236fa290cdb70796353a28ac0051b32373c1688d808a0714bc281451196722c2c285d03b165d140e30c85dc806b0864726803489d318a4278865888f7405c1ba44618bc2423a1e0c0050a46147c6d04035806a35921cdc4bf28810e4635c8684871f12dc8d0438d868a12e47bb40d388263b12026c6d90e1608c419e402786620c9417340198b3a15740268598800711ec3118391004e0e3c2688019071a000c4e488eb090e034c4dc876707364c54316439b8246000c3078460871b0e3400c847b0c4611fc24089c8871b11ec31180191376122c4fd401988f6188c01384d109d20e3c1c680190ece205c25c834502da139c057840b20bd0066001847b0c460e3c7c28f8127761a3400c8f6f025211cc22e89ba8033006423d839b0c45006623d8623072200641e089028723000c00c89cf0722058436c84c928510e460c586230722505224fc73b10c9009e013874a81a73e147c08f6f0a421bf2013c0270e92233c24f847b0c460e3425c801911b2176c9a5840b052e087444f40278312127c14b847b0c461d14268874909d214442858503071e145401380d312ba104c25c801912c6139c3839243102e206493089511f021da43ef938f0f0d034e28585110a2a140c013874901a6102c3c540d38e9211ec31187ed11f21344069817b1f0a205c92f47ed88f6188c3f4c4130fb712e410e474588f6188c3a28749093e285420984b9052e08744af4303856a0c0a3c3c9450e9b13448d347458f0e1ae43a4850b0a061f6c2cb81890706))) (q (ReplayFast.packedGroup 6 0x75a034cf851116064447684d3120a05ec3de806904de028412592ac91f30b441c74727833a066c76c92c51e05075e0ea81d70e4d232624a8a0d12de40ec4eb48a786d64f2a44bc64311f1125645388c9092a136c1a2889712ee0dcc3e587cd0ed24e3c4f3842703164a4447f4897897e141428b8683068a0de48d087cd112e1da448148c9914e12541a2819d11920c849c3818b117a23fc1b987cb1f0222d494a48a7907e066c9dc88a706b622f44f3893d27022352453c1a103360b9c453810b13ce246625e862c920f0d6c453488f8342066c85a4495892a223c41f88bd83361eb67b686430f59223e0cd883f27720d140ce81a113fa279c26a84bd031623fc44788bd120e0c841ad830f127a04a40bc87750ed247e446a4907907e0d140d0819b05ce042c0b594010ecd22f64fe84d71321223e26a819d0342066c346869d13220c541888129064205e4173877502164dea32fc7cb0f9a1ef43b4824728551256483891913ee135450d84bf111e0d140c8818b11f60ddc7c383850cbe18b4a2087cb025204bc2928f851f0222f40bd929523aa25d405086990d2a168424a491992321d0c4fe4919868a066c25f87430cbe18b4321864d02160bb44b5490786f61f2c3e68f810ed2241c8d789fd070a151c93649098d3a07e2483c9f722c2263a45ac8b5143524162698f86917b06740d0819b28260c8445e4903a3d223e6085945a91e30d041a1892091d708ac2f2927691bf02dc0b348db800e448a46cc7cd0ed24812032c06506f5234e1a885b3081a09a2467c767271d23260d0819b117b0b9c0918e1c916b1a4c4c848a78342066c99182e8913f1bfc30084e6912f225c50d89770ca2279a44bc89712d2192c4ba48978c9a195c4f1436786ce0d647e148539d2a10dc749482f89ba20ba41fc18d107e204442989b5031623fc1a0889386f215443e5487383162242429c83910a521863e688598ed221bc2a5485790de1da41a693a090a7062c47288518aa21532425c34d276d210e3879284907f20444bb818d12ca20e61a28835897e20ce869926d015e49ac2d5865890631374931482f8e1e498a416c4c109e507f600b8025206e0302045c08b03f920ae262841f0b9e0fb2414d32f12f520869c7899c88a70524229481f8cde3e42408c70524d1202e6eb8fc2900723fc1b689608fdb1c747f547e586d20a4a3ebc0b712091e3633e91168f17079c734478795861a4c546478180762a9a12dc52504b51d9697f92c68e9708fca2747498db2448a3a2c5311fe10536217814d08e11d0e7cd91ae859b0b347db472989a64b1a370c0b72632481232cc34725b1193e26586790db205842718ff50852101c201864f0c06110437c464f880e100c30193688c5b0d149bf837a8c471da443791e91f621b9230dc0c71189185e9238eb28c1f19f47c8452d8ab6401a109c52d0872084a301c5a70aca02ea2f7d00b088a1a222e0c0f11ee605b22c1c7bf0469160643f88850ed21dec0bd857da3d2214c936455189b2148a2a6c76710da152e9368d6b0a8f02bc2d5926a8a473e147c0923f0dfe1486061851f8bbe4a1a001c003258508ee001823a8a37000c733451980064bc228ac0031f05140e0018d628297000c0a544e9800643d2254c003208d1236001864e88eb000ca1e4447800638220f9c00303e51056001934e87f7000c81143c580064fd2071c00301c50f0600192f28757000c8dd40d9800603621d3c00325a90e460018eb6866f000c19b437580064a22194c003244d0c3600185c08607000c2f7421b80064a5a103c0031ff1073e001920c8367000c90d41598006482a09bc003206503fe0018f0a8177000c28c402b800600aa035c715018d018605d865c80bf01d48429123074500d602381ce8067012c825401985360a7438d400780321b74030819d000e00cc20a813700e200d2019c03303fe001c03080190ae2375c02f806b0da62e740ff84a901fe0a4430b840281ff07fc2548409050a4d12035c00303fe067400286dd06721b6c19484a90a7a111c812840908020f641ed826b0c5244ea02fc007000a1b6c19486d9066a017c29e844905ce1a0a02fc003000e03fc002833506520ba4643851500a601840ce805f00d601f47c9406b81fe0cd4254832f095a01ac23883131a1a154465c406b81fe12a4002833506520ba4643851502161b6468d803303fe018436d84ad10960fc46b2927f00d62cda02fc003000e03fc002833506520ba4643851500a6042c36c8d1b00c20674254832f095a008c0ab93f5166e017c1f8806ba5221d9c8f4405f865e03fc2548335095a11c41898d0d09ae32e2020cedb062607d2019c00700c2067402084470a7a03fc00c8137000a0cd419482e90ae200cc3698c870a2a12b486684a902ae11c2019c019000e01840ce8041088e14f409b8005066a0ca417490cd01fe12a436c84ad0d1a11ac0198b711912321c3548ff324fe0a545858bbf252245d41a8886d01860e740448c7f1f5a3212019c46b033a111c29e805f00d620d43a18d8b006614540ae8d4e806700cc84c406b833a111c28d85810b06151c2fe806a8083000c00380ff00c2067400c8571000a1b7436d84a9094612b401a80411b36152c0d982070592086c2b58519103e146c28a9051105e40447ed83ad1b0e05646a4421b895a001425484a31b36) (q (ReplayFast.packedGroup 6 0x1d0426281851f8636b43af83b51b8242047f5418583fa01340c2870926ed0616014889503fa0614026874111a21434282819d0a2e233415789750b2e15dc1b4815b1dfa3b1c45486b105f63cda026c029112a07f40c286d9009a48ec0c782af06da3f0a0c2c6d90706238a026c1fd005222540cf81a1030a0df4026418583fa00a444a86d924763f0c0c2818e83fb00a444a819d002e06840cd8025067e0e041af835d115a0ac444d80c11146069472885cf1dca092c415818f24e222a41bd82b5202d06161b6836b05522274454818503aa25dc38181fc92ef22a4286819d0a2e234435886931e0925d601488d1115a225436c850d0a0a06740cd82b1055e165c1af8d471f860dec1b683690f96224496e88a892e70db447c496f853e25ac9b3402f884e137c1d7802e92d7130441749699d062ce2246cfe727e50c26383835909190c161848305067906d603180a1036914d601a91510a6a066c6ce855f0b32166ca0c823a8c671f1c31949678abe448ca01485b9076216a3c1c0f90f05258e03790ba92bf1a8c16283128d9b13243378703063e17242de86f50d9a0c8c2c39035017525762148ff492af00b498b49518da2000436b494f8ab614d411090bc83c713440f149458d52196a307c4c90c1d2506268918e927705849ea4151852205423c7c35d0f1d207e264881e829b13840a6493986c639a21ccc35d073119e62658678866f0cb419b40358a6a00d249bc5c7256907ce28681f29253137c4d3492186d634ca2b3c34b199505462b3815084770fec11d491f86664cea407c285101d0eae28683aa86730d449a6433786720cda486c40f08262e2a482c4df011123e636c8df48f1f06840cd91ca8ddf39fc2014687868a134c3c7837901d63e222fdc4b927dd13ae1a28367822a39c216bc017004a42e20c2c19f03360d7c2e8826a805313ac36c802906be06147e1923b070640da0c2c37d00520d7c0cf819b120a24340c0836d0a2614341b581850d0e17ec16b88f900520d7c27580af0dde132c2ed80e91d7a0abc99c808501ee1d643e8886506cd1bbe275871d03f91a1e014835f033e066c2e8826b284e07f216bc4eb135200ec4b7834112ae26141b987cb056a00a41af819f03364e9c3498a0905ae174438181fd04d50b5e2758985007625bc15a89a90682255c1b987cb274e1a4c504802906be031c26582d686170d040694029802e0094060802883af1d4c01d40e98dee1be4365871c805313ac36c84cb01d248ec34384e3226212c40eb936506161bbc15680290a2e49fc9af815708a210ca185c19f03420c2c19e41d789961a1c27184eb01d248ec36c84b103ae141400b891f07b23ffc22086f0923f13ac074923b0d0e44c427186d90a1a007c48f90850806386c86a491f8a0a005c8918ffe83af13ac074913103ae26a449289af11e3104c376c4d12405075e07484eb22621b6491d86ed1f860cfc0eb868706f21f343b488f10562247c490815b24fd248620983790fa21cdc0ce819f0336089c2b886090bbe506a48fd205126d23c6074913105591bb607491310d0e0c2e1b682ac83af44c434380e9099613ac0eb832106da0dac8fb82d712ad075e275803b11e203a4343923b0db2141400b8fc30dda0c2c89189ed03ae1e744c247d7897a0454316468781d224321b3c99d090a2652074c6d906b20df41c18fc3046203a414d87d71add03a61b3837d07061b641ac8fc30462132c37a92b30a0a067400b82ab01d205741128d670d0e1ae49218fff1b4e35fc6e090f91b691a1e4468cc5095612bc28285170d0e3fdc7568e8701d63802074c367198a35346b380e91ae92436275818e91f712e47bc48e386fa08c47e1488d8342066c8574829898a20c2275d269031613ac38687090e82143428b888d1362239448188fb252a22143bd91450252238c358882920da2674244899491f706740d0868d0d261a444bd891f134522360c587090a26143444688f38bf6331494348e3833a0684822488d83161d041a283790f961f347c08769111a1a34471855111f5238e7c091af121a15440ce81a111e6238c48fc14906d20c62446d2950dfa125c0b691f91119243634992950dfa125ca208f79111b02bc46e87e58bb649aa3a0c09f107d14760ce819f0fc90d9e0b086d906cd0b5e289850d04da17ec282819d0322067c28b819b0e0a26a44468a03130a00ec2f2896f06820ad41bc87cb0f9a1f449d392770f661d6439b86970d3608cc1158931121a181c30485ab0a3a1be4135908f0c8602bc3a082d71e02430407b490d882226f2482c5db04d5240e4a488ad135e4f7c47248f98816101a476c495141923260dc8964911706741ab838306fa36cc6d88fc289f7195432484fa8b4b06840cd835b05cd06e6034849512de06e44bb41d988ba4a520dcc34506f21f343b4886f246e25ac23f896680d3141428b8689068a232403489e7037225da034c06912d20d14048837880d300a400b812700d1075e0ce81a124e101a681d81d7121a0d1439383732076222c1a2819d032206843e587cd0ed221bc7b8926d259235ac088810d0caa1924167806924e222e44be9205016224a43de85a5052a07644a741d78e4e4f4481d888b068a06740c881a10336044408688f91dce0b3c1bd87cb0f9a1da4437926d1ad601a493888b912fa481405887bd0b4a) (ReplayFast.packedGroup 6 0xd0498e40699eaa0f1c7b283cd1c85017e07c8037036900a67838eeb040238ba012c9130fbd007e79c8f0704063baa00bc19d033e017c00b829f0532007c2fa8029004a23944568925083601a414486a7289501a601488e50a3a43944bd84d7134500a60ce819f06da506a012c01f1cc61f343b48025002e017c14c92d700524a9c46e4029802e106c00f8e630f963e047c2802500be17d414c829d033a067c26c86a702f24a542a883690512439403484d7005224b2034c45d12fd00a673187cb1f024a5426c8f8502f248fc3e987c90fa21e541a384d705f20bec4f6890f0f7a12dc273804d049203b41044025802e017c2fa801f033a067c73187cb25ae106c44886a706d20a2445490e509ae230200fc05f002e0a7c01489b511da017c00b829f005226d414c893d25061f2c7c0819d033e134437f85df003e1a9c14980e511fd007e02f8017053e00a44da8299127a4a0c3e58f8109a21bfc2ef826d06d20a24401899109ae4d544fe401780be00a42868505033a005c00f819b00d2139406088d5142e009491d80fd052a246c38d89cb0126166404540fd936a09b496580fd11fe200c0ce819f09a20de43e580e51f0246d414940fd927a4b2c20980fd250612d43e589e71f0a3e047b788db252a11744fe4025818200a402f8297127a0dc40348a1711aa104c01288ff02fb134c90140c182fa01a427280c1031d05f60be818503ae06244d741d780d205f420981d70312017c1b68161005201a425b84e50e361344273881910160ac4014806909ca1c6c0cd835b10ae23220ebc05f052a0a6c49281b989a20b5a0c8c5b31f1905f603484e500520dc438d819b02fa1eb40dc417d8336212a034c02902fa0e0c38d817d070600a403488ed136901a61c1802900d20e0c0148717120e20fa0bec0290c36063402f817d1bae06440eb831903363694289850d0a0a145c1d38495107e1a0c46489b51362193477a431980be144c286902d05124a1a0c8c05f052a00a40c6819083af186c0ce8f0700be05f414a8201040614342828f391c5e165c0ae85a5107d064624a890a82fb00a40c68069892a24944d788ad254226d202fc0c102fa01a4014805f12f626444a3898b1cc612543e589851f021d3202fc02900d2064438d861b00be075c46a89610fd2285a0ebc4b7068e01348d083790c861f2c7c084d12776470498e86ff0d1a18043688a1280bf01a402f89af115a25240d0c4b70fb106460148069092a062c481405f82fa017c01489b512c22644150888b03aa246a0bec0c102fa06740d0936282fb062c289850d11e601a602f82a500d225241528029136a22b40be88e5031e4a6c7c2854c82fb0a9401489b50ba605f443f876910de49b48f48f9f015e042c321888f12ca076c410417d82fa062c4d4417d8836138c282819d002e068426886ff0dfa177c34691fb030205f418c897b22c2268c80a84710942508a034c029032201a424a8a0d09a20d1425c8ec5081e272a034ce630f9a21bc3b4802900be49b48f48f9f1ad602bc08586430b56223c0ed80688323017c2fe82450052064446a8889113a398c3e587cd1f0221bc24a88c509a212dc9dd92c90dfe19642a785250c5e179c7bf405f80be03061c18dd50769017e02f8029031e125447288ad136a2494202894880bf017c0eb802582c200a400b802511aa26d449e838306fa0e047e180c1016e35c20ebc05f030a005c01280c10a0a0624156892524ca16ac20d81db1ffe0faa0c2c1891159017e014837125960aa4156818500be0de43e58f81033a0684268874127761bfc0c0817d0d1a177c18c81d723e622d23a0c3790f963e04393c4d10dfe128e2ef935083af0de43e58f8127761f3443784b72592196498e86bd0b56102c315859311a2103c4e341858052125447688c5261224c202fc4e5002e00940608ef307060ab4314861f0c2a48ec0148727030a017c46a418580520e0c15686150c3e18a439381d7030a076c45c41d780520e0c15686150c3e18a4393923b00bf143428283ed07d6076c86a84a300be075c034472789c648ec2868505115a47ec1f683eb21aa0604251805f1f86075c1b0457f8c9a46821dac38306fa0e0440542d7882603ba0fecf850e5106161a383790f9a21bc8d488bd1145013625b8658805300a4026837d115a061446881fd06d6062c45488c51f3647020fec029009a0df4456819d11220d140fe88a906f21f2c138cf851f0245148cf929483fb00a4026837d115a06141a2889111a22e841b94185809a0df40148741118a22b40ce818f068a0db41b58181113a22a43c784d111460dec15a88ab0f961ef413982711ced01360148185009a07fc0ce819f03fa0cfc1c0835f06ba22b444d82ad114609b41bd87cb05ae23441da86a710e50ed6462818f09024d7c46042d780521f343b4938f117222b4286819d003e06840cd87410cde23140c784b91ee249c4a15810b021a044445480b3103e1c9c2bf82b5210a197c76f41fd830a0134286850503fa22343c7815d0b2a4ce20fec0291146067436c8fc31b4e01340d081fd1afe055c0ae830f1b124ce445482fb1ba2375428685170d921ac20fec02906960584448819b1b2e061446682d11b9a37541c186eb200622b46e28dbd09b218044554185809a0b5c898404d80521b642868505033a066c44a81fd009a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48fa24ac4950316077c474452390de1da48f488971f3d125693481df0a46062c24a848911dd148e26e84ef000e146c0ef84950316120c47a451d89b641b228dd111084e05940b18519028e0ec48c2451982b2489401545178cfa3f020cec6610339107e20f84c30b9e1c24898934b0de214560278f9c875b07641d64513898a20ba286c70925090156261816109ba49fc072928700aa17e4a0184670a0b001c25845038e0a40da24ac18b092a077c47e449590ca1f3443787690f9649a4382854b0aa22402230c8a512860334470443989b21fc221bc38b071213548b1916085b70e2c1c482da87f70af49e943dd8bbe039475a43ad87160e2424e877d02f10e1e32591a086ff11740fc42fb87160e2424e877d0ee205ec075816c85b71f5424e428987160e2425f87f10a9909d6270918484d30d54813425d857a05fc0cd912a830f03640c3425b80762b12109c22b068611ea0efc4d903bd080629187ca83cb106481041df868a148c8a0419586a609a20c9c5c3017503a6304887b23a9025e68684851a41021e03d8ebe80db465ca09406783be326c69386571a7d015e25b916d2381015620c840280a31e04641403580a200d41c386cb01d215742b0855b0abe13f42a286b900aa3a8c7818f4500da41f43f38fe900ae3b9c10983dd0a063c6202bc06d244210d421c91371e31015602880350d9603a42c5855d0ac2156c2af84fd0d72015402b85031d223a94708806d04023a2c0ba8dc9226e0b2474f843504b5015e02a8051006a0e1c365855d0ac2156c2a286b900ae06540368ea51d423a64317907d0a52021a02bc8531d2e015c7494055806a019c03686b90876157404b922100a901ce7e0871a80ab1ae427e855f0ab615742c586cb006a01442a290ff0a0603a47658f4107f638b42f9805502ea440c89b8e5904ba430c89091a50856109c74280e300e5025e036843b2442025c78d4067887600d42ae85610d723c1403380571ded019e2b0855d1e0a116421d872b0ab615847808545075a425470c89631ced015e294805680a300d41c386cb0aba15842ad854502ba079478080511e0a3c0c70c81931db101462ad8561006a05740f28f010706001c2c5858709fa17cc02892db05b60b8412c82af04da369c72b833d051239dc0338e1883cb05741c18035000e1b2c074858b0b0e15742ad84fd0a8a1ae413a85f300a24b6c16d82e104b207946e88f411c5a396419e82af04da0a240338e8483cb00d403686cb0ab6151435c907d08b21fac3f788130f220bec34f81e50c5e179479f42fb806a1ae42a2855b0aba162c07486cb02ba09d4028806d05f6055c09192211d9244dc21b8ec084eb01b41c383fb20fa1f9c3f5881307ba3b9c317827502ae0dfa1fdce2d04023ba21eec195040238a4715862f0a5611821bfd065040238b417d8e12832718bc84981930a56021e23087e680a30144497403f856a46f201ac3fb006a157c074803f000e162c2ad8f25040236e476f8de100a23c8c49791130c020b6c17082591e3e0cf41bf808709e224ec0c740358abe00d4710403f8ac2157c77c855f01d200d42ae83830d96162c2c386b91c423c9c79482010c5e3b7c2f9803f220637247e0926b0e3500fe7938e9b087611447898cd50a521f8401f83cd87ba0dea01ac6cb0b16161c2ae85610ab6157c27e86b902ba125401a83cd0a07258c0248fff098e501c227449585da454412c835b05d60cac771829322710f367938f291d363b7c1e68f1287f7157c2b08ef887bb1f4c3e487cb1f02134425b889f009903a62c5855b0abe0fec56980e908164352074c58b092a2e241ee8b7b01d22e3c274c4b909530d1c98e43fb8b1612545c483dd16f6161c0748b8f08ea1e5a1eec3dd0b1612545c485870aba15842ad84d108ea12a49218b85096a139c40b8f851f021d345b2818915a639548a2923f02520bec0618e5307f512a625c8b8f09a203bc2738b5b102e0a5c7c0874d16c90f762c584a916f612545c485870aba15842ad855f09a20f7438384b909d218145b28f091e1e1d3422c8885170e1dec3e484730252139c8a2840b21aa2b4a274cb8f09a20a5c5ad847501dd0f762c58495171213442548b7b0b0e15842ad8f110c0a0a5c23a8b5b1e1a03bc5c79243170a12d427388190ed20f74338938f16e10f761ac945f07ba1bd2254c58b092a161c25480e9171d12a65c484d1096e0d1c23a8ec4892b156c2af844681d3156c2af84470b16161c5c484d101d22d6c94187d30f92497c23ac90d147903a61b8858706be132c2ed80e8888f137420c840087f7111c14b8c2703120fea223cbcd0b0e32dc5438189031a2c5c65a843d89b21056209920287f72c5c2c38cb727be2a1a1e6c2d108790c2625083ec802f005c18443c7802e1b321e2c0170c9d0f0600b860280e3005c038423b802e08ea1dac0170a350e9e00b851886eb005c28a4319802e140a018c0170061052e00b814a861b005c2744303802e12a2124c0171241086e00b84748413005c2234207802e1052101c01707f5075e00b83c481c7005c07141cf802e0f0206cc01701b106ce00b8374833f005c186419d802e0c0a0cdc0170435061600b922e82b3005c10340ff802e073a07ec017036503b600b81588183005c07f40bb802e02ea015c0170055024e2658914807b10ec01e87828117) (ReplayFast.packedGroup 6 0x34406785df00124a0c3e68769068622fc9438ab927a212e4850816d0ec202e4391427980be29ac52b822b09b213b455d91d70bca220c93c87ab04f2074c0948abb14d60d3c81e82b305ea155454545f38f7a0acc8aa44ed89da4acc55f44ed94ae017c53585f3157616cc27691d685f33e147c082f90f7917ce52b835100be29ac11584ab1f0a3e043de82f905662a2c1b1915489571d9c436854d24da35ac7cf8ab9015e16ac42681db155d11861aa83ad857a460c144438b95722af42438aae85f70d1c7be915e84031f2c24d405f840229ec1a5805f15720bec4498a98871300241a583790f9a1da425f91a10cb249b48f485a101421cc427d42fb80be063455c405f840229ec1a5826d117e12e417d8a9906f21f2c3e68f850ed2451491f805f25cd0bee1008a7b05f62afc2728171052e3bcc52b835914f61bdc14d91c926f2290217dc4b9069609b426c88bf05f62a6473187cd0ed24624a20805f1f0d0bee13688bf052e295c1c4829f1575080626c82fb14ae0e2c55c818d15320804941438b85f6295c13688bf07162aec1c48abf075a10e655e843789162a921d6c4cb075a13940b88707031d0eb640e8aaf0fbe121c55e4389801212e41a783950b6621b443b92671f0a1ce405c9145247e0e240b5438b82e2139414f818e85f709b445f829715320d141bc87cb0f9a3e143b49145247e0bec02f855115710e2607c81b480bf002402f8f7085f749b49738abf097a145c55740df801219340318fbf01be21dc07c81110e7204d493690770ec10a263ba887f252a45143468129217d016e73990a0801b0584891400b8c86430a004c28909720034005800907160e242689213087221fc3ba881909ce12ac02d843708c217cc8ea83ad247e451494a81290d1a18144fc91c1130204d41b1839906261d8c4b682b30ea20d2c3e382fb04e60352302c38b07120a24909887f0be61dd48ea84d109722064273923f0c07030c2ef86828be7016c2558289031217ca230c4ab08c20624301446180b60a2426884b907160e24909881909ce102c3e288770eea21fc8ea923f252a177c06190e5075a181423089f88c07016c14485f391fa122c47444618d7a3e7a21bc05b09560a2426884b907160e24909881909ce102c3ba887f0be6062430181bba3aa48fc2ef875e80b706ec255828909a212e41c5838924262064273818900b61b3417d88b3090a22ea02dc4ab00b60624383828907160e2426892130eea21fc1a5834f0dfa1a34368867111c2248c91f829708c1016e1c4838b051212e426887c510ee016c6b581bb0ef9016e0dd828909a212e41c583890f8a21dc02d86431f3e10dc3bec9e9090a273221bc5ab09561c1c1ac86f680b716ac255805b0e0e517a02dc1bb095610dc02d871112a110de14484d109720e2c1c492131032139c43f86010dfd016e1c4838b051212e426887c510ee10e43b889df14320d4c02d41bb89560a2426884b907160e24909881909ce102c3e2887708721dc492181bb02da02bc21b86e70b56401221bc77d086e24023bec189095510de14484b909a20e2c1c492131032139c17d88d6837712ac921828909720e2c1c484d1242621fc19f834b06a60d3c37e8979127e1a349dc927309f219dc798945903761b444c98711086e453487b89fe8ebf030c87244ab85120e2c1c492130f9a219414484d109720e2c1c492131032139c457840f132d127633b872088730a2425c838b0712134424e42c5858a48b207fd41924de19c407f86a50da10b6e35286a101750a2614484ab13560d143af82db097a27641bc87cb1f0a3e0437e843911ee45142a5845d13dd152e21391c488730a2425589ab068a0de43e58f81087225649af93010a9627ba21cc2890872282c16d84bd13b212fc5079453140a12ac4d5866f1f8224cc3af8f7b234d0b6e14484ab13560b6c3afc28909b2135447b89ef0ebe231a103c6d902c21a3c20d91310996173c25883e7085a10bc0278203040d1d7e14484ab135600ec4b88161068a0de43e68769271e236c4ec4439851212ac4d586b90872125c46386c1007625c41fb9441141e1696057913088730a2425589ab08724bd414488f707160e247c087f10dfa46bc25e868d0d2627bc4ec9149130d10e614484ab13560d147c3837b02521f2c7c084390dfa46bc25e868d13de0c9c4ec42db868a0b6a255c289118e0a242d289d90ebe12fc50786d90efa27bc3a484ab0a351df614485a513b21d7c25f8a0f2486282c24189be8ebf0a241c4838b0ebe1fc43b3849d0efa062447b929b23f2256414b89328ebf0a2426c875e8b4b0a2425e87910ece4e3c2d24791851210e43af478f8c864692320c42d0c811e0e15a91ea8f03175c37c475f831223da3a0c6bd0dc9146e263851a8b4b16944b8443987160e2421c472b81362d3c04c802a8d9b23bc24288e88d07102c872464f83121c6a301c60311dd186e1d894088c0b27fc2408a1c8c07121c47e45f38be627e424389d28be7120423c89e4875b0e2c1c491630759169601d88c68a9745844c345459fea10ac0e7452b8e36031a24ac07527d20e8a144c18d0a8a12544d98495051220444db42898a5612544d284d5051115160c6852b092a265c24189a48a5712540c684c309b60e2c1c480070a36267c0c584bd11ce13643e2849d110a1df4294d1d50a42)) (q (ReplayFast.packedGroup 6 0x68607381a1087233ac02d8ced09da06e45ef44ed99d6016c676841319de12dc2768c751f7e21dc3e4946689db33bc8a384b706b6048c26884e7102e20647c0886f22be3e7c3c78ca88343039c0d08439a5ae063a0d0cceb00b633b420984b70e361344273881910de3e7c0bac64312a1039e07381a102e90bde3b481fd88364aec80241a180b6068462c8189168a0a942028bfe8343016c0c482a509a206845d99203081e31120d0c4b703fa103c0d041fd96621ca43ba8769240a2faa0d0c4e72406205c0fe8aea82eb016c61c8ceb02ea2c9439487750ed206849028bde8343016c61c8ceb02ea2c94394877510de1da407385d306a649b47cf884d015e076c670417581ce016c0ba81a084ef103c90141a199d633bc27184d1090e0684670417599d613440ba827197be193c901417599d6134427181a119c240ec63a817504bb0d6c0b082bd02820dac7f79357074e09720d0c353098e193c3c841759952106c61c82a316fa4ec40ea8ceb0836193c77d40e780b61df40c480e700d6068410584b708264f7c72a84ed0aa60d5c0ba420b9a6e122c6854175882612dc269817309ce206443792ed0871039e0c4805b0342039c62c93df1a61039e02d81890342136435c84b701ce1b34276835118b627cc0668729045645d43ba87791f321e6c43787ab0bd2179c31886e704ee16d417b869e81cf062402d81a1048a3bcc0738461054220941058c5b192e1ca481d87751a3e215c263826104be05d41f7420b86a612dc26c841327be029473c84e7183617fc40b8819103609c43b4886f0f2a074c2b3820a81cf0d4c25b84d901ce316c4f98cc7019a1ca48ba87751f0a1dec34d869710de205c4428f9f1ad6139c37f8525039216840da40e7896e136420993df014a39e40738e5509ce254c61585b10b5a178c0628697102e0be43cc87f2904b20945cd483ba58e20ae84492048efb016c67584b70ef9154e62e86930aa51cf6269873d0e5120965cc8b6902e62b5a0d0c1a11689208e2c986ce9043154459d48138fd61f2a34fc69f10261fd240fc49706cd06d641d87f2801300240da44fb801213ea2c0c0090b0115f6004857c8e630024398400f8012003a38fc0090e3d1fce00487f2901b0024406480b8012423a3fac0090fe9200e00488228e5b0024396472380121c8a3f7c23902951fae2a88aea8fcf2bfc5a48b4716621794a0547e1a4d6468c7fe47c7a4d61f1c7fe47d59f7a48fa3e3c01323451e5e75a842b01c51e4625b84e71cf2206440d85df10de1d648fd86e7018616ac92080f28efb30e43ec8cec8ec7164c7984761856a46023a8c4130e8f103c68546cd8d9a104c60046cd976608746004687a146216c32e468380120d4425b84e71cf2205c40c8f8110de4a54a1686e70c5e153c29285af1049193e2078cd68c0b1a1c1c6455589a634e420a8c0483432d2c57f81a1168d13b6269817305ae2eca21cc43918b9091e1238eea89572bac16b8b4689534a6c066822b22ea1a3473644399fa6306a21bc76925ce02bc15dc4cb1f82176c258863726ca111429e805f9ffe0054219405b80be016c51784d105750f1e33e835d102a073c1e243679efa469a15dc18b1571017e02f8ab900b6062c5174201a1a240da02fc3c70402017c27284cb086e295c2ed8fc105762a6438e90f3068a5154557836714f510de02d8a2f09c60f1c55d84b9069e0aec54c9283263a10dc3e543c78402017c3858a990972016c51783c714ae0f762e884e30db205847e0913108364d2c29e8445017e3ffa1e3d131015e2f4ca15420180be139402d8a2f0c9e2afc1a9805f0972139402d8a2f09c612ac20d8f810dfe1bf42ef868d080e435407082bb15321c6475f93c12341017e100805f206e2afa02fc3530972016c51783c71576017c53582bb1532138c07284a90816101c2ef88aa80bf1d3443f8f8110de35ac2d5805e878f08042e9835300b628bc27184ab08363e0437f85df21aa18ac1c5c087080d080615d8a9914ae0e2c55f86d9069e12e402d8a2f02c2132c1008abb25064c743e5840b1f02138c8d386ff09620f74535420185762a6452b838b157e4ddc1ae8a7b04023e0437e868d27a2045455783c708710e2e02d8a2f09c60e2c55d839501de21b421bc40b1f02469c53580e5236a101a1c5c05b145e138c1a784ab08363e0437f85df21aa101c15d8a99009a16ac17ac0870c550aee02d8189145d09e606780fb8ed203ea02fc353096e1d9c40b886d24da139c7cf80af081621348028aae80b7017c535805b1576475c443873b04f2219454c427985762afc02f8a6b00b62aec8eb887f0ed209e417a8a7b271e2abc9218abd206e1c3421b8ab885eb0aec55f8279206e176c3868707041a0e2a15dc8bf04f2091402d8abb00be29ac139c5e524f2475c43f8769110a1dec91f80d1019e03ee0048353097e47a40b680f9006e1d1a02dc00905ea2a6413c80fb157e464455c805f14d6136445f84b9068a4f441bc87cb0f9a3e147c08769228a48fc37f816d01f203440678273006e0be402d40fb80be29ac26c88bf05ea2a64731928f068e1f2c3e68f851f02451491f86fd0dfe03442a782730bce0be43cd80fb0c6200247cf8d6b0712149415d42f5854a09e602f8a6b09b2295c115827915320d0c94187cb1f0a3e043de82f9228a48fc37f80fb0186) (q (ReplayFast.packedGroup 6 0x6fc05783e3021202bc2e3868d01860ffc49b80bb005a05a429f8839010a03c43aa8f81277505a612f854282130534346842f09723f5c1958109021613440b486fc837f1f6c1d8888d029a1a842e3935f206e22441f583f5037e3f5a448cf9d1ffe223e01686d6837f0c84196826b055e08840df83a8911b073c3cc488b8fb602fc23886a10b8e222c0c781bda6be06f47eb488b8b8e02fc1fa83ff07d621ce49b83a1017506f6190832d04d606f41574471817e137c406847110e610b41d085c701760fb41f9893691131394429885b0e3921ee0b1942e90b701cc23987db09be01cc238842d0b8e12bc40691f10762001c42d879901c60fd41fe86b507d9216e42d818e80e71b140394873901a11c41f7842d0b8d216e05f84df02c21c6c2ed8fc11fbe43b483d485389ca4be23c0c35f0cda1e023ccc799017a00aa425c4d324b520fe5b38ad5172e05cc5ca48399fe6089c15746cd8d9a2d02414c487186d20964128c7b19fa195c6734825a0a631f43258c72827b04f4a044821945612145164813a3522892406c4a1223120262d480ba8bb328b42438a348b9b071c97185cc8b8f17642e380ba8f331e6401547eb98a6121c63347e7800a4faa1fec1cf085e0ff4a0447db875e1a94239418786da061a3dfc42706320b6c1ce8eba8f3304dc0564791a80e50223c7c149223504f60a3813c8d2f1a5c406477f858623e20cfc19f047616349f8477d9646121c59547798d263a323a3c427098e4662366c6570c962c4a09ec13d0055193e1c69037034114860c48270871b0e0c138c1a104e20e341d5c70910510e3629083ab071a2d1c0ef82708757148402d827103420e3440883ab0c9e0d141bc87cb0fa23e043f585510eb23de424b86ff0bbe4a1c06180f308222cc2327c345016e204c1bc43ab8832137426286d91f82176c93583e7015e02fc05e853d0c9e199c2228163068a0de43e587d10e6e1b348fa83ab01751b362a887e68c9f0d141bc87cb0f9a20843b48fa88a4309c4676864f19de062c02d81a104e22c949ef8c390d9a2f7c05b8cd7082215d43ea852101d11b3620c84dd098a1b647e085db24d60f9c8fa80bf017a1a7c22280c102c60eaa34fc5db24d602fc262841907ce3e747e0464f83422044138462786be3e822fdc01d21090e360c58271831e17ec0d0827100b633ac1ee8bff1ef2125c1c64209a01608221c6c1a10b9e132c20d925709c60f9c027904b23f6177c73742718bf6068413885cf0996495c057838c84e317ec0d0805b09a209c481b8703266d17ee02d85fb1a6233ac0d086d9007632541a0862717fe02dc3608f7906f212cc24b84bd0f961f341b38d1d1f021da462c866f0dfa1bfc0b3868d0bbe042c3a5864f089e11445a284a7085610a41ce839f23fe02ec3cb83b307b6510c015469b8f420d04115877f1fb1189e675803b192a0d041af86c106f21f343b485db271e3af468e45fb80b6189c67687470bf5189e02d84130bf6189a327c16101ca138c93f86d312ce1022318c4130bf5189e0d0805b09a212e490184e717be20641af8769206e176c7e0871d1d7a19c4670938f18e917fe40782928bc7030c7f745d7826a0bc400745678bae171405d455589a20d9a287c41309721cf2276c56b0d6d068628780e70342063467841a181ce0684602850f09da4a0a287c0e70713068402d8d350712155414f8c05240a1d9c7c28c5f0e52143a2aac0e71a6a016c1c481a10aaa143e0c48b4a834306840c6850e871f13641c7450f81ce33c40d0834506f213b63e5818b0aa22d2a0d0c1a1054a0e22248c34b02d90e26073838919e10e3e1a287648713039c69a805b09720d1498e840f1a1d06861c4829703410e260738d3500b634e420985fb19e106860738d3501ce34e402d84130fb6317a073c0e7031a068217bc5010a1d07ce29e90628343039c41c818b10a22c92073c1a106e2039a0d0c05b01ce06844f581f3168a00ec64a84d91cc61f2c7c28f81247e1bf437f80c90a9e0e220f9c1a105ee016c96b852a8343063c0d082f700b607cc14c856683e7068425b82f700b61c6c0f98f79079a30020f9c23709220db41a380e524fe055c09c804d071e0de42d586430f9a178c8fa8769218611449368429073e0e7405781f3017512461a3838f06f2190c3e586d11f021a349dd42f78922016c01d8c9501ce12fc2768e63207619643e68d1d0b560bda276c4910a56016a248c0e709da063c02d84910acf0d1c02683790b561f343b484b7068e3de493680af03b602445fa449180b60d1c1c7804d06f216ac3e6876924da02bc2b385ff068e0de43e6876924da02bc02685ab0d72076c1a3837901221f2c7c0804d071e14942748c4f13a2322c20784d10dfe192424885e90bce20244064567868e0de43e6876924da02bc02685ab071e159c2ffc1db0bc71f2c7c0834709a21bf404886268acf01342d5834706f21f34738810b071e190c1ad876924da02bc9a0931f23060afc16092570406073c20d89128aa706d485144ed81ce016c1e684b7068e1d1c98e44398bb21a02073c0e703420a7c02d84391a620a5c508443980b60a5c0c48751087112ae3df880c887312dc26884ab09ce205c40c8f851f021da443792a724da47a46b58f9f1256300405880b50b6216b472a923f228a4754317854f019203e40dcc72d1019) (ReplayFast.packedGroup 6 0x9d48ed80791af235949a2813686fb40dc26f80070a3606241528275278a05246b282a506ae0df418342758972167413a889d040a228c182883f0e7a192c5b748ad827a007a3c8c1470c3511362268472826f04dc239460d8b1e02ea2d3c5a70ab61832396c0c9018a1cb2183c4df08e611bc3c883070ad612bc9f648ab96de459c5b348a9974a08745b64559884e15622cfc5010b3d22960c4940e91472db439e8adc889b10b4358404580920114226489f89be146a445c15f0c3605622bfcb411fa62d0a03bc00d052e01da13ac205121901de0a7903700ed00b6016857e84b30b6c18c86d080ef01dc213800d05420a9412c814f04ea00b6352802d0b3115fe36885310b32097e1d7855b03d501de25c888b04b2003415282a1029e254432185310d8e15fc2cc8275075e156c2b084a1280e01dca07802904c24e8a12cc14f0daa1a9436b84df04b20c6436e851a84b30034150814f0daa1aa49e286d70c861a94435888b054a12e42e3889f281e04f400f857e827b096412f9307226e011c9b280ad0279227e25c86d70c860a94150889d8afe081679c8e2f040a3c1a2bfc90d09a215fc18284e7019a206470b8b6e91170624006488983123bca047c08f0ee915fe48684b910960c121d1c4df0a364394201904320ea01d41d183c10afe0272422c2a100191f767f9903f08e50ea643583a884eb1b4436a853104e90c16567821d15b501de35a8077076211ca13ac4df0daa11b41d78598829f0e0c0064137829e04dc18241c788262e52038ca9f150a2a5c3c18a74805f0f541e48e32801b00bc00684e500e1067e67c848719c900be0178275236100be0e3802e80e70d4c0cf402f80e600bc445800c80e700bc13a903700e6299454b8a9d154217361a9819f0e9901ce27282750b9a01cc0c745cd882605a62078cda80e712e400684e502d201cc3ee8936805f00bc0e3c4e526cd067e047887e805f222400684e5033e48cc091871926825064017419f801a2224272819f0e32174420d91311f824d2c05f8f9c833f1d4c3fd9419033e01242e6888f028613f40e3478d89921e32145cfc90516211244dc35b1f65225e25083e6911f137c11d8203075e0422445d3432832222c352823a91171b4436a86750b0e08ea2e6c74709be106c0cf8fff1f3a46ac2e643a18aba06c20cfd41909be067c2f883af0c52100213ac4e5031e4d7c272800d00e209d495e800d09ca063c445888f0ff6050c35281c7a832225c0cf81c70cea0e848cb81d6911f222c272800d031e050c3fd880d08e6174c92b83b1017e2232039c07305b619d4447488b84ea13940068071257a1394445818e82d34164216814308e620349d7871b0da21b5433a855f0b8e02ec49b83f302d2508a44bc7db047510e630c8587101106f61f181bc84eb0034272843900e3131c213818f02c2138490a84270246050c82c8ff7218601c413a402f805e08ea21cc4e50872063a448c485166910e621c800d068a174c20d90d309724b9c7b880af02160fac89b93be88734d7c445834506f2139438e9037068a12e400687cb1f02225c44884390925225e3188345090e02446a048919122104c98e4891997e4704695488b868a0de43e687691ee2042c25c92e7015e0034a0c81430fb6171c7d193be8873036c070835b0ff60e9c01581c5017e4c7c17393bf0582176c21c43b589960ed2439c5df287d21c621392168f7f405435287be8e670e7c2bfc0bf07d515be381903688ef392c2c9887087f333549c78c70837f08dc4b9400d89ca00340c7410988361002006c00d021106ae54f848b1529042614781ab257a06ac08483dd0d0a106c2728719037e2094448840f1ed106fe25c81bf07f231fc2438c8687f312e41fc84872076346a1fccd070afe34120d5c4df07f206aa0fac5d1063d06ae272818f035604240fa856f0a7e11dc2ef887309a21bfc2428fc5156d15be08481ab03ea12e423b85df0ade22442078e788adf134473744778836174c26f8407126e18ac070858d05b6225a0fac29909be1ccc827873f0942198411d82030d4a161c1d7856f08ee01f4151815303e906ae147800d09ca06ac0c7487394ea2a5c81d8aa083570424381888b0762225c34688730a7e13442428a9703562ada439c10911160ec444b868d0e0612e426888731122103c93a48978ba6050c8f8880d111a02fc92b489199aa31c481d8cde90e70424268841b0ba621cc38183451122225634691e69123050c82c880d0da610b48ad83e69117106c30a90d490e7050c3ed86c90b1a4164216823a90b73e147c0923f26b24752429c4df07f3001c28d4109821213940c7800d800e0032084c10907f24af22a1caa3271e29da1fcc4e5031e0fe481b81090a7e150c206883994fe2acc81d8ac88a87042429f935f09720f8e24283e287f313941fc818e8a7f2a8c53b8471a0762ab21fcc14309ca216a1f1cab3043a29a20deca67043a2aa2084c853037a042423941bf881e46c42458485011632420dec4e5031e0ec40df888d029a04263468109037906fe1d7810910a611c434681bda776221c24f91b08213214c2728109031e137c23784af095a128483787db097205a41fe8409279a177c2058e7882d312842e380bf037a4d941fc8872821313940c784e51112214c445800707621f6c26f935f111a053443d86a90d42)))) (q (q (ReplayFast.packedGroup 6 0xd1c06987ac85df1d8c1778a728ec70d1406946a388260d1425c8ec4884b17ac1e6842514e517ae1a2855480c301842f58c230d462ea428d86b90d0d1a8e03085eb184612dc7bc8a608bd71a8c2f5876314e517ae2f5834509724c742078c4c8d471a8c5378c69109a2eda351c6a314961f140d08f7b2776458434686bf14c51f162688a4b028623448e946a3884a17ae26884b72342013473184e90a4a1f2c2078f810dfe4eec2d0854f0c5e17ac420894b1015109647d8bba80c3018428d84250f89032e35180ca8feb11fc53b47ef881e32123e2c6b9048a1f14343c4b708f21a1a3e2c47f19111d7633b893528b21b5c36882c124b1109621280610eba1d8e25c851b234207e423f86430d3a1fbc5434687868e133c1bc91a1009a1a1c3e5475d8a360d143ae8f7d27751d76346869d0d7e2a4a32ec677126a516436886d70582161c35b442580c2146c1ad82450cba10943ae46879f021a1a3aec47f1a3119761ad82450cba109673187cd0ed212dc267834708f2468402685250fa61f2c9e8918325ce0acc05a80b10f7a08cc2dc8837107a1f043ae87c5084a045a343c52503f21bfc34a86868cbb16bc23c834506f21f2c7c093bb22c21a3435f8cc28b5f106c271816102464ee499a8677098e2054227853526820014446854510d20ecc11d40618d721d8c0308a83149a4a0c3e58f81009a16d42d784b72342228426886ff277617a431787f510ba024432e40618ec644240308ac906f212dc8d087cb0c863e041b884e50e364dac9dd47ad86f21f2c23c8f810447458454440618972442435c83790f961f347c087690446297c44c91a1009a4f4497384d10dfe4eec2928037087617a42f3862f00c1088e3d684b92342190c88483790f963e0427184d10dfe4eec2ef868d26a2042436983a725ee088c17647ad845644241bc87cd0f961e9c7c084d10dfe4eec3cd85df0d1a4d4435f80c3256e2a4a3b1c7630f5a2f14650884d896e3de23d6c37120ae0de43e6876906e2415c25c920525ce2f2405791a1009a21342d581db17811d8e1b884e50ec61c6c1a283790f9a1da43e58f8127761a349028c0f096e4e648d0476391aa06841a283790f963e048b093bb08f21a3435f88d717b22f3c3d68677102a3cc43b1911291af23641bc48d589a2050c1a283790f9623467c086ff2776177c3469059101a12b4466d419028605843ed935101fa0e9c1fe914b24ad232638187df89961f7a463c4bf23a60e1448894408a33131c28c48c5a0aa0942460c13b122d0b361a6886f059922fe1b491549047030c5bb41fda31607f200ac0150022055219ec361067900be45f802f104522fe1e183cf07a238d245ece3f077a38e23f6c7ed15d922ee0338f4685870b0c08d91928f731e6c3dc91809173122466c485b8ece137c42d4597857a4df42cb93e30aba24e245ac4d9239d07be0f7887e91670a1c3a548afa2ee220a456c40701ae100a3f6c1a515b11ec61ae94550fd91a6e3b4869b02cd190633486408baf043c2eb43b58baa0ed23c5c23d061906de38181b6863f1c0c18f878b0f611de62f287792751085e10b919684df09bc17f48ab8232047c01547738ee64ac20ccc19703321ef20e2c1c5005522a62f287e28ef3220c3d588810f761de2422c8452561188e1a98622914746bc4514213856a084a452cba109350c061a591ce82a7124c0a983009147451491f929501f2034434985d6913b1a4c03248239ea20f2c71f477f846e0da43bf457d81f215f22e4c1290a3916f626887670ed21dc47c0881910f2475472484e6836f0d74338926f057a17242de81b70336208a3f7c35b02c20dac15e91a520ba0ba49ab92d305c2066c3f748458ef6221416c464f847a193a41cc2bd06d6058447c823906b64d5c41c483f86620c9417547ef8fde4002169c31d05a520e633892d320ba066c0a5912a8fcf40e43488cae8f1717242de819a8edf1b5418983110b26161c9854741868e398c8a087cd1f0221bc3a093ba8e8b1b6c90146e1881606ea06fcfbf10da3e148a280df247d1b6e20587690375197e29c853d28bd193e1b490268bdf47045a045cd8ede47e229fd3430405035e83a80d685c30b843f340ff8e0603fa134c36304d114d636d895c81cf1b7c073451b801a193a162c6a305890f8e363874487470da43c54223844614d21bec34323c50d5e1a7865e860f14f42f7409186a60242182c34f0dc10bbe1a2836684eb030c75a929084c317c41d781ea837721fc3ba81ba81db0d7407686f4837b0bbc2d5929c829f0d7433d86f2827b137c3a4917081af410c1e040798696415a00fd36f02d900360068297003d00b62af846c803f00341528853108a007c0068357278a0d8c0a493c51aca0c1c9a28472803f00b400f92bc805b053c81b801f108a00340a780790972001c4a8813d0cea506401688a502b609843ed85c701ae22b2016c845003e08140de840b005901e681b8a45147201e45244261914a0e8a09ec4b9107214fc20683e2826f103410e40798b9a28fa03bcac923ae28da00fc00d052e137c422800d00f2229400f8e4d1aca102200fc00d108a01e445284df000e146c0c482a500ee16740a790370746102c09b801f04c204f209bc4b928ce2064437830511521cf44554079801a053c81b84df000e146c0c482a500ee21141ab837d0026) (ReplayFast.packedGroup 6 0x1eb436f8481091606842138a670246002c74147ad8f5a121c5d847ad890e29a49028e830ece1af4a00474d89020682367c48b15f515f6031857d02d510de01884370f5a1b3c959874d18ce12e42698a71082639542739203102e2ee47c2851b08ba45123a6c4d309021d343c6838d10391d363f58481090e146c5348415176110de01887ad0d9e10dc3a687e718ba11e462a839909ae30c23f3c481090e313c1cc889d185510de3c687e718aa1214625412b89a63e147b7817b288218b409584368fcf121c3c6848b18851eb65828b070902121c57f878d15f9175e1a7942b016605ac01b85d68ea711fc625474d987e120461c472780620a3a367cc6b091631322b6c1490d5a0c542b684728b8320641aa92ec836f4f1c0db4437806e002213eca2308262c0a026c81710323e04437916117563ebc61940318062013413e8189182909f60c48a65097209f426885c1175a097428d8c250d3a10dc87345c1a40610de2078c3484fb299461f827d188213442438c37086e17ac5d6443782c24a847419203187a190c20584e30b8109f661f84e5086e20a2018c031009a1b3c39341dd83ba09f2367c031009a1b3c0c487e918f11b3e367800d006201340c48c7508f21eb463946cf806201343678727831229d231fc481193d0b1e31f82c68d9f0624018804d177a1344901840f18e105462718d6502a204220b4c4b70826065427385ab10324b449b24031809a00c40c481ab02d2146c240847f19b905a60b482710d9e1a3435f87e68d9f134437e887f09021da49028be482d305843fd8143055205a41b58fef03ae0e9c04d92f682d31b3c0b488db19ce2f748e0885524091b3e21a91b082d3236c6534031831201340188169001a09c43678a9d0e9a4ebc006835b09ca1c6c550875d0fe91b3e25c87d90b5f11fc66d416982d2294454e874d10fe1b3c4378faf0b5d05a626884b90fb22f8c0b492028b5f2a841ae867127cd00c60268031001a16bc13845f188f22a5a2d7c5af0f8900c602680310be2058454a88db090a2a5a2f8c271060b11fc54a403189c60584393827100621c0c3a9936f060a11e45ee841b0cee170613185f1080d0c1604285c080631c9c138830508f200c45ee430589a2481443983048e4f12e40a180ff26de202c3a98007010a17045ed840f21ce39e434685df101a23322e0c4b9240a02dc3b385c11f02030c393480b82861f6ca0c87fb2686080c05d85bf26a203f42d4811f25ee011c01343058456480c6a283048feb01cc54b47c588f211fc66a46cf8b56134454e8a510bca08ac8bf8f990816030c27188ac8b9715149a845bf839e4d4217ac41b04c60422018c41b09c6058426382630cee0bd486a85cb0b7e187401886ce85eb106c271816104c64d4417a90d48f5b174c20d84e302c2169613187330b4a47ea2f8c4e302c220542d2c0070a8910de1ae85a485df0d6c3ae42638be214d410180fd073a4da211cc4cb0bb61ec2030c23901590136026806104c630841779283084b17ac5d442ef809a01841318c2106e21f2c7c089412776470424382710d1a304c8a48c1884c70134030826305de29c41b887f50f1a121c53442ef809a01841318a71101629ca131c04d00c20bbc13184e302c223ec26886a30f5a2eda026c42500c21f140268437091629da212c04d00c21f1421b85eb02c21b641b884b91ef2109435184cf04e2448c2438bc0886f05842718a810db212e41a28f7906f22f1c3e6800d086d202e25b87408f8b1f140268061101600341b8809104e1202e1b882ad02c2138c3d647c58f8a0134030826387ba139400684e30db2058426585db206e0aec10691f7123e098a3e2c4b900c201343e2816109c61eb440587d9090e23ec5fc480b86e21e343fac48104e11f160b084e309721eb43ec87c48fdf2fec2428bf08f8b3de460647ad89960d749bb913128221d4c1cb82088b4b19f440e94110e39013603082ef009a146c048c48108fe2aaa026c5a509721d041a383790f9a1da402685ab09722974973919b015e2b1c0ed8091156917ae240851a8b4b05845658371090209c446d8487156d0bbe03082ef0a36169425b84cf068e034c12284810d0d1696240847f1a350bbe03082ef096e13a43a0840f272d15be9028c1085df0d141bc87d30f92134425c84e7081e3de45f9406180c20bbc2b785a5275e29822d2c06105de15bc9d7851b099e0d142d2836714fd169603082ef0ade4ebc28d81f50b4915be17780610a36133c35193af0ade0d1425c87ef26390bbe17787ad0bd6292c1a184b9263a103453347ad8c620bba2aac4cf24050bbe030837105de15545378a610e0603fc40e82710ec711e4534455585de01842aa8a7f0e060dc4271820728a609c42d2c47914f11556338835d0aaa296c115834525064f443e5810b24921ef22aac34506e206dc38180ff103a1eb413842ef80c20bbc212c4b9068a3de41bc8bc50f9a1da42d292e6878f08ac18242ef86e212e41a293d11ef2042c37182bf05de09c426784791d8a102c46483c717f10bbe37182bf065619c4176814302be011c0eb406180c20bbc212851b0ec61fd2212c06105de10945268a83072a3e94941442580c20bbc2128c2325422ea2212c37120ae1552177c4250a3600341ad825d05dd1d8e26786a285df133c2fe837109ca1c6c3ae84b905de)) (q (ReplayFast.packedGroup 6 0x1aca0f9c4d102be04a425c84e50e2a07cc03484e7102e20647c2886f228a20a2034c59d00d107ce88181f305d901a6205806908e90a061438280849b06848a7848104990e467f3847328624cf428092de85cb38bc8858eea8503137c7f38285280e12320bfc4e5004a217c2ff862102fe001c3c5417f86d2139438a82bd234a3bb40bf8005050218d47348dd505050a0600282bd06d219ac3fa82e504d20e4440282810ad10b9625784a505c91e2e15e91b30c5222aa359d25d235919968e08b5889db13b45b1464fa6fa166a314c1650c9d188614f85ff89ca00940c745698ad20702276d205148d0096980802485c70b8c87841c1a80e4984172410585060812012c02503121394082927f26da4b5c0ad871b279e4eac0e0821b0cca21ac4a782ec8033089c00c84ec83d307a411341058312041493f935f26da056c35981c10bfe0bb40e1821b264e18a22ffd35f03121fd431441c1a4fe04fc9af84e301ca0db420490cd1d7e3e3c3c58292820b06249e74025820a19c442a836d004a0704072927f09c64db418686e3275608f4160821b0bfd0096082867106ba062407282b10c421c0c2fa802490ab13840a187fb030e047c97782ec820b4b5c082462984e213948a3848108f212e48558f7917f5188631486210de521368e08a3a820b0624272871d26be20741ae86d90209160e549858324062f62420c413081a2ab2077c4d3072a03bc43786e089ff103427343b589fa13fc1da482995b620a456644ed89da1b5241dd42b24da2ff2082c4cb0dea041493f4029840a444c0144809869e12e40b547f58cfe19ac10d410582c204123a3c6d90e291136226846e8c27135c66145b1967e0e54574458399a2104c54943c7872a205207ec0fd00261c9c95981a081fb146c018827d0e4e004c07e81a1274a0f1c02d838d0e8e207468f43c789720eb402d42df869e08ac7d7886d10ea21dc3de87a30e720acc19c82df02d503f61aa805b03420e3428d8aeb273a0f1a009c58301fa1c9c0188853001a004c959800d083606ec3b4886f0c2647a49368d6b1f3e042c05785ab0c860fac2d882ec8c271fd49028ab7090e2b2a2dec48b17d1160e13e80fd0c26214c00684d30b0616f425c83ad156e127452a45838972160c40484851551202626992c70e7a023c2078d188b070eb424285831559184e39380fd04fa4e943c684b9001a134c40486130b7920260068613243a1d1e26992c70eea121c3b492051819184e1d692bc8b7b2acc41d8bf881fb1c9c13e803101f914fe2c386130c3a202207ec841001a16f4009c71126861d1ca0c84df083614fc10180130a4e04247ff83af01fa0faa2dec747097220843ec85bc908321040068355109a214c2ec86971d06481405b822b06a2190c3b3876d0f46093c0d1932b05d1213695988532411210642984b90bb21f6440a483d96aa1f6451b4829872a2b7a40acb53090e2cfa0fec76910de07f2047c353011d202e11591c68feb2ff42438c108fd729542438a5c8fd3029c01547c395d2121457346db96461214590469795e2121c57442d785ae121c2428b368d07106c1f3465d8186461c87245bd91222cfa2c1c07323ad12762d9835111510eb6209873c86770cec44f42d791f62ba213ec04d075a09f460a82a5009a298460f8413093a09f460a83ad05ae00c457a84d30972139c40c843f1846160c3e184210846306426386228b0700c40268af509a6298460f8413075a09f460a84b909ce206416b843f18461da493680b1032a16b41a9849d102e3e149588c1306c609142c185f2893b146c1d6c04d075a01345d48a610062013457a843789a6109690186db24090eb660d847f182d0b5e0268c2114c20b5c212427d809a2984018827c85af0134610803115ea48143b38f810902306c8e09295090e304c346865b183109f63028af4809b10dc0188727009a0a9413e82d7009a0d5428d83ad09ae11fc613427d85ae013426884b706aa146c13e84e7102e20647c0916125da2bda16bc04d09721fa428d85eb1016205426884d721ce139c34688171f0a451409490bf1866490c614404d8cba01342fe82d709a6127427c8a6917622534341840f188513e69dc84f90b630a9c881449d893a12145d7449d8cba013416b84d30e2201cc37e84850d1a1b449868a6685af2b842688a232406103c57d404d8cba1fac2d884d30dbe12dc16b8a4b176e2ec4209812309ce12743a3804d03410b5e26985bd05ae29bc2e0c40f18910b5e16b88d314cd16f61a984d3096e139c0778817103217043b4886f185e49b46b5824b05f116c641484d300e6475494a854f06a612dc48e8a4b176e104c2de85e109ce212c052926d23d217042d88037021e1fd4396869690531b7c24284790342299c2698745254d1fae32e8ae11606134416b8a228cbb0d543f487eb0e224e945dd882918ae49cc9dc89350cba00141998392905329cc21a88288a7f106ca0c853f21c920a625c91f90ed2134c901840b03764fea40ac413274a31a23f5c7e909a620549d287ea902b4e94539480b94e6490c53447f59756298c9508c2e8fd72eec20a8c688fd34e9458347e788f209c23d6c47f18691d4e1a28ec28d9f00d43694437806210dc58286cf17721d4c28d46cf94e2134c901840f189517ae23c851a886f17ac01884370d9e122c5d746cf8d9e) (q (ReplayFast.packedGroup 6 0x2407e8355126a11e42308bfc81ab0b2400480fd08fe135c5e640b3859200243938091a74a005604882c9001203f4018801481230b2400480fd009a120423f8091004a2aaa048c47f09022fc2012c82b25710056240847f166d0026272802500120054051818f2772070c0918677107e04941aa8365126a0b0415f809080d3139c2408c0d0826297200ac015004a1394034818e802b002401284e5002a490c0c74015801219f40918015024a4a349d9883f06560b0415f81c30123086c0719382805312dc25a8bfc80130094004809115d203bc059802901fe11e457540b3804a00240488ae901de00a423c848501da2baa048c0ef005219c4048870312a102460778029022e00241368091274a02cc1a280d5021e2f4206ac47909ae2f3a059cbdd08f22f7a048c4b901de00a408b84d300124e94048875309ce02cc5ea840d179902ce26984b909ce102c1a2802901de19c413680d50ece3dc4973810b015e0bb4265939a81232f745f18485039900a60aa80098052002425c80ef06ba024433887030de6187436b4091804a02447bc85d881230a7c591877d08f203fc5924029804a002425c80ef069e00a404880b301da047c59f8479168d047e1ae867127ce170c1da87df09a24a0c9e887cb02163e0437182c1017600d4369868d0df903b60e68b348167121459f84d1081a3b12048c029004a002407793a50db500a60128009097203bc272809106e2453c40a84cb0e3a1ec42e180ed0ada4a0c3e587d31f021f24a338029081a17bc2438b368123009400484b90efa453c1b285d9002a47e404884d10ece10547c08b5323822c72004c621023e09b416480b304da002208bc35d0db21e2c397410fa282035625c86050256065c17c40098c0a12e41a184d325064f443e587cd0226043c7c287691ede05eca158541001102ce30284b909a64a0c9e887cb0f9a3e143b48f6f02f650ac03180f9017202cc08b80d50e9e1d6a08fc0ef023e067c0e093a519c907062698415274a2a5a0cfc19f038233920cfc4d3082a4af208fc0ef023e11e40e3819f0972134c8fc92030ed24e943708cec838f03bc08f848509a610540e341cda83219c41ae87df076a4f9c2e180bb05b61b3a0e3d3a51529067e9d28a9c823f047c0cf81c18536005208fc4d3082a487a077c11f01de29540d5c48514a505fe1a9876910de4f6c0b540ef804a047c410862101dd05de2be914481df047c0778ab7090a2ab2077c4d301de2acc0a3c8d3154503be23c848500b603bc5544069853601a208fc11f0972051c0bb82c902fe2ff42428bf282ff134c1a9817f0826139c40b88191f0a1da443791e91f3e10ec49391450afa48fa0bfcbf9090a2fba0bbc605053e2f742428bda828f047c0a3829f097247e43b487671f0a134c901841302ee06849588479051232fa0bbc437023d051e25c91f90ece1da426992030c0a051c37081a0828f3e149588479194e0af445f411f804a1f0c2ff829f004a047c4788b54823f12e48fc877110f217fc14f8025254222442d8411d8d521e3a048c1e7270d005600a80690122048c106867d222a0bb2048c091257904168a28009247d024604884d3020a0a7c08e81552406103c2098d16823b0244082829f090e055424584d32406104c6814105a3621814048c015010a009434b82d7016e48143be876d053e1d6407b840f08262cd2034c015023a048c0348105012206840d583551a224c6a048c1050121047695e8105823a048c00a814702ee17fc1aa810525fa4c6c3218335023e1204741856f1f76334a0bbc147023a048c01292fd0c8605dc245896882ef3a0c5ab4147823a048c00a81470bfe0d5408292fd2636190c199817711b606820bbc48118222f5c3b98f9e828f0094578848b15cd04760a385ff020a05542698025084a04720aac7ef090e16f2082c355020a00520a3c069004a1df49048697240a1dc443c829f078d047e44f81a082331cb411a4105857a262203ec481215501a61b885fe80532c7c2438b18804f3f1ca164015804a139442f80270db20054034811f031e0d940bf8231005209fc17082e305ca209c379406982be188400a802709ca009442f818f00d205fc118807d028e037436c81fb0ac20a0c17282dd275901a636c82bd0b2e0e0c1188104802b009c36c84e5004a217c31080150246047c3c5818f27fa0464034865f1ffd046625c84d128ce205c40c8f810ed213b442692030cc90056013862102be00942688119002a1e3409484e5031e055425c817f0382102c034865f22060bb4334821b21ca030c0bb87750ef61da444284ed090e071c42641c1a8ce205c7c2914482ff00949fe415595aa121c56e401582521394012885f002a0ac41c181cd06ca207415f82870bbe416a08cc15f073205245c8402789ca009442f817f0c421c5401381190246047c0ab8029072204760d0914f08f2120426b8cc0823305fc27286210e2a009c0af802510be01f414080dd8b3a081203ec015039a00a415f807d02a9009e2ff836509ca009442f862102fe134401381190246047c0ab824d01c60e4486b84df0232047c07181231156059411e82930bf20a2c226859d257a0fcc4869203100e2d8a013c02502be07cc08e92fd0cfe19ac3fa8287028e0a0406e8293004e0cdc1d781c081bb109c06e8518850f00540aa81cd0662) (ReplayFast.packedGroup 6 0x15fc0a392b3167d051e209946681df005c0cb8019001203bc0a3817509a6081490292030ece103c7c28729053e310a0bac4b9161a48143b4881909a2139c20781ee828f12e45168ab7028e2acc38881f3041605d4a16420b89a621b443b8f851f021f2491f91d50c06139a0f9c0970341051e2698147156d03be0cb92b301de005c00c81f3040b134c20a9203081e340a0f9c8f1167d03be0cb8017003228b425c80ef25662aca077c4d315461034102409788fe2a8a00bc01700320024242848708f22cdc64381f3012d005e00c848508f2065c00480170e22082c0d0851101de233c7c28f81228a4a54094868d0da21b542c686890c6e4362077c00910b603ba105c197001200649598017890a11e41058017034207bc1118470802f12141058479002e05f4108822389a61d149c7421191e22cd2106cafb0fb22cd20bec75102fa2cc200bc5431042016c3b38f85228a04a43ed80168417321453b843d1615081e9598196840b139c10e810483e712d4269938f0ed2206437084e683df142c59c41e788f233920ecc45d22e907461a481a513590736169824e838f11e42408d2a838711e459f4097812e121c2458cfe83830694108419f80122f042438bc68333098c3cb9254832f0064147413b82760b0a0c8c87f0eea04aa02bc05701bd061e75a80d710d1055627f8105902e3e148a288190ed212e41a78809285602e407c8f85033204120a2c20b0167120405941399f0a3e04095c1d9228904861a282b5118d046e05784908203049c0b18100821f05141b488c1005503be53b9205177d020e263844f08a210ac1cf8186804b055c090811b030d006600c802502c2236c2904079898e05842708143084e11bc83687bf0dba425a00cc019004a03bc0418079081e043c0c4834b02562fcca298bdb28a22fc2095cbdb023f07f49964079831212e426784e7102e3e04041800900f2047c1a58481263a2f9208fc941178d01e625c84cf01de139c40c886f0ed2205c0418025098e00642fe800928a601e400f80b1023e35ac37286230a4a10843f885a30b721f0441b411f80122f240458be6810706240778019023e103c47d848119ba103c205802502c2514c66f8e830c86001c041411f8aaa03be25c80ef0256062408f412b82560624528412b801229341a584cf1d8903be0c480ef023f047c012814105860dac20581d7024704841cf914b10f9047e08f847f150d047e0488304822f2a840488a92821f4b5c01840ef831212e400c84cf004a139c40c935b0246514c0fe8aa0810703b427182630b950066267800900320624041811701de18fc087848119f103be0779301023d045e0918117024b1204563412389022a7a08bc4cf068a0d9c2408a7126022a42041c1890032133c22a80250106045c870811f17aa23ec656411f882a18c45e541178312002403c8019099e045c8708a8e822f045c5288aa111a62a5208bc367079a160c9808a72821f23eca288c0c81df12e420a87d90c622eb200cc4cf03120064077810f090233e420a8be4821f12e42678f790d46120460640ef8902024454f40198312009417984550012139400c82ac815b3b5422d8f5a8107058427185350db219bc7fa80ed0a8a043c7588321065a19e475e83c501de170c1ef8451017602b40ae81590766501c1948082821f1b6427181610cde03b42a2813f02ae0c3422880ef064a02b41ed86ef080d03be75e83d9078900660b084e30a6a0624072927f26da03bc38d836112a219cc00c821b073e10248628e5f12ce1b52077d36d24fe039427184c702c21b6433780ed08a20c341ce944307b60dd200cc1d10cc60db40c481610272056c89f908705620c642c5801881db04841cf8450816711fc68b40258166062401284d101da2f74901840f19a903b626884b901d900960778031069600940c480b314d2295454b92830456084c3e6879b15120acc1b59231257903be9af80258166009408780ef031200c41a584b9186e2f74268822b240a17343b382b3056a3e0465391530df9043e01280b301de06245ee84d1082a4b5c67240ef804a02cc0c48a96804b12e4059837104e2133c01280ed91f64ed42078be8804b03b40188345016629a452a9283045600943e587bd02820dac7f787a7104503b605980ed11f602449808bce81db02cc0489301151102ce25a80b309a203b49c7903b0ed2206423c84e7090a14840c48a950826062427091b119b6035466f40ed81da4d7c01840ed83121f9a059c0b309d600c2059c37108f202ca06ac703040d02ce9af827081233e6c8b04025951207bc111401586a20642004c4b905920024018828f06aa0b24004804d016608ac012801501fa133c018809101aa13e449a883d05660d4481e85cd14650356164800901fa11e423f802500622cba059c2c9001200c4272818f004a0b240048031144200941648015001203f4018804d0fb22bbc27c847915d1009625c82c900121c9c06a80b30592005400480fd009a03b423c8355057a24d40128461156d03b606a80150592002407e804d08f203b427c802509ae2a22076c2c9001203f423c835501aa02cc00a804d01da4ee449a81a3056608ac07783510f361ef43ba879f25624ae419c8a8e81df133c26b858281db0d54309802505be2aca06ac0d50592002401884e5031e0af405982c9002a))))) (q (q (q (ReplayFast.packedGroup 6 0x4e047804d0a1e013416480fd0012134c0098435234e179493c812f025a145c25c821d081a22c42c08aac8027002412282c9002603f402684d309ae469c2f2887f110a49e43bd8129025e48fc23c80cf116e2a2406280fb156d031600484e5275e3f0411c86690aae0f4c85f408f823603bc062817308f2314c0648c690b8212dc269808f09cd03262408c670ffe005a062c173023603bc25c841304fa134c27390e7109639e440b8819019203142f08f85228a117c3f883d70ed20d2ca2685410e6103be25c811b0e521dec44291d5019a45d49ef87750e7a103c0bd85e70bd2009c00b851b0d2a071c36c87ff01dd071e642886f1a320d343728d6b0a8207220bdc73d0e521dec44291d50bce17a4066917527be1dd44378027002e146c0068479038e1a5464789dd02f634b41a6821082f710fc302817c8237046c0b9847f14cd046e269811b14fe469c2f2888524f21dec0bd80d102e62284269812d08f229e400b858109022a0c3ff8a80823705cc08d822303b211fc55441d9896e0d3426991a70bca127443f92790a820762111cac90972210410e411b823612045638017087e1ffc54e84eb1565046e25c84d3234e21fc3b4821d0816005c26585db02360fb2108c6e50dce072632a81b5039107660ec812f04f107161ad86290f160af477691b30389082e2f580168413124400cc0af0031081e006801682e7146c00b40b382e602ca102c203267d01f622a84e500f907f62b0831483e709644ab906c83df066c94f41bf90463fba0ddc4cb09c63a2410441aba7921ba20cfc19b0da9065e11585cc83230ad411581a50f5d05fe1919416829f0af41ae814f0cf650920becce508f233b20bac35b126905561a58ec2826b115409a41518b1a14fa0a3c41b04c505161a58638807f12ec01f40a58b1a029202bc4e300ad04de96b81508257058c3bf411982c206fa083c27d1839009e122802681fb0b2407e4105820e0b1a030c0bd00c10136164804c81bf01247ce844100ea06147fa40d582c20ff2052c611087101de25d838680d3137c06a405782c2151200cc6d90575005e00b8069014a01dc00c806900ae005c01384d309722fcc04784e708262fbc0fe8190811f04e440b407780ae009c529401980ae00640138ae680d3015c00b80270db2227c5f58027002e065c92184b9256600642688069102e3e0402b8ae71f0a04aa02bc47f0232001c00b8027113e122c601402984ae037a013c029002e015c0138077240a1d9c0478017000e015c013802909a6065c03b8415256603be44f814480ef2aac00384810209009e02b8029032e005c00c924301de009c9028e830ece190c7c080770e22501203bd2050ece001c44f813902f9009e0148197002e015c92180ef0972002409b871100ee164c36a86d70d1a190c013929480ef29dc03b8a3c826f005c014819700ae490c0778aa910a60e540d0813910d903be55692050ece023e42981390341015e02b80170dbe03ba02bc1370052134c13b801700ae023c5654057840e015a09bc057032e0a9c01484d304ee002400b819724862a0c02b8711149201de0d3937880af015c014848b00ed041644f805a80ef134c13b84b9158e04dc26982770972055456340578052134c13b8017032e490c01484b909a62b2442084e7102e3e0400c8077020900a602b8029032e005c959808f90a61d3202bc19700520a9c00c8057146a023c59b40578012005c0d38197003200a4388805702324de45694119832e005c921801701df11fc052c8530341015e585808f144900a600c8057014a103401484b901de134490288d3146d00a600c8197002e015c052924300510296519808f881e1bb202bc211145500a624584d1082a28d200bc08f002e02945fe801915d2249c0048bc100522fec24080568053023c00b80091782295401480a500322ba420d8bfd032e1c4414f8bb10e5203343ba917510ae1a3436a8221059504464368d6a814b081c014c0170032023c5748a5509a600245e08bf9082604440148bfd075a139c1a680a5102e20642d68bc117fa21bc1a686e50ed22954493883b02d602d4058810d059e3e1491f81190f79044600b808f17f2065c047801714aa104c00c8ae909a600245e084b906960eb427388171032206c7c087690e6e05ac0b6810d022202c40a38bfb1f023e140cb808f002e2ec41b2801915d22954493923f23aa470439685e1179e08d42f9414789962ba438394570b564a540ba860a811f005c0a3817f033e023c242903b17e5023e0cb8009149a2f240478729053e09f20cfc20702ff05fc0a38017033e06ac26984b50fd607bc9c7419f802e05fc0cf41ab890e30320bfc147002e06ec0d584d3096a00245e48bc5149a104c273817f103106ee00b84b5028e06ec0d5c1ab096a134c9c787670ed211e47c28f81103205ec27a84e70186177c205841321ca30020f7c413240106ee0cb870706b2134c0048bc5149a104c273881b0e6e1bdc2d5860b1caa05d62b88d4a828f005c0a38019032e0024571903b25662bca0a3c019002e2bbc00c801700122b8c25a8a2108264e3c077c7691032519a00bc0ef002e065c00c8009028e05d40f792b309a6481490187670ed2102c09c81bb034107be0048019032e005c0778147040a05d607792bc828f28b425c8b0d240a1da43b8881910f2) (ReplayFast.packedGroup 6 0x40ec68040d9868e047a069c009192a2c3c26b8c6e819345f401540b1816240ac79a40b18c861af48158f36807f002463b8ce319ee00fc6554097801233d445c8ce2811f00245e18c0b16be2fda03ec00919ea31dc3288ce280e7002434288ba80c31b345ab404d89ba12c201dd2a30dc900d6004825a802f002401d4013801229b45588657001229645468a4306920642006c009018e2a6a004c013002e002414c8017001205cc26782450592013403084b70e820d1c00680d30d0d0036030804d02e6242400b817300120184026847909ca004c14b86df0e3612dc3a08237001a00d41b6807d06b62a443ae80fa80c301340b983450f3a01340308631002e00240098237001a00d41b6807d052e139411c8cd080c301341a281730f3a005c0048013046e003401a836d00fa0a5c27282391525013600b8009001a05cc009829709ca013436f84b70e3601cc030869d0902439c209817d05de33e2030c04d09ca005c0048013052e1b7c38d8073096e08dc006803506da01f40b984cf06b601846564073802e00240098237001a00d41b6807d02e60a5c1ad8a8522c212040398a9f0eba2a5a026c0170012004c11b800d006a0db403e8173052e12e404b808f19f601346584097802e0024009829709ca08e455040618826065427385ab1032226c3b4926d015e09ac002932501b20184186927e811f005c0048013052e139411c407d86b6097473581410d7e0fc4a094035802e00240098297051d009e36c812b0389005e01380130532005a013c09700fa12dc01a802702e6023c63c87410d0d023e0478173006a18c423f8c70811f01f401a8a7514fe13a42068a7680fb025c01a80b1011e005c07e807c8163005c03e803501fa2a0a047cca10c6231f203ec4d1006a004c1058a79191e01f420a8297178101f653c8c730c62323a01ac013002e0a5c01a8013002e0a6400b800d016203ac25c817308fe133c009807d01221814318815509ce023c9808cb680fb0d2c25c817308fe133c009807d098e336c20984e7102e20647c0813910de188c8b08b210dca129c0b48443194a0504041c643010501f625c8173099e004c0be807d0826139c40b8139019103ae0b9847f0026337c048860519764c0459c40b182e611fc00b8013052e005c0098aad152a0f3414c8aa8806b025c01a80eb0026005c0b9848108f2024405882990ffe03ee5448631197d02c60488013152212e40588299199d03ae08680350972004c00b800d05321ffc03ec17308f2329c07d817d009b1a7420990e6806b005c03e80350ffe004c00b829902e611fc23c80eb15661814980804c81d713443518aa2806b004c00b829902e611fc1af80eb0992189c75e866f0f0217140cd8eb90da6159c01a8cda81d71f140b9407d82e6005c009810d01d611e424084b900fa02c414c8d2a821b05cc24080170026470c075c29901f9025e04b801281934c049fb4097852e005a018c4d71509004e01880970026138c0b08123002d02d626381470116101a018c1730026062400b84cf012e004c01880b508f230dc62b80911f8a30a437e80c582821a3418a82a3026d02d604b83dd0025025e06480970062081c13880b50c6211fc62440b580621eb2058c4d10615025e018809714de29941e68a72812f05cc04b80fd002d025e018876281170f9c1cf811a8063032404580170a36025c062808b012e005c00984e302c200c409184b70fb2005c2d7851a8063022c04b84b70fb2004c01880170a3611e41a6802709a2079c4cd811709ce049443f88831f021da443787ab0c8a49b48f486e50dce1e6c05a80b101d604343248655046616e441b88030e3e17a40ee412589c61bfc37e91610bbe1a3465381090f0a0a8c6b24117869a205c40c8f8110de1bfc37e86e50dce17a42f386950caa154a04bc0170a36004c2688031012e0d041b3849b01221f2c3e68f810ed21bf423f84790d1a045c1ee82a3026e1e1465d4117802e003408b80fd1a31045e00984e30062058469684b90411025e00b851b0026138c0b0809708360f742e984790b4a33a204bc0170a36025c07e84b90fb233ea07ec4e50401025e25c87d903cd022e00984e302c2005c04580fd012e045c091c41b0ba6169208dc00700ad045e0098031002e146c04b809109a20d341b384b9151e05547f781410276139c070888d0816048a04bc0170a3611e404b40fd802e0c1428d408b802e146c240801309c61344018816101fa0d041b3811b08360f7404585d30e66045c0a3813b0b7d046e28d8ac9158e11e43ff8ab281fb005c5508a9f0ffe03ea045c4b9002e146c85380fb011611e455b408b8e061744827873f0cc2080c11d85870c56102c04540fb802e17c428d40ef839e012422840c98312004a062ce6303f21f3434a869908ae078c90985e710de1da41a9926d1f3e35ac2a080c48027004c9268016818b02c429284aa81674acc0c7408f881e2cd2026c1c30a35004e0b9804d002612e423f820c809b05cc0098a331446013451b84b7043a1034515404d802611e451680170ffe120451a4013811e00241ad804d01fa004c06287290ef6221423f84d7235e032428b80b3126a0af465b40b381663502064c7290ef6221423c877509ae46bc004835b197e34ac9d792ed1a590316009808f01fa002426b8a8f057a11e455981750249)) (q (ReplayFast.packedGroup 6 0x54c0c48331068a076481d8277247a25440de810b0b6e05aa0ded4190ff6050c0af82ed107e029402381d706560c84a0f40a58da60294368415383120cc41a283c50286138401b85e506ce125c1bc87cb0f9a3e043d387690df605b40b5868d015e042c836815302be0be41e3811511d609dc12682af043e15240de867103b1081e105821d0fae081a117c2770fae0be2116c34106e61f3c3b0421182c2132c84b90d483f707ec0e3822b0662005c13183490bfa0f6410882b3056a0c341b58fef2462030c18f8270842308ac81e84970b9907ee198801704c64d7c138927f260204a418682b51ddd07361a08122837b0d6c8d086590c8606f20dcc1b907a20f3c1dd8e3a837322f41ea83bf1eb1028689b93c300cb468c7ce93e6800312fc1bd8f6d0f9a190c43780010dad018e29992a8806f00dc519818b070d00de1c3818d006e0e1c54e834109b2018c56394511f0e01943eb805b02521a3428e8ab280c70e1c0318ac90e0a02820a2c2b5028a12f41ab837a814349a41c34037837213640e68ac702460e1c465889d068a2a3c43280651f0e1f2c346869102523e147c0805b247e147455984bd288218b43c780370142228c53741cd82460e1c04f81cd1591018e0318a9c839b018c0dcca9d031a0e1a031c4bf06a6232c1bc91a10cb21f2c3e685251f0a3e043b4926d23d200dc26c86fd23aa451491f854f0c5e168403180f9014206e20bbc55123a5052e0a5828106d21c1c0c8414b829633e43828cfa82971c4c3868d4081bb052c48b802a800b073414f840f000901663838132800b0a6c0e68383000a0a7c0994005840200141aa80591dda0bb406e867107060a7c0fd838681bb00141aa805905ce0acc176864301ba0a5c12681d906a20e0c25f82430dd221b412387bc80b30374085817700b20d541c193ac80b30d5414b829f000a0374108878b0402072c1c3836505c609fc11f805928924e9437581fa80b3057402c4211866a1b6436e8dc728920ba20fdc1dd07be15dc7a483a11e71037614b824d053e0e1c2d585b303b20d646ca4005853e103c14b800522ae472414f80dd049a0e1c2d981d902230d649f340dd800a0a5c8e483831e79001606e801703b20a7c1c38297049a08040029103034616cc6b588750f461cdc12980af07d6102c305857902e503761aa8d95000b005c0028189051d00162d5805d03960a7c14b91d1002214ec002836501ba00d417b84131fa207ec19b82850d4e044206ec5ab00ba072c14b829f070644541aa800509964e9437a82dd050603720fdc36505ee104c19b829304d207ea0e6c211039a0ed2108c383054a10820e6c29b048a0aac212838307020a6c1e280b7078a07343d28739042107361e2818907660734108d2a7086d073600b8107069208440d2824f045e08b418e84d90b560e543b3876b1f0a3e043da9145247e018c0e6873105aa190c37983ad09f64a542a786fe839b1dac3da8017020e0d2410881a5039910d63b6876b0f461ed40e64425884a072415283c5086a10de95983ac886b49941da4425870617f4210c0c707890a6e14d82a7031a103c1e240d7883213740f280d7080d105e20c84c3213a49aa20ac01b1cfe0792209c4fd2871103e1c180c6863f13547cb4265854a0c7c145813b0662103c209836b02823fbc06d81d701c205640af804304c9104e15d923f0eea1da49b8440f81863fbc15d80cd0532071a206c769068a02dc953869b04b10ff6887823486fb4a0c3e587cd0f4e178c1be43f3868a4ccc0be417788d200d20b4c87f110a45d43b4886f0ef6459c0bb4139884e222a075c17b01d605a2092c96f05ad048e09181251621048e09c8122801300243f643f1801214aa035c00900d5019e004806680a30024028405d801201721efc0090f0d0f6600486c08267002409940c78012031a1ebc00926e90f4e0048982879b002446143c780122a321e2c00914d90ed60048bb48767002458043ad801231921cac00912a90e460048a00870f00245604369801234f219cc0091a7d0cc60048a9a865b00246164329801231ba18cc00919690c360048caa8617002466643058012340217cc00915610bbe0048b3c85cb002465e42e18012338a16fc00918a10b6e0048d2685af002469442d380123422167c00919d50b1e0048d308587002459942c180122c6a15fc009161d0aee0048b26856300245a6428f801228c2145c00919ed0a1e0048cd885030024679427d801233d213cc009178509de0048a7c84d7002464a4263801231da12dc009193509660048c9c849b002452c423d8012302a11ac00917c108ce0048c06846300245fb42238012302210ec00916e508460048b6a841b00245b0420b80122dfa104c0091745081e0048b928403002452141e780122e220f1c009082d07760048ac283b3002456241c9801231820e3c009187507160048c62838700246924195801233220c8c0091a7505f60048b5082f7002468a41758012344a0b9c009154d05a60048c8282ab0024623414780122fb209cc009031a326209bc34f11bd04ae26c852310fe1dd494a81790d1a1722092c00903163262091c00918f2077c64c411b8da61c5a08bc009083233da029c0530fc10436262870509e500060009399270903f60cd878481f700246648d3d169a326481d84d71a4a236c1c640eb8012) (q (ReplayFast.packedGroup 6 0x6d4185803504b20ad406682a5047a3f643d4880a836b0c2c01a8259056a0a2c1a087d706e608b416b87cb1f0a1edc17e8129036a4a6c0be41b58d1a405434e8388827300d402b81b102720a94185833904b21a4c15a8209047a0d240da83ad04561ee20dac29f02730c2c1458139047a00d412c834106e61f2c1458341067206bc14c83ac82730ce401a82090516096494181390fa106c60ec80572566015c0d88331068a07741e3889d032a0a3a0d8c3c7119209dc15a870328a6024c12a82f8832b0cc41ef8191a3ce03ee26a804b00b5015e02b819501f60b1c8b088870e7606441bd8280832303ec163818900ae065426b82b0830321bc3d083510dd24e4412841198fe61fe40f18efa81f703ec02582b1006e046418d800505020de400b87cb0246152c3eb81c282330ac426c8037018e072402b819502320a0400b8123056a0c041a5814b052e12fc2e682328233015c0ca801702460ad41a0847a81f703ec01b80cd00960ac207dc04b0562136407d8281006e1d9400b81cc81f703ec063803681f7012c1b88119006e005c1b4804b00ae048c81d80fb0676070a08cc2b100ae065436f8037018e35b40a540578232015c0c74119806e031c02b82b10232048c0c08191000a033494d91750eea1a343488769071a4e3c32d81c28303031c1b1837100ae0ac408c812307221ae40a5800506964a6c06684a90eea45cc43785e70bd235ac7cf8525214619240da41038682040a02bc11902460d2c01b80c703120a041f883790db21f343b4938f03863fbc87980ed00ad046600b8036820702dc34d400d82060a040fd823503020464006833107b208e47e0913f0d8a3f0433084cb0f021e140f888b30175040e14081fb046a0604081811883030fc4198416f8096063a08ac01702290136261804c82a709c4346901482731e540e0817a81ab012c1384097869210d40b7408f8b12183203ec4f103d501ce1508201054a1de401b405d820e4e3c16f404b831601cc025815d031200fc047833107b2017403981390286138403e8096811f023c039c1531fde01740c4803f02724d7c1a280d5020e09dc12d832907b21a4c0c0807323ce02bc24b944081ab054c7f7803f26be060406a81c5065a1e0c16f40d5868a0ddc06a87cd091e0b9206ac34506ee1f2c3e681af0ed203520c0c1531fde00fc09c814309c2109c8369185075e06c4228844b021612cc31641539fae0cbc7f78189007e017427081610726054a025c1430096057a047c04b00ba04e401f935f02860624270808f078a041c1ec849b00fa1f3424782de81ab4e3c16d408f868a01740c4803f0272050c270816106ee1f343b4886f011e077413b8fbf271e06f2047c34506ee1f343b483d900fa106c03980af288249b425984bd07ce173c16b4073868a0ddc3e680732262103203ed06d230a1564228904907ea0ffc38c82b680e744c420d83eb0ba6023a025c18101c2036c0c4803f00ba0564039807d0096054a03ec189007e017406d80e102b2030c9af814301aa071c131807d05c213dc9c787670f4e2dda06ac189007e017406d80e102b201cc025c189007e042c06d80e102b206ec1ec813902861b64085862d0966035402592068377246417c405d8312017400b83310376124c1d3922a8377017401f8143078e0f7c0dd83a702bd06ee01f81dd26be06ec1e2405d831200fc02e8fd702ba0cac190801705d60cc40ee86431eda076494682f9091205ca02ec0850ff600fc9af81cf01360624164801700a2017419883c503ba0dec2bd87d10f2a083c0e981d5114e0f1a0dec1d912520be20ddc34506e61f2c7c093a90df6128c01b4193845e0cc20a9c263061a0b843c1827c829b125c7bc4139831200fc0c58143011a04e47eb832b06420cbc44f8f9d226e019417480728273062401f818b0286023427080db039e1fec217814d0e4a50241ff8153027201cc36c821080e71c640394153828602340e7842f28120ebc0a6803f02ba397431e86b081bb0f740dd403fa6be062401f80dd055d03fe2ea819281bb05840a180ff0312062c01f83f10e921b649af84e1099641e443d80dd02a6026c0af804b26ca176c1564153828603fc0c4818b007e0fc40b0874926be005c36c84e1099621ec080815f0132223415640dd811a019419081d680d31da49c78304807f062c07f801702864d7c01f836b09261aa423b8e4b128a42b406d80e107ea1c0c2c980dd01d6023404d802e807f01e40c580ff002e050c034870301d600fc0a986c90c32203434141538836081201fc189031603fc00b80690e06106c0a9935f000e050c2708161226e02347ff858d0da606f410382a30c2a435484b84b3007d045613182e120760a2a01fc0170416098c1708115007d082e00b8f79011d081e04e90e923bd06f60af8fa70fba089c712820682a701a40038703031603fc00b814309c20584362880d060e383429b868280d3062c07f801702861f6c9af818900d2106c0a981bd075214f41028287000205ea102c2051e2a0f3c78b420587920f0c79641bd89c205842c683e3101a38320a9c41b0da21b5c35083030b1a08ec10240ff81fe4d7c0c5815308ee25141fd870305f209dc81d81d881ff062c1e380ff00f20be207fd35f0316054c1e28189066206f407f870304ee084c9298789049906f60c584bd26be) (ReplayFast.packedGroup 6 0xc6201dc4190631004e44480128053005c001401380060a94063400f801e000c0098189002e0ca435c83d9061a17f41fb80248027003c35c8003002e004c1ec85fd004a00a4326826305f61354025826a80531ae4009800307b217f401286df0e32005c03c800f007e00a413884bf007500a62708143005100fe36f811505f6125c8d04029a0da167c8248f4680270624007c003002e003c15f82c1002600942fe8ef3018d004e1a58fbf07ee21b415d81af0009003e35c8003002e003c1e98329008200942fe93df0025003e6b68003019a1ae400780250bfa004e00283d8801f033406186b9002e1b7c035800f25ba21b2007cfbf020e24140694003879a004c0ee8059051e000c1e380290592003c25f835307be020a007c0290006003c02c801303b2207417c8025051e07741ef84d90dfa21fc44087690e6a00fc1a79037049900fe25e80aa8053004c02c800f00e6000c0ee83c704ee0a3c04a825703b1000e01f845500e6003c02c828f002607741e6800304ee00a40ec8095a56604ca001c00f007e01cc1b182f308aa016414783cd057a1184144800503b21da40a4878d029e1b6485f82f90d1a1aac35684bd252a45d405d888501a21dec8a285d7049a171400184a523b900fe039800f00b20a3c00981dd00b6025413b847d257e0be40ec84c906b21bd43218133054e0a9401f824c812b077404a846103b2207423e82f8812b135c1e3400f801e01ce02c818e801f001400981dd00b20a3c007827700e61d1c02b84d9234e21fc3b48095090605ca04ad38f012d01ce1e6870b03b2010695f8028801f01cc1e38059051e003c01b870b08c20762007c059051e01cc1e380410bfa004c1e687150bca0a248b992790ed20344067800f07320be2007c363057a04a418783130ad612f40b5810b022603e4390800f21660bc409a4041857a0d8c18d84d90bca49e4094830f0626074c346804080e70164147801303ba0bcc0028095014607641ef84d909ae469c8ba805b11021eec05282770f1a0be4059834f00e60932059c4bd234e220439a887f0ed202ae0b581730aea1b0a052c34b056a09bc45a40a38026016414780950bfa1b7c38a409780b6227c17c409585e607741e68025097e0d4c1ef8215010705a48ce4059812a016404140958106062419883450d7e1a340c8408383120cc41a28013032901660a080fb04ee06241988345002607740c9945102a6479a01fc24504ee08040d693788027004c0c4801300b20f1c1988345007d0166041833100260d1404a8013012e016441c808303ea064a04bc0830662016400981d9097e050412e827716be46847f780db01c20be43218159027603bc0af409581f6015c1b393010789020e0c4801280b3016404183c480b3004c07d805900ae09341a7818906ce0cc2041c0832602004a041c3c7049a004c0c4833125061f2c0258f8122c2016a02cc01300b206241988083053a025402d8141012e1afc0db868d03f2076204bc24d040209dc3eb81a505f2514c0d381d906fe3aba04ac3fb10e208ba041c01303120cc42fe81b1078e09341a780830736474c1c2809504964caa04ac34f02420dcc98782768107004c0c483310bfa06c436f83c701f609341a7832506c2479c7b6868d0d3a190c138941901490166126834f002606241e2824d06620df41e3803f9efa458401f8270808322bc3804013851e0f340c78125078a01040098057010601640ec40138836063c95981d9097e1c442fe804104ee04941e2828f09b20f3415382a50402093416581a504563b840f187f70ffa025c3ba8179247e025409480c303424d5423b84df04c217b40f98012812f12fc3b482cd24da4e3c2d580af03b60be204ac4d902f248fc096812f019e1c8c39880b9012d010609283c5031e0a3c26c83cd06aa4e940ec8083006e02541b182bd054a0a9c126822b0836028c3ba8179247e04a406190bf282601040d98d6500364d749f040a3897e1da40c091e924da16ac08580af260a0faa04ac18f079a0a3c09283c5274a076404180370e220d4c25f84d9078e0a9c1528201014609340ea82f9045602cc20d93b1012a016c422869d084617a42f380dd02310256a0c809509be4d0c101810923f60ec40554125831e09b400240dd8c8e0ae431940b38352194c2da88c4812b50640a886d526861a3418186a5017616a42ef8f9523b1020e25f849d04e5019e384809480c302cc04188250fae019c030806710a234ba041c08301670634033406183160182041cca3192212ec41283471066019a03cc34b068a098a012c02500ae01e40b083dd09c6037474491fb0c2a024a03cc0570166009602b8025010601e401ac03504b101e603c828b06720c2c3c182d7024a05f40b0945111b60e22092c079067222941854083804a0a9c02b40799cc20624730803504b20c2c145834101060eb41bd87cb0f9a3e043db8769271e0b5c03c838922ba1a7499482d8810700d4145830b1cc2096414c823d028a0b5c03c80910711009602b8209027206d414f830b004a00d412c828b07e60e243eb8124804b00d412c82b506da0624145834106e61f2c3e687d71f021edc3de87b305ae08a403c83890d3a0b6424c82ff0bbe04a40e98299052608f40c181d1004a020a0dac057036208241d683d7036a06ec0dec18902f906ee10483ad07ae)))) (q (q (ReplayFast.packedGroup 6 0x2e61e1800081670e3413891dd0341027e0638002812f3d84768847308ba09c40f081a0812710c410d40838c8203fa017c02f000101a6000859d005d01560c3821b1d690146262802880730474725402783720002005c2790446514411a400180720004005802700a2337c02a8b2101261b6414384c1152a01a438484f119b64f7c61a84dd10a6335c34891750186100c94385f90bee020c73f40698002002c934828680ab00040058811050d01460058001050e00e44288b20804f002c0008287004e062c59040398002002c0c58286804f002c0008cd5152a0a1c26c802719ae136c01c809300a2337c325800722ce40ec741886d18e22f6c7c28f8125224a6c8af84af016630d2028c00b0002009c66b8a9519aa12f4143803b19b64f7c61a84190aa21d9c8fc83f917b60d7411b85db1136025a01dc4db0a1900e60058001050e00e44088cde807300040058851050d009e0058001050e009c43f87750a51009e005800119aa00e401d8a95097a1da48fc83f917b60144049869122b245d466f80cd004e30d2028c00100161da41fc835b057a0a1c04f918319bd00e621184d900160004143869d256204c442287770bbe200423183a5088d002e0c68173081e063400582a703cd002e0c6800b00a206940b980b7069e0624161800526c24ba43cf400b8026051a000c0690002015400584bf1ef200e4573400b8002294c02a800b10b209ea02ac0b9155a00045f98fb906f21f2c7c08055029a1bf202ac0b900aa34640678c4d0bea002c20e83710182024c0008fb906f21f2c7c091af04e23e14349803b22ca2ce43af923e819f0dc4060809301722ab40008fb906f21f2c7c091af04e23e1494d804b1671030600584dd0172015468c88430015000605c8055019e346400080d1167213641a280c081a3058405c80cf00aa3464003800b0986174c1a283790f961f347c0876924ae013405780bf25ce125c25e86ff1a0e177c21585be819f0d1c1bc87cd10b2002a060c76505323132000c00101722ab402a8037001640ec1fb8aa312d6024a000c00b0002062c5154001818200ec00580b9155a015401b889d01261c3c00040c194ee0d6c05c8aad068e0af498840b98072002c1d580550016077c59a40b39f5600ea055c419082e0fb420a928681471b647e085db06be02cc1f6405580160dc42fe80a303fe02ac02a82ae81670f9c05f844500c902ae00580ab03be28aa055c00b068a0de43e5855101560d141bc87cd0ed21f2c7c0800b01664b9c9a980a3068a0de43e68769001602ac05992e7097a2cbc20c84dd0fa21d643e58f8106e2177c20380c301e618040e588db04e204348d78092816702bc05b926b0bb62b9a055c34506f21f34005806910b22ce2052d1af01a9028e051800b00d22b4c02a83710bfa0aba051c00b068a01a443287cb0f9a1f447c087690f421d6405180a509ba10640558a2b15ce4a048fc80b7165e125c0b383670dfe042c57d85df080e111c3a580c3082e03c42d5808504a6068c05990cd010e089a059d45b075e0302055c00b083213741b8805501aa002c9eb91af14ce2ebc04992810e0a20b462140a58ed20d140058859155a2ce45f9805523f2207c62640a390ca1f343e58f8100d2002c1b880a310b22ce402a8c4d27ae0352051c8650f963e0400583710a06176c04991af04e2028c05f926a8147002c81b84f10bb60d7c04bc4c307ce214c0324069868a224c00540398316002e005817300724c240bd403982e6002c05b805106820dc4003803907b20de47bc87cb0f9a125c25e8f810ed2040c37e86ff060a059c0aa868d0bbe19bc44f810b01da09c422890c3012210ac3cb803b01c60f6ca23810e807305cc005805100b2024ca28938105a6214c182400b80a2051c005817b06be00e402c809328a2126c16987cd0ed250449c783050cf2199c447403980a20d040b9837107b20de43e687ff00d1002e02883f701261b7c0b98017001600ec01c82d30d52196c0754039812e12fc36f8173002e1354075923d00a23f1437f85df0dfa1a341fb8093028e015c005803b0da23ae436986190b0e163495a80ba80170dc4005809104e1002e0288039060a12fc213862d2342042c00540978dbe05cc1b885fd07e1025626c8f851f02451437e91af02521a3428e827081272aac04a8cdd02ea0d140498d1706f21f2c3e685510ed2216459b8d1b00aa312c1b3849723f24b9c5f880af0fc9024e0ba8093166e025c5f8919110a2346a04bc09519ba05dc0ba4095831a05d2049c18b02e9020e201807501823f0400d906b1a860dd2035c4a12151016636f85fd00b2144c01240598b9e01643818083209e01ac95a80bb0b0e067a041c70300d60164959868f26ee0c8c19083250b5202ec0cd81ef062207b4154407386420c8c10c815b061d01ae33082c509421bc202cc06b0dbe17f428980250e06024c9bb80590d8e0c8c190876e80d71c0c36b886b0cda080a02cc66d03390106082833c807f44dca1d403b807632940c68318807700ec01f8cba80770c6401d8811197100ee35c803b179a01041bd87cb1f0246bc659831906be131427885db1f82154493583e7162e02fc29e844902c20194307813c808300ec81b8bcc80774a0c3e58f81235e32cc0208b17007619748c44041a5061f2c7c091af009632ca01fc86510c2) (q (ReplayFast.packedGroup 6 0x15c8b084d5022a4f5c194806901161bfc346938f027e03942ef82e5081243cc75f86d280d305c402b93d724fe022a029c05300d22a5a036c4d9250e15442ef87551f9e151c07b4069821e0b849508ce900d220446734069816e03bc3ea80c305c2030428f80e880a7062c1704021885e0082023c0d9083200e60a4803921f603640a48039011a3ff2022ce45019a390201cc0d9029203d4035803922fa0ec435481eb279a04c4096403981b203d403580450292040415e803900a6114c354923102fe011c01f815d026a1b2c10b405381b201ac0c6814901961c5c029835d02ba011a01cc1010072036407a842f005601ac21684a1105e023c029815d00e6011a029c2bd01b201ac0228149004e04d4232817f007d00e606c81010ada0af407a842f005601ac022818d09be052404e803902be01a4029802f0262193c03e846502fd014e0298449226e029c03692870112218a034c717014201a2080c04501ea128425684df020210bc01580d902921f8405381e508ca057c848831481fb2f1c80c8bfa81eb052430d80fd01ea0594081c163005503f693480d881eb0364277800720f1011632d814901b2109c30d84c128c204ec003909702ca00ac0ac804502bd0366001811302dd032e2ce80e1014a07f42ca40c581da036c05c8e30816b00f4770408f82621864120808e814b16740708fcc813f027c6ff80cf1ab1027e07680cd1ab902560248064810703fc028404789b648ac77684f1008e087c103407794ba029402d811914a201dc1a2808314aa000c04f8a2109b222743eb8a4f149a02545258367006e1c2452f928f22d1025604f8a2109b222543c7408394ba029402d811914a2000c041878d149a126c3e5809500962882041c0a500b602d400140778006029402d807714aa020c05aca5f031604ac510407794ba0464528808300ee297a041c119014a016c52e80b514aa2944001818b14421f5c44e8a4d149e3fb42b68082816b2944001881d149a062c510810709350296052811914a102963a18a5c813f062c001408b87660cb4005c189001501760b084e3083602d2005c00b0006027c13e83d900ba00a4131834b01160a2c25f8fbf023a21dc2e98739266205b2045c09f00060f6402e85cf1fde106c045400b814a000c04f837b0f9a00a403c804b04e21a2c08280c50016040c98081c4818b092402e40a5813e000c1ec805d06f61f2c7c080d9013e029419c409f8312032c02e809f00b2031413240cba602017401480790006027c07a80cb016e036411a40f5a602000c014809f00b208f414583ad081a09ea065c14106d612fc93687670ed21e9c3e68e63038e08d40df8196813f4c0402e80cb00060fc404f90f309920ab43c0835f0df217142b380fd033650da06ac1fb0469017609e812106d6035402b80030282062401483d926023fbc061809f00960e3402e80f509c61c6c36c895f02be03bc07980af01fe0fbc046810081eb021407780f480bb1d543ab8f810ed24f5c02e413d83120354826809e8243035404f93010312000c1ec84fd0a0e03f40f69138822b13548f340d5831202462fe8121004a00a40c7809104c60ca473187cb1f02012c8b082708123000c09085fd004a1b7c08a85fd024200940c7903b05ca024406a4121831e04f40a1812101a9050e0c78029000601e4981813d028a0dcc3e6876900ba4e3c081814307ba08c20a2c10501a904f6014800300b2050c25e813d04c63de4062827882870b5c17084bf1ef20314118413d805201e49c787690f9a0de40018059022904c609880e1211504e61a0834d0515044626183ec81c304442c780e10832027a088c2250a6604cc070c0e109e214bc299858501c314bc298858f0b221c54088871c8003000471980e11e95000600080d11c7104d6278802e826704cc7a980ed1c6d04ce05c80011c8504c6308859c818b48e40148345018a09640018fef07e2106c2e9808b06f2256c16b40c58096000c13883f1018a07e2094c397025100360e3800d031d044e089840e824b009c278812501c238f40678f5e825f136c7c28275247d02b6056845d08b23b3a096c06f004d024e071804d0126111a094c3e50c3200ba092ce4701ba38f2090c27d08fa0b8208ec3fd04f9041e04a87ca812f041c04b4113822604660c680028227063400440358a4e1f1a004c00902260b2415282a7006a0e0c775403588360b2a004c2a7006a0464152820d022606240048405000904660c482a7054a044c00481a5006a0d34002929b0eea1da443784bf24da51349c780af05a206ac1184113806a0014152802904f24a9c3b38f852536062415f4035a56600d415292b3047a0d241538209034a001405b93610f4a1ce43cf8f852856125c96381bc821f044c08c810f1645044e08983ab05dd044e08c8113164504660c682ee822728b459f811315d24a0c3e887590f963e041778f79016e125c37f85df250e030c07780f282270bbc34f810f96860d1c41a82ee8107020c35580fe82131594a01410788b6116476b410584c61a2c12d40018796000207dc579000103e61e4800081e3122400040ef88220002076c3d1000103ae241800081c30efc00040dd877a000206dc3bb0001034e1dc800081a30edc00040cf87aa0002066c3cf000103062ba80008117131c04540a186ba0282028c05127b9) (ReplayFast.packedGroup 6 0x1abc0ad815d012e0bb405880e100c101ae035809307ca01c2035c09300fa026c112806b203e02d204ed24701120bd204dc08b0126009c03e80910262026a03ec07d0121024e045803f013a0324049409d807e006c73f80ab012204a4050409380e6022c01f85d3017a02fc04480e9000e024c0b1802b00ea01ec04f8131080d024e05a8089012606647fa408b811602a401f8003000e214c04e80c5009e02f4066d37310f600241d8802a818b01a4016803f24ad02760548069007e00b492b808b013a01a473e94208173000c01740a9800601a4099805700d203a40018625005d012603c80a9007e032402440a980ea000c75f8185092a0c5c3698089000e1112024c049000601cc13880b90112035406c80f50186177c26a917301522d5205cc07301de022406a80d901ea030c2ef84d522e628dc054d195018d01260ad800304e202b4024856301b1012613880ad007e012404480d501b203d4037924721d2001c03984b10c761adc05485c7208102a6037803f07da02ac05e872b0d69026e044838b01b102669b9804f011d025601f806307cd024e047804d009e3ffc28084fd0bf610ca033c55b00090086033802080e3001c0008073008600fc06a83e700de1ad4297924701250006062800080d7156c06c406780ce034478b4067874a034c06e40219e4203e478940038042000c0208059809243a406a4041809243aa01dc03b019a019a01dc03b01b602e47a6403b80d63d42001c0030043018c07f400380c6026404d815b005a000ca048021061200ac05380d4800700fc0458059000e02640c29235005a00ec023809b02ba01cc03c808510a603ec04780df226e10bc23280af05da00ac36980b1014e02f438b8095067e022c20385df008201c45958cf901de000a020c3790f961f347c0876901fa04bc37f814d146900ee0238099013605740398079011600ec065806910a600b400380ff1ffe44dc0c28f9d0b3e0bb4818842f061200ac05480bd00820a741b740ff805a02d206ec0dd1e2503ee0458125020641e2035c0d11eb1019e06e80f91e9500e601c8793014a019c01c885300d615741f1859b04420bb2035c08b08da01ac30881ea807300e4045815708e61574226406d82ba00ba016c08b00da004c07d8035084e3aec9c68007005a0f840ae809e806b04ac2ea85db00da01cc083842d01fe01541d780d9043600d2095c08b007e0164009806d03ed049601f81650961029612f8004805b022c00280a50059041e01f801300da022c3c88007096221ec0b2861700560ebc002809f030a010c00540fb8a6e004c036808b007e0244375885325323fc4340842d201640c4002809e802701b40398079011603d4092810701f62cb45aa834506f21f344298769021e4e3c25e8b15025a004a07dc107024a022c07a806d00f216ac09787670f96211c4328cfb27be03bc620860b01f6214c5c18ce925020a545f34107825616ac1a984bf1ad61f8c083886c825f3e048ea81078bbe041a096d4190b8e1f6c1d7815b01b2156c013412b80f201b403980150b560e1200ac0151651049604580f500e601e42d58121823a35ac43c873b1cc6047e0738a28823b28dc5508119868a044e1bc811181821f2a036c08b0c3e0272001c06d000500860108002821b04440014097812e000a083c12f000500d601a80028127024c00140ab8156000a01dc03b000501ae035800280cf019c0014105a042000a026c04d0005040620b800281af035c00140f5821a000a074c8310005039e428800281cb1f8400140e1883e000a06cc447000503560f280028197210c00140c9905e000a063c54d000503062a88002816b161400140a1a50e000a04ed285000502469348002811f49ac001408b89b6000a044c4dd000501f6387800280f3063400140738316000a034c41d0005018e20c800280bb1c14001405989e6000a02bc4ef000500fe26180028053000c26e84c3073a0dd2012ced51d5602d47b340178006106426e8403051a111a00ac0170032005200bc0030bfa1b7c20c84dd098628a4003887b25422b9425f80170a9a214c7c09269021e1c5c81d8b0906b6506401f8333009a00942ef821b0df619d403140258006106426e8401250e119c04680e280332164001401595f2179443f884927ae469c37d80e7099a125c3468003098628a40778007002a181c43d8ae50b5649ac05f80bd0191005e00184c307d2161405785ab24ce51045964013a6de004c59692a115c9004e00183791ef21f2c3e6855110b22bca007c5dd001b14bc29b86d280173ff40014009824a000a002c59d01c21652001c003000a0024006818f000a17f4005801300490036006827d01b203ac167400d801a00142fe800f004a002c91c400f800a016400b8139001e003200bc00d002e001402c825900270d1c002800f823e0242006c18f000a0164005830d05160014048804b0342458443f886f1ad616ac02e4005881e00a4006818f000a03bc02b400580ae00a406a83f106be031c38e800b061a0584002804b09c60e348b084d510fe45fc3b485ab1d7a0b8400c9018800b00a4063801704c6004c13c806904b21c1c12d834f001e002c1b182bf09520012034c0170052098c00982792542015a014c0c72472012c1c6802906e201e4271804b00160de43e687690f963e041b8871d02e2))) (q (ReplayFast.packedGroup 6 0x404880070082018c01f8853006e00ec00b8003013e011c01680b9001201340479137075e119c84b842d0a2a013c0418127002a00140768019008a194400688a5003d00560008ee1004a005435d806e802b3aa4769803d1ec5004e0488079001e000401f80170bb601f405f809506be019442980eb0719003e35c8000801b2f740298022800301cc00783450002044c00740018002003c00a8345000a0de43e587d11f021d640068af1005200cc013849701861bfc2ef80a0801b003c00a8001068a0de43e687690f963e041b88091002e010456e803f0bb601f414a80af23fa2c12000c0630122003436486cb0002004c00e8157271a026404a401d80264364193805f112d0006007801500c6024400686c9000a0dc41388001015a15c404380a10bbe182424f884e800300340ad80430002024400686cb02b6055c02190c3085610a4035925d01a900360488063000e0074001804900420c5c03a800b012a39fc01882670019007602b8009013e00bc02880390da60074235844302bd00e622480390095014604f804c8097022402c403b80760292002c0ef000900de044887a806b022429a40339ef20012018c08924a900ae6a18004805302dc002402781e60012011c03b19c9007e01d8cbe803300ec091401780761c5a00ac00f002a018c04480f50032005c00f804101ce01ea00bc019002e00ec002838f18d1007e04480f500320a54073803b181e04449414019811200ec03180f516aa005e1a380192659005601d800f02322d4a007c0790076003c594803b0122039c0a5400f80f2005400b800f000a01049ef8b81052a30fa007c017002a003c002803b17ca02dc36c80ef00c64f7c06087d5187e1d543b380c301ee4a04050808519ce019c017809f0051005e044800f00c603d200ac00f16560174048400f801e2cb400a800504e213549508ae50082031c5688f81234e0a5457c401580760052007c00501ce045c9ef8c41002e000c09787670122015c0448007005a0104429808f012a2e0c43d8ce9226e02bc9cf804f097a07a4007801e802f00149ef8c41008203045c187550ece0a545f380b7026e042c07780050faa03dc061808501420354084815e801f00ac3cc80a7021900160118063001e00141ce85370a5e01b4228400f807602440318041004600c41b88037000e009c38b800f248a214c02d80eb148e0d1426a8367052a29c2007c08900c600fc00b40058122001402e85ab00620dc400781610241003e00380050046448c0074017a246028c05540058076008c018837101221c5c36c80630bb61bac03b834300660134861815d00fe005c002809e806700ec018837101221c5c2ed807706861bac0118063085210ac02a8033073e038c03f4033801600cc22840278046001c44f800f80b601cc048805d0062022c007804100620dc414a811d01ce287a007c031068a016c01f80ab001a1a3408a400d80760224048805d08260bdc031800d001e086c86e91ef080d008e013804b00460224031803f000600d404a808f017e02f400380cc80470224031803f000600d49228095011e04049c9804f0806008c28281270073119c0af4027811200ec02580270122018c0188371007e00d49228095011e04040278403000e14549b9909700a2046a013c09100c6000c3fd8035011e02fc05e802b22fa0ec401386c90071012e039808900c6016c025810f00c203d423e8a3480c300ec01880910082287c0308a2109aa00dc51b834706ce288c0208295143d018601d84d5006e0d0c94181150d160d9c3e6868d0d3a28d4511886f144e01741d18813146d012e018809101821f2c941804b00ee039c02e8a5e809700c406087cb01023f042ed80950a2a023a018c079009600c402d80eb153d012e048807900ba02345504031808e00fc03c8063000e00c4138804b113e00b45148a9700fa025406080e7097a02bc28a8767154250ac7e08a50806301e40188060811b01cc08f408b807600dc04585e51446039c539408b89aa1bfc443873b01030dc4731811c80ff00ec039802d071a035c06193950d1628d2014c06300510076232801c80fb018c1f6407b80762e9a000c0d900c60224201803f004e00049cf83ed051a169a035c0d900c60224201803f004e00042ad853300d602ec86e83ec80df033c720406b809e1fa202fc08d26e50166805853d0962111402f404183fe022402c806f008201fc03e801100f60284040806b00e314e41e0406b80de01640ff808900fe01040358063007e01c41f6408180c602242808fff013e14d203fd08d0196453203ec091000e07fc02c806f0082018c01f803b229a027c026807d07da41ac01690851cfe142402f839f0f2e44e203ec06f00b207fc020803b229a01ac038c5bb1c4901be031803f03fe02541f4803b00f2433a02cc0d900c600fc0ff806f07da0164296802680b307fc0378059001501be03180d500de02540008267072d01be031807301aa01c4013806f002e1ad2038c03b01b214cc2ad859880d707fc0358d650102018c044880f10ce0a14872406b81aa0a4406c401da4fa00748e640058abe0012034c07904e101860398a28807701a401d803f24ae187c048404380fe3afa01dc09b012600ec082806f013900ee045809300d600ec01f83e50166026c021807d1f3a3ffc89b850109fa) (q (ReplayFast.packedGroup 1 0x1cc00280f1021d0016000885301d601a2001c013000201e400182710ae600fc055806301aa028473f8011003601d400580e5005600d40384003801e) (ReplayFast.packedGroup 0 0x10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37262 : (runProg 6 (evenMask 217) (s37262,get4 s37262 0) p37262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h28 h31 h44 h63 h64 h72 h76 h80 h88 h92 h100 h102 h103 h108 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s37262 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z992,Z4693,Z992,Z992⟩,⟨(R u103 (R Z2024 u101 101) 103),Z5495,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨Z2843,(R Z6626 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1177 88),(R Z4835 u72 72),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u44 Z2248 44),(R Z5611 u100 100),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2993,(R (R Z7120 u28 28) u92 92),Z2993,Z2993⟩⟩,⟨⟨(R u65 Z441 65),Z4247,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1383 u28 28) u31 31),Z5230,(R (R Z1383 u28 28) u31 31),(R (R Z1383 u28 28) u31 31)⟩,⟨(R u113 Z2508 113),(R Z5769 u100 100),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u63 (R (R Z3237 u31 31) u61 61) 63),(R (R Z7584 u28 28) u92 92),(R u63 (R (R Z3237 u31 31) u61 61) 63),(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩⟩,⟨⟨(R u80 Z758 80),Z4491,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5370,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨Z2652,(R (R Z6192 u28 28) u92 92),Z2652,Z2652⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3764,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1028 88),(R Z4769 u72 72),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2083,Z5518,Z2083,Z2083⟩,⟨(R u88 Z2882 88),(R (R Z6830 u28 28) u92 92),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3997 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1238 88),(R Z4857 u72 72),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u109 Z2314 109),Z5648,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3028,(R (R Z7244 u28 28) u92 92),Z3028,Z3028⟩⟩,⟨⟨(R u76 Z500 76),Z4318,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1484 93),(R Z5258 u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2525 49),Z5840,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3318,(R (R Z7699 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4528,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u102 Z1757 102),Z5409,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2682 49),Z6392,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3820,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1088 93),(R Z4793 u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2170,Z5540,Z2170,Z2170⟩,⟨Z2942,Z6860,Z2942,Z2942⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4026 u72 72),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1287 93),(R Z4894 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2356 109),Z5690,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u44 Z3066 44),(R (R Z7343 u28 28) u92 92),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u76 Z544 76),Z4364,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1501 29),Z5295,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2558 113),Z5869,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3352,(R (R Z7728 u28 28) u92 92),Z3352,Z3352⟩⟩,⟨⟨Z923,(R Z4572 u100 100),Z923,Z923⟩,⟨Z1828,Z5436,Z1828,Z1828⟩,⟨Z2764,(R (R Z6510 u28 28) u92 92),Z2764,Z2764⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1134 88),(R Z4813 u72 72),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2209,Z5577,Z2209,Z2209⟩,⟨Z2973,Z7054,Z2973,Z2973⟩⟩,⟨⟨(R u103 Z344 103),Z4203,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1350,Z5208,Z1350,Z1350⟩,⟨(R u109 Z2421 109),Z5732,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3175,(R (R Z7514 u28 28) u92 92),Z3175,Z3175⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4414,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1552 u78 78),Z5322,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2605 113),Z6020,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3424,Z7794,Z3424,Z3424⟩⟩,⟨⟨Z959,Z4660,Z959,Z959⟩,⟨(R u102 Z1967 102),Z5459,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2789 63),Z6546,(R u63 Z2789 63),(R u63 Z2789 63)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3730,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1010 u24 24) u28 28),Z4698,(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z5500,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6700 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z148,(R Z3895 u72 72),Z148,Z148⟩,⟨(R u88 Z1182 88),(R Z4842 u72 72),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u44 Z2256 44),(R Z5615 u100 100),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z2997,Z7174,Z2997,Z2997⟩⟩,⟨⟨Z455,Z4260,Z455,Z455⟩,⟨Z1403,Z5236,Z1403,Z1403⟩,⟨(R u113 Z2512 113),(R Z5774 u100 100),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3304,Z7601,Z3304,Z3304⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4496,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5377 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2661,(R (R Z6250 u28 28) u92 92),Z2661,Z2661⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3771,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1042,(R Z4773 u72 72),Z1042,Z1042⟩,⟨(R u109 Z2115 109),Z5525,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u88 Z2886 88),(R (R Z6835 u28 28) u92 92),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4002 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R Z1248 u72 72) 88),(R (R Z4864 u72 72) u100 100),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R u109 Z2320 109),Z5657,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3035,Z7266,Z3035,Z3035⟩⟩,⟨⟨Z512,Z4342,Z512,Z512⟩,⟨(R u93 Z1488 93),Z5264,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2530 49),Z5845,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3323,(R (R Z7703 u28 28) u92 92),Z3323,Z3323⟩⟩,⟨⟨Z896,Z4534,Z896,Z896⟩,⟨(R Z1787 u39 39),Z5418,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2731 u101 101),(R (R Z6408 u28 28) u92 92),(R Z2731 u101 101),(R Z2731 u101 101)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1102,(R Z4797 u72 72),Z1102,Z1102⟩,⟨Z2182,(R Z5547 u100 100),Z2182,Z2182⟩,⟨Z2953,Z6888,Z2953,Z2953⟩⟩,⟨⟨Z305,(R Z4032 u72 72),Z305,Z305⟩,⟨Z1307,(R Z4899 u72 72),Z1307,Z1307⟩,⟨(R u109 Z2361 109),Z5698,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3083,(R (R Z7350 u28 28) u92 92),Z3083,Z3083⟩⟩,⟨⟨(R u76 Z548 76),Z4378,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1505 29),Z5300,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2577 49),Z5976,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3373,(R (R (R Z7732 u28 28) u64 64) u92 92),Z3373,Z3373⟩⟩,⟨⟨Z930,(R Z4580 u100 100),Z930,Z930⟩,⟨(R u44 Z1832 44),Z5441,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2771,(R (R Z6518 u28 28) u92 92),Z2771,Z2771⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3866,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1140,(R Z4819 u72 72),Z1140,Z1140⟩,⟨Z2232,Z5582,Z2232,Z2232⟩,⟨Z2979,Z7060,Z2979,Z2979⟩⟩,⟨⟨Z354,(R Z4215 u100 100),Z354,Z354⟩,⟨(R Z1355 u92 92),Z5215,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u80 Z2470 80),Z5736,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3183 u61 61),(R (R Z7520 u28 28) u92 92),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4442,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1590 93),Z5334,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2615 113),(R (R Z6060 u28 28) u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3452,(R Z7816 u64 64),Z3452,Z3452⟩⟩,⟨⟨Z968,Z4667,Z968,Z968⟩,⟨(R u102 (R Z1972 u101 101) 102),(R Z5466 u100 100),(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨(R u63 Z2805 63),Z6560,(R u63 Z2805 63),(R u63 Z2805 63)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1015 u24 24) u28 28),Z4704,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z2049,Z5506,Z2049,Z2049⟩,⟨Z2871,(R (R Z6753 u28 28) u92 92),Z2871,Z2871⟩⟩,⟨⟨Z164,(R Z3982 u72 72),Z164,Z164⟩,⟨Z1193,(R Z4846 u72 72),Z1193,Z1193⟩,⟨(R u44 (R Z2266 u12 12) 44),Z5635,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨(R u63 Z3005 63),(R (R Z7216 u28 28) u92 92),(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R u14 Z476 14),Z4293,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R Z1408 u92 92),Z5243,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2516 113),(R Z5779 u100 100),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3308,(R Z7629 u64 64),Z3308,Z3308⟩⟩,⟨⟨Z830,Z4506,Z830,Z830⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5397,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2669,Z6276,Z2669,Z2669⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3794,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1056 29),(R Z4779 u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 Z2128 109),Z5529,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u49 Z2908 49),Z6839,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u14 Z249 14),(R (R Z4009 u72 72) u100 100),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u88 (R Z1253 u72 72) 88),(R Z4884 u72 72),(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,⟨(R u109 (R Z2328 u101 101) 109),Z5661,(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨(R Z3047 u127 127),Z7310,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z531,Z4350,Z531,Z531⟩,⟨(R u93 Z1493 93),(R Z5271 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2550 113),Z5853,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3327,(R (R Z7710 u28 28) u92 92),Z3327,Z3327⟩⟩,⟨⟨Z901,Z4542,Z901,Z901⟩,⟨(R u103 Z1809 103),Z5424,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2745,(R Z6446 u64 64),Z2745,Z2745⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3835,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1117 u24 24),(R Z4802 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z2186 u108 108),Z5567,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2962,(R (R Z6948 u28 28) u92 92),Z2962,Z2962⟩⟩,⟨⟨Z317,(R Z4038 u72 72),Z317,Z317⟩,⟨Z1327,Z5197,Z1327,Z1327⟩,⟨(R u63 (R u45 Z2385 45) 63),Z5703,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R (R Z3101 u92 92) u108 108),Z7367,(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨Z555,Z4396,Z555,Z555⟩,⟨(R u29 Z1509 29),Z5305,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2587 49),Z5990,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3385,Z7742,Z3385,Z3385⟩⟩,⟨⟨Z934,Z4649,Z934,Z934⟩,⟨(R u44 Z1836 44),Z5448,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2775,(R (R Z6526 u28 28) u92 92),Z2775,Z2775⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1161,(R Z4823 u72 72),Z1161,Z1161⟩,⟨(R Z2238 u108 108),(R Z5598 u100 100),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2985,Z7086,Z2985,Z2985⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4228,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1359 u92 92),Z5219,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u80 Z2481 80),Z5741,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3205,Z7533,Z3205,Z3205⟩⟩,⟨⟨Z724,Z4451,Z724,Z724⟩,⟨Z1606,(R Z5342 u100 100),Z1606,Z1606⟩,⟨Z2628,(R Z6100 u64 64),Z2628,Z2628⟩,Z3458⟩,⟨⟨Z980,Z4676,Z980,Z980⟩,⟨(R u103 Z2008 103),(R Z5470 u100 100),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u103 Z2819 103),Z6570,(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1021 88),Z4715,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u103 (R u102 Z2058 102) 103),Z5514,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨Z2877,(R (R Z6807 u28 28) u92 92),Z2877,Z2877⟩⟩,⟨⟨(R u76 Z175 76),(R Z3989 u72 72),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u88 Z1231 88),(R Z4853 u72 72),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u45 Z2298 45),Z5643,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u63 Z3016 63),(R (R Z7238 u28 28) u92 92),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u76 Z488 76),Z4300,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1412,Z5251,Z1412,Z1412⟩,⟨(R u113 Z2521 113),(R Z5784 u100 100),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3313 u127 127),(R (R Z7694 u28 28) u92 92),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4516 u100 100),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1736,Z5403,Z1736,Z1736⟩,⟨(R Z2677 u100 100),(R (R Z6360 u28 28) u92 92),(R Z2677 u100 100),(R Z2677 u100 100)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3811,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1076 93),(R Z4785 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z2151 44),Z5536,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2928 113),Z6848,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u14 Z264 14),(R Z4022 u72 72),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u29 Z1267 29),(R Z4889 u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5669 u100 100),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3052,Z7318,Z3052,Z3052⟩⟩,⟨⟨(R u76 Z539 76),Z4356,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1497 93),(R Z5275 u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2554 113),Z5858,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3337,(R (R (R Z7722 u28 28) u64 64) u92 92),Z3337,Z3337⟩⟩,⟨⟨Z908,(R Z4564 u100 100),Z908,Z908⟩,⟨Z1821,Z5428,Z1821,Z1821⟩,⟨(R Z2757 u38 38),(R (R Z6498 u28 28) u92 92),(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z3574⟩⟩,⟨⟨⟨Z88,Z3843,Z88,Z88⟩,⟨(R u88 Z1122 88),(R Z4808 u72 72),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u44 Z2197 44),Z5572,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2967,(R (R Z6990 u28 28) u92 92),Z2967,Z2967⟩⟩,⟨⟨Z340,(R Z4044 u72 72),Z340,Z340⟩,⟨Z1332,Z5203,Z1332,Z1332⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z5712 u100 100),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7490 u28 28) u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z593 76),Z4403,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1530 93),Z5315,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2591 49),Z5998,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3395,Z7770,Z3395,Z3395⟩⟩,⟨⟨Z953,Z4655,Z953,Z953⟩,⟨(R u102 Z1962 102),Z5452,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u102 Z2779 102),Z6534,(R u102 Z2779 102),(R u102 Z2779 102)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1170 u24 24) u31 31),(R Z4831 u72 72),(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨(R u44 Z2243 44),Z5604,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2989,Z7098,Z2989,Z2989⟩⟩,⟨⟨(R u1 Z408 1),Z4240,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1376,Z5224,Z1376,Z1376⟩,⟨(R u49 Z2499 49),Z5747,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3209,(R (R Z7579 u28 28) u92 92),Z3209,Z3209⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),Z4463,(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z5360,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,⟨Z2647,Z6138,Z2647,Z2647⟩,Z3464⟩,⟨⟨Z985,Z4683,Z985,Z985⟩,⟨(R u103 Z2013 103),Z5490,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2832 103),Z6588,(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3725,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z993,Z4694,Z993,Z993⟩,⟨(R u103 (R Z2025 u101 101) 103),Z5496,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨Z2846,Z6664,Z2846,Z2846⟩⟩,⟨⟨Z139,Z3884,Z139,Z139⟩,⟨(R u88 Z1179 88),(R Z4836 u72 72),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u44 Z2250 44),(R Z5612 u100 100),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z2994,(R (R Z7122 u28 28) u92 92),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z446 65),Z4248,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1386 u31 31),Z5231,(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u113 Z2509 113),(R Z5770 u100 100),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3301,(R (R Z7585 u28 28) u92 92),Z3301,Z3301⟩⟩,⟨⟨(R u80 Z759 80),Z4493,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u88 (R u80 Z1652 80) 88),Z5371,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨Z2653,Z6212,Z2653,Z2653⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3765,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1031,(R Z4770 u72 72),Z1031,Z1031⟩,⟨(R u45 Z2084 45),Z5519,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2883,(R (R Z6831 u28 28) u92 92),Z2883,Z2883⟩⟩,⟨⟨(R u1 Z200 1),(R Z3998 u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1240 88),(R (R Z4861 u72 72) u100 100),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u109 Z2316 109),Z5650,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3029,(R (R Z7245 u28 28) u92 92),Z3029,Z3029⟩⟩,⟨⟨(R u76 Z501 76),Z4319,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1485 93),Z5261,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2526 49),Z5841,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3319,(R (R Z7700 u28 28) u92 92),Z3319,Z3319⟩⟩,⟨⟨Z883,Z4530,Z883,Z883⟩,⟨(R Z1762 u100 100),Z5410,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2687 49),Z6396,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1091,(R Z4794 u72 72),Z1091,Z1091⟩,⟨Z2171,(R Z5544 u100 100),Z2171,Z2171⟩,⟨Z2946,(R Z6862 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z300,(R Z4029 u72 72),Z300,Z300⟩,⟨(R u93 Z1292 93),(R Z4895 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z5691,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7344 u28 28) u92 92),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z545 76),Z4371,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1502 29),Z5296,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2574,Z5954,Z2574,Z2574⟩,⟨Z3357,(R (R (R Z7729 u28 28) u64 64) u92 92),Z3357,Z3357⟩⟩,⟨⟨Z924,(R Z4574 u100 100),Z924,Z924⟩,⟨(R u44 Z1829 44),Z5438,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u102 Z2768 102),(R (R Z6512 u28 28) u92 92),(R u102 Z2768 102),(R u102 Z2768 102)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3855,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1135 88),(R Z4814 u72 72),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2215,Z5578,Z2215,Z2215⟩,⟨Z2975,Z7055,Z2975,Z2975⟩⟩,⟨⟨(R u103 Z345 103),Z4206,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1352,Z5209,Z1352,Z1352⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5733,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3176,(R (R Z7516 u28 28) u92 92),Z3176,Z3176⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4416,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1580 93),Z5324,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2612 113),(R Z6026 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3425,Z7805,Z3425,Z3425⟩⟩,⟨⟨Z960,Z4662,Z960,Z960⟩,⟨(R u102 Z1968 102),Z5460,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2792 63),Z6548,(R u63 Z2792 63),(R u63 Z2792 63)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3732,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1011 u24 24) u28 28),Z4699,(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨Z2030,Z5501,Z2030,Z2030⟩,⟨(R (R Z2866 u24 24) u64 64),Z6704,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z160,Z3947,Z160,Z160⟩,⟨(R u88 Z1183 88),(R Z4843 u72 72),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u44 Z2259 44),Z5632,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z2998,(R (R Z7204 u28 28) u92 92),Z2998,Z2998⟩⟩,⟨⟨Z459,Z4270,Z459,Z459⟩,⟨Z1404,(R Z5237 u100 100),Z1404,Z1404⟩,⟨(R u113 Z2513 113),(R Z5775 u100 100),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3305,(R Z7604 u64 64),Z3305,Z3305⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4498,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5378 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2663,(R (R Z6252 u28 28) u92 92),Z2663,Z2663⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3773,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1044 29),(R (R Z4774 u72 72) u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2116 109),Z5526,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2887,(R (R Z6836 u28 28) u92 92),Z2887,Z2887⟩⟩,⟨⟨(R u65 Z232 65),(R Z4003 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R Z1250 u72 72) 88),(R (R Z4865 u72 72) u100 100),(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,⟨(R u109 Z2321 109),Z5658,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3041,Z7270,Z3041,Z3041⟩⟩,⟨⟨Z524,Z4345,Z524,Z524⟩,⟨(R u93 Z1489 93),Z5265,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2531 49),Z5847,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3324,(R (R (R Z7704 u28 28) u64 64) u92 92),Z3324,Z3324⟩⟩,⟨⟨Z897,Z4535,Z897,Z897⟩,⟨(R Z1788 u39 39),Z5419,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2734,Z6412,Z2734,Z2734⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3829,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,(R Z4799 u72 72),Z1105,Z1105⟩,⟨(R Z2183 u108 108),(R Z5548 u100 100),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2958,(R (R Z6890 u28 28) u92 92),Z2958,Z2958⟩⟩,⟨⟨Z306,(R Z4033 u72 72),Z306,Z306⟩,⟨Z1315,(R Z4901 u72 72),Z1315,Z1315⟩,⟨(R u109 (R u102 Z2363 102) 109),Z5699,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3089,(R (R Z7351 u28 28) u92 92),Z3089,Z3089⟩⟩,⟨⟨Z550,(R Z4381 u100 100),Z550,Z550⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5301,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2578 49),Z5978,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3375,Z7733,Z3375,Z3375⟩⟩,⟨⟨Z931,(R Z4582 u100 100),Z931,Z931⟩,⟨(R u44 Z1833 44),Z5443,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u102 Z2772 102),(R (R Z6520 u28 28) u92 92),(R u102 Z2772 102),(R u102 Z2772 102)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3868,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1146,(R Z4820 u72 72),Z1146,Z1146⟩,⟨Z2235,Z5584,Z2235,Z2235⟩,⟨Z2982,Z7082,Z2982,Z2982⟩⟩,⟨⟨Z357,(R Z4216 u100 100),Z357,Z357⟩,⟨(R Z1356 u92 92),Z5216,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u80 Z2471 80),Z5738,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3195,(R (R (R Z7521 u28 28) u64 64) u92 92),Z3195,Z3195⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4446,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1591 93),Z5335,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2616 113),Z6070,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3454,(R Z7847 u64 64),Z3454,Z3454⟩⟩,⟨⟨Z970,Z4673,Z970,Z970⟩,⟨(R u102 (R Z1973 u101 101) 102),(R Z5467 u100 100),(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R Z2810 u39 39),Z6564,(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3741,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1016 88),Z4710,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2050,Z5509,Z2050,Z2050⟩,⟨(R u88 Z2873 88),(R (R Z6768 u28 28) u92 92),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R Z165 u12 12),(R Z3984 u72 72),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1200,(R Z4847 u72 72),Z1200,Z1200⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5636,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R u63 Z3006 63),Z7217,(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R u14 Z477 14),Z4294,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R Z1409 u92 92),Z5244,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u113 Z2517 113),(R Z5780 u100 100),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3309,(R (R Z7688 u28 28) u92 92),Z3309,Z3309⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4507,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,Z5398,Z1712,Z1712⟩,⟨Z2672,Z6280,Z2672,Z2672⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3797,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1057 29),(R Z4780 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2133,Z5530,Z2133,Z2133⟩,⟨(R Z2916 u61 61),Z6840,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u14 Z255 14),(R (R Z4011 u72 72) u100 100),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1254,(R Z4885 u72 72),Z1254,Z1254⟩,⟨Z2329,(R Z5666 u100 100),Z2329,Z2329⟩,⟨(R Z3048 u127 127),Z7311,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R Z534 u12 12),Z4351,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1494 93),(R Z5272 u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2551 113),Z5854,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3328,(R (R (R Z7711 u28 28) u64 64) u92 92),Z3328,Z3328⟩⟩,⟨⟨Z905,Z4543,Z905,Z905⟩,⟨(R u103 Z1810 103),Z5425,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2749,(R Z6448 u64 64),Z2749,Z2749⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3837,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1118 u24 24),(R (R Z4803 u72 72) u100 100),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z2188 u108 108),Z5568,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2963,Z6953,Z2963,Z2963⟩⟩,⟨⟨(R Z322 u39 39),(R Z4040 u72 72),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R Z1328 u28 28),(R Z5198 u100 100),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u45 Z2386 45),Z5705,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R (R Z3102 u92 92) u108 108),Z7371,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z557,Z4397,Z557,Z557⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5307,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2588 49),Z5992,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3388,(R Z7747 u64 64),Z3388,Z3388⟩⟩,⟨⟨Z936,Z4651,Z936,Z936⟩,⟨Z1837,Z5449,Z1837,Z1837⟩,⟨(R u102 Z2776 102),(R (R Z6528 u28 28) u92 92),(R u102 Z2776 102),(R u102 Z2776 102)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1164,(R Z4824 u72 72),Z1164,Z1164⟩,⟨(R Z2239 u108 108),Z5601,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2986,Z7089,Z2986,Z2986⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4230,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1360,Z5220,Z1360,Z1360⟩,⟨(R Z2482 u108 108),Z5743,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3206,Z7555,Z3206,Z3206⟩⟩,⟨⟨Z742,Z4452,Z742,Z742⟩,⟨(R (R (R (R Z1627 u16 16) u24 24) u28 28) u31 31),Z5347,(R (R (R (R Z1627 u16 16) u24 24) u28 28) u31 31),(R (R (R (R Z1627 u16 16) u24 24) u28 28) u31 31)⟩,⟨Z2639,Z6108,Z2639,Z2639⟩,Z3460⟩,⟨⟨Z981,Z4677,Z981,Z981⟩,⟨(R u103 Z2009 103),(R Z5471 u100 100),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2820,Z6572,Z2820,Z2820⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3761,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1022 88),Z4722,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u103 (R u102 Z2059 102) 103),Z5515,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨Z2878,Z6810,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z181 76),(R Z3990 u72 72),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u88 Z1232 88),(R Z4854 u72 72),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u45 Z2302 45),Z5644,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u63 Z3017 63),(R (R Z7239 u28 28) u92 92),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨(R u76 Z489 76),Z4306,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1470 29),Z5253,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2522,(R Z5786 u100 100),Z2522,Z2522⟩,⟨(R Z3314 u127 127),(R (R Z7695 u28 28) u92 92),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4525,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1737 u38 38),Z5404,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2678 u100 100),Z6366,(R Z2678 u100 100),(R Z2678 u100 100)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1077 93),(R Z4787 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z2152 44),Z5537,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u113 Z2933 113),Z6850,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4023 u72 72),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1278,(R Z4890 u72 72),Z1278,Z1278⟩,⟨(R u45 Z2335 45),(R Z5670 u100 100),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3054,(R (R Z7321 u28 28) u92 92),Z3054,Z3054⟩⟩,⟨⟨(R u76 Z541 76),Z4360,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1498 93),Z5292,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2555 113),Z5863,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3339,(R (R Z7725 u28 28) u92 92),Z3339,Z3339⟩⟩,⟨⟨Z920,(R Z4568 u100 100),Z920,Z920⟩,⟨(R u44 Z1823 44),Z5429,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2759 u38 38),(R (R Z6500 u28 28) u92 92),(R Z2759 u38 38),(R Z2759 u38 38)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3845,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1124 88),(R Z4809 u72 72),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u44 Z2198 44),Z5573,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2969,(R (R (R Z6991 u28 28) u64 64) u92 92),Z2969,Z2969⟩⟩,⟨⟨(R u103 Z341 103),Z4192,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1341,Z5204,Z1341,Z1341⟩,⟨(R u109 Z2409 109),(R Z5713 u100 100),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7495,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4404,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1531 93),(R Z5317 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2602 113),Z6000,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3412,Z7774,Z3412,Z3412⟩⟩,⟨⟨Z954,Z4656,Z954,Z954⟩,⟨(R u102 Z1963 102),(R Z5454 u100 100),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u102 Z2780 102),Z6536,(R u102 Z2780 102),(R u102 Z2780 102)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1172 u24 24) u31 31),(R Z4832 u72 72),(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨(R u44 Z2244 44),Z5605,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2990,Z7099,Z2990,Z2990⟩⟩,⟨⟨(R u1 Z420 1),Z4242,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1380,(R Z5225 u100 100),Z1380,Z1380⟩,⟨(R u49 Z2505 49),Z5748,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z7580 u28 28) u92 92),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),Z4470,(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨(R (R (R (R (R Z1631 u16 16) u24 24) u28 28) u31 31) u64 64),(R Z5363 u100 100),(R (R (R (R (R Z1631 u16 16) u24 24) u28 28) u31 31) u64 64),(R (R (R (R (R Z1631 u16 16) u24 24) u28 28) u31 31) u64 64)⟩,⟨Z2648,Z6172,Z2648,Z2648⟩,Z3465⟩,⟨⟨Z986,Z4684,Z986,Z986⟩,⟨(R u103 Z2020 103),Z5491,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R Z2835 u127 127),(R Z6598 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3726,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z999,Z4695,Z999,Z999⟩,⟨(R u103 (R Z2026 u101 101) 103),Z5497,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨Z2852,Z6680,Z2852,Z2852⟩⟩,⟨⟨Z141,Z3885,Z141,Z141⟩,⟨(R u88 Z1180 88),(R Z4838 u72 72),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u44 Z2253 44),(R Z5613 u100 100),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2995,(R (R Z7126 u28 28) u92 92),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z447 65),Z4254,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1400,Z5232,Z1400,Z1400⟩,⟨(R u113 Z2510 113),(R Z5771 u100 100),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3302,(R (R Z7586 u28 28) u92 92),Z3302,Z3302⟩⟩,⟨⟨(R u80 Z760 80),Z4494,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5375 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2654,Z6228,Z2654,Z2654⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3767,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1034 88),(R Z4771 u72 72),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u45 Z2096 45),Z5521,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u88 Z2884 88),(R (R Z6833 u28 28) u92 92),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u1 Z206 1),(R Z3999 u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1242 88),(R (R Z4862 u72 72) u100 100),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u109 Z2317 109),(R Z5653 u100 100),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3033,(R (R Z7246 u28 28) u92 92),Z3033,Z3033⟩⟩,⟨⟨Z505,Z4326,Z505,Z505⟩,⟨(R u93 Z1486 93),Z5262,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2527 49),Z5843,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3320,(R (R Z7701 u28 28) u92 92),Z3320,Z3320⟩⟩,⟨⟨Z894,Z4531,Z894,Z894⟩,⟨Z1765,Z5412,Z1765,Z1765⟩,⟨(R u49 Z2688 49),(R Z6398 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3824,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1095,(R Z4795 u72 72),Z1095,Z1095⟩,⟨Z2179,(R Z5545 u100 100),Z2179,Z2179⟩,⟨Z2950,Z6871,Z2950,Z2950⟩⟩,⟨⟨Z302,(R Z4030 u72 72),Z302,Z302⟩,⟨(R u93 Z1293 93),(R Z4896 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2358 109),Z5693,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3079,(R (R Z7345 u28 28) u92 92),Z3079,Z3079⟩⟩,⟨⟨(R u76 Z546 76),Z4372,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5298,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2575,Z5958,Z2575,Z2575⟩,⟨Z3359,(R (R Z7730 u28 28) u92 92),Z3359,Z3359⟩⟩,⟨⟨Z926,(R Z4576 u100 100),Z926,Z926⟩,⟨Z1830,Z5439,Z1830,Z1830⟩,⟨Z2769,(R (R Z6514 u28 28) u92 92),Z2769,Z2769⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3860,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1136 88),(R Z4815 u72 72),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2229,Z5579,Z2229,Z2229⟩,⟨Z2976,(R (R Z7057 u28 28) u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u103 Z346 103),Z4210,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1353,Z5211,Z1353,Z1353⟩,⟨Z2435,Z5734,Z2435,Z2435⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7517 u28 28) u92 92),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4426,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1581 93),(R Z5330 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2613 113),Z6030,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3427,(R Z7807 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z962,Z4663,Z962,Z962⟩,⟨(R u102 Z1969 102),Z5461,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2796 63),Z6552,(R u63 Z2796 63),(R u63 Z2796 63)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3733,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1012 u24 24),Z4702,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨Z2047,Z5503,Z2047,Z2047⟩,⟨Z2867,Z6735,Z2867,Z2867⟩⟩,⟨⟨(R Z162 u12 12),Z3955,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u88 Z1184 88),(R Z4844 u72 72),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u44 Z2263 44),Z5633,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z2999,Z7206,Z2999,Z2999⟩⟩,⟨⟨(R u14 Z465 14),Z4286,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1406,Z5240,Z1406,Z1406⟩,⟨(R u113 Z2514 113),(R Z5776 u100 100),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3306,(R Z7611 u64 64),Z3306,Z3306⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4500,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5379 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2665,Z6256,Z2665,Z2665⟩,Z3503⟩⟩,⟨⟨⟨Z35,Z3774,Z35,Z35⟩,⟨(R u29 Z1050 29),(R Z4777 u72 72),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 Z2121 109),Z5527,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2893,(R (R Z6837 u28 28) u92 92),Z2893,Z2893⟩⟩,⟨⟨(R Z244 u101 101),(R Z4006 u72 72),(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R u88 (R Z1251 u72 72) 88),(R (R Z4866 u72 72) u100 100),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R u109 Z2323 109),Z5659,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3045,Z7307,Z3045,Z3045⟩⟩,⟨⟨Z525,Z4346,Z525,Z525⟩,⟨(R u93 Z1490 93),Z5266,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2532 49),Z5848,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3325,(R (R Z7706 u28 28) u92 92),Z3325,Z3325⟩⟩,⟨⟨Z898,Z4536,Z898,Z898⟩,⟨Z1789,Z5420,Z1789,Z1789⟩,⟨Z2736,Z6426,Z2736,Z2736⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R Z4800 u72 72),Z1114,Z1114⟩,⟨(R Z2184 u108 108),(R Z5549 u100 100),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2959,Z6918,Z2959,Z2959⟩⟩,⟨⟨Z308,(R Z4034 u72 72),Z308,Z308⟩,⟨Z1316,Z5193,Z1316,Z1316⟩,⟨Z2382,Z5700,Z2382,Z2382⟩,⟨(R Z3099 u108 108),(R (R (R Z7352 u28 28) u64 64) u92 92),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z551,Z4393,Z551,Z551⟩,⟨(R u29 Z1507 29),Z5303,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2579 49),(R (R Z5986 u28 28) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3380,Z7735,Z3380,Z3380⟩⟩,⟨⟨Z932,(R Z4583 u100 100),Z932,Z932⟩,⟨Z1834,(R Z5444 u100 100),Z1834,Z1834⟩,⟨Z2773,(R (R Z6522 u28 28) u92 92),Z2773,Z2773⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1148,(R Z4821 u72 72),Z1148,Z1148⟩,⟨(R Z2236 u108 108),Z5591,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2983,(R (R Z7084 u28 28) u92 92),Z2983,Z2983⟩⟩,⟨⟨Z360,Z4226,Z360,Z360⟩,⟨(R Z1357 u92 92),Z5217,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u80 Z2476 80),Z5739,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3199,Z7522,Z3199,Z3199⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4447,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1593 93),Z5337,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2617 113),Z6078,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3455,(R Z7851 u64 64),Z3455,Z3455⟩⟩,⟨⟨Z971,Z4674,Z971,Z971⟩,⟨(R u102 (R Z1974 u101 101) 102),(R Z5468 u100 100),(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R u103 Z2816 103),(R Z6566 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1018,Z4712,Z1018,Z1018⟩,⟨(R (R Z2053 u38 38) u39 39),Z5510,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u88 Z2875 88),(R (R Z6795 u28 28) u92 92),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R Z166 u12 12),(R Z3986 u72 72),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u88 Z1228 88),(R (R Z4849 u72 72) u100 100),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u44 (R Z2268 u12 12) 44),Z5638,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R u63 Z3011 63),Z7224,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u14 Z478 14),Z4295,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1410 u92 92),Z5245,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2518 113),(R Z5781 u100 100),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3311 u127 127),(R (R Z7689 u28 28) u92 92),(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4514 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1733 u38 38),Z5399,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2675 u100 100),Z6350,(R Z2675 u100 100),(R Z2675 u100 100)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1065,(R Z4781 u72 72),Z1065,Z1065⟩,⟨Z2136,(R Z5532 u100 100),Z2136,Z2136⟩,⟨(R u113 Z2921 113),Z6842,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u14 Z258 14),(R (R Z4012 u72 72) u100 100),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u29 Z1255 29),(R Z4886 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2330 45),(R Z5667 u100 100),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3050 u127 127),Z7314,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R Z536 u12 12),Z4352,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1495 93),(R Z5273 u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2552 113),Z5855,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3333,(R (R Z7720 u28 28) u92 92),Z3333,Z3333⟩⟩,⟨⟨Z906,Z4546,Z906,Z906⟩,⟨(R Z1815 u100 100),Z5426,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2752,(R (R Z6494 u28 28) u92 92),Z2752,Z2752⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3841,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1119 u24 24),(R Z4806 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2189,Z5569,Z2189,Z2189⟩,⟨Z2964,(R Z6958 u64 64),Z2964,Z2964⟩⟩,⟨⟨(R Z323 u39 39),(R Z4042 u72 72),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1329 u28 28),Z5201,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z5710 u100 100),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨(R (R Z3103 u92 92) u108 108),Z7375,(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨Z564,Z4401,Z564,Z564⟩,⟨(R u93 Z1527 93),Z5308,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2589 49),Z5994,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3392,(R Z7758 u64 64),Z3392,Z3392⟩⟩,⟨⟨Z941,Z4652,Z941,Z941⟩,⟨(R u44 Z1838 44),Z5450,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u102 Z2777 102),(R (R (R Z6530 u28 28) u64 64) u92 92),(R u102 Z2777 102),(R u102 Z2777 102)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3877,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1167,(R Z4827 u72 72),Z1167,Z1167⟩,⟨(R Z2240 u108 108),Z5602,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2987,Z7093,Z2987,Z2987⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4231,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1374,Z5222,Z1374,Z1374⟩,⟨(R u49 Z2490 49),Z5744,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3207,(R Z7565 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),Z4458,(R (R (R Z745 u13 13) u16 16) u31 31),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u31 31) u64 64),(R Z5353 u100 100),(R (R (R (R Z1628 u24 24) u28 28) u31 31) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u31 31) u64 64)⟩,⟨Z2645,(R (R Z6126 u28 28) u92 92),Z2645,Z2645⟩,Z3462⟩,⟨⟨Z983,Z4680,Z983,Z983⟩,⟨(R u103 Z2010 103),Z5488,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u103 Z2823 103),Z6578,(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1025,Z4723,Z1025,Z1025⟩,⟨(R u103 Z2064 103),Z5516,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u88 Z2879 88),(R Z6817 u64 64),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R Z3994 u72 72),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u88 Z1234 88),(R Z4855 u72 72),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z5645,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨(R u63 Z3018 63),(R (R Z7240 u28 28) u92 92),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z495,Z4313,Z495,Z495⟩,⟨(R u29 Z1477 29),Z5254,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2523 49),Z5838,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3315 u127 127),(R (R (R Z7696 u28 28) u64 64) u92 92),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4526,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u102 Z1755 102),Z5406,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2679 u100 100),Z6368,(R Z2679 u100 100),(R Z2679 u100 100)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3814,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1082 93),(R (R Z4789 u72 72) u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2156,Z5538,Z2156,Z2156⟩,⟨(R u113 Z2934 113),(R Z6855 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4024 u72 72),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u93 Z1281 93),(R Z4891 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5688,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u44 Z3055 44),Z7323,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u76 Z542 76),Z4362,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1499 93),Z5293,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2556 113),Z5864,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3341,(R (R (R Z7726 u28 28) u64 64) u92 92),Z3341,Z3341⟩⟩,⟨⟨Z921,(R Z4570 u100 100),Z921,Z921⟩,⟨(R u44 Z1826 44),Z5432,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2762,(R (R Z6502 u28 28) u92 92),Z2762,Z2762⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3847,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1132 88),(R Z4810 u72 72),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u44 Z2199 44),Z5574,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2970,Z7039,Z2970,Z2970⟩⟩,⟨⟨(R u103 Z342 103),Z4194,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1342,Z5205,Z1342,Z1342⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5714 u100 100),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7512 u28 28) u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4408,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1533 93),Z5320,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2603 113),Z6006,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3417,(R Z7775 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z955,Z4657,Z955,Z955⟩,⟨(R u102 Z1964 102),Z5457,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2782,Z6538,Z2782,Z2782⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1173 u24 24) u31 31),(R Z4833 u72 72),(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨(R u44 Z2245 44),Z5606,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2991,(R (R Z7118 u28 28) u92 92),Z2991,Z2991⟩⟩,⟨⟨(R u1 Z421 1),Z4243,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1381 u28 28) u31 31),Z5228,(R (R Z1381 u28 28) u31 31),(R (R Z1381 u28 28) u31 31)⟩,⟨(R u113 Z2506 113),Z5750,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z7582 u28 28) u92 92),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 Z755 80),Z4486,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5367,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨Z2649,Z6184,Z2649,Z2649⟩,Z3467⟩,⟨⟨Z988,Z4686,Z988,Z988⟩,⟨(R u103 Z2021 103),Z5492,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2840,(R Z6600 u64 64),Z2840,Z2840⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3729,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1005,Z4696,Z1005,Z1005⟩,⟨(R u103 (R Z2027 u101 101) 103),Z5499,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6696,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z147,Z3886,Z147,Z147⟩,⟨(R u88 Z1181 88),(R (R Z4839 u72 72) u100 100),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u44 Z2254 44),(R Z5614 u100 100),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2996,(R (R (R Z7127 u28 28) u64 64) u92 92),Z2996,Z2996⟩⟩,⟨⟨(R u65 Z452 65),Z4256,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1401,Z5233,Z1401,Z1401⟩,⟨(R u113 Z2511 113),(R Z5772 u100 100),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3303,(R (R (R Z7587 u28 28) u64 64) u92 92),Z3303,Z3303⟩⟩,⟨⟨Z776,Z4495,Z776,Z776⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5376 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2659,Z6240,Z2659,Z2659⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3769,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1039 u92 92),(R Z4772 u72 72),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 Z2110 109),(R Z5522 u100 100),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u88 Z2885 88),(R (R Z6834 u28 28) u92 92),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4000 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1245 88),(R (R Z4863 u72 72) u100 100),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u109 Z2318 109),Z5656,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3034,(R (R (R Z7247 u28 28) u64 64) u92 92),Z3034,Z3034⟩⟩,⟨⟨(R Z510 u78 78),Z4341,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1487 93),Z5263,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2529 49),Z5844,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3321,(R (R Z7702 u28 28) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z895,Z4533,Z895,Z895⟩,⟨(R Z1786 u39 39),Z5413,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2708 113),(R (R Z6406 u28 28) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3826,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1101,(R Z4796 u72 72),Z1101,Z1101⟩,⟨Z2180,(R Z5546 u100 100),Z2180,Z2180⟩,⟨Z2952,(R Z6873 u64 64),Z2952,Z2952⟩⟩,⟨⟨Z303,(R Z4031 u72 72),Z303,Z303⟩,⟨Z1304,(R Z4898 u72 72),Z1304,Z1304⟩,⟨(R u109 (R u102 Z2360 102) 109),Z5694,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3080,(R (R Z7347 u28 28) u92 92),Z3080,Z3080⟩⟩,⟨⟨(R u76 Z547 76),Z4374,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1504 29),Z5299,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2576 49),Z5974,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3372,(R (R (R Z7731 u28 28) u64 64) u92 92),Z3372,Z3372⟩⟩,⟨⟨Z927,(R Z4578 u100 100),Z927,Z927⟩,⟨Z1831,Z5440,Z1831,Z1831⟩,⟨(R u102 Z2770 102),(R (R Z6516 u28 28) u92 92),(R u102 Z2770 102),(R u102 Z2770 102)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3861,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1137 88),(R (R Z4816 u72 72) u100 100),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2230,Z5581,Z2230,Z2230⟩,⟨Z2978,Z7059,Z2978,Z2978⟩⟩,⟨⟨(R Z347 u72 72),Z4211,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1354 u92 92),(R Z5212 u100 100),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5735,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7519 u28 28) u92 92),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4430 u100 100),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1582 93),Z5333,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2614 113),(R (R Z6058 u28 28) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3451,Z7815,Z3451,Z3451⟩⟩,⟨⟨Z967,Z4666,Z967,Z967⟩,⟨(R u102 (R Z1971 u101 101) 102),Z5462,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R u63 Z2802 63),Z6556,(R u63 Z2802 63),(R u63 Z2802 63)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1014 u24 24) u28 28),Z4703,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z2048,Z5504,Z2048,Z2048⟩,⟨(R u88 Z2870 88),(R (R Z6737 u28 28) u92 92),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R Z163 u12 12),Z3963,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1186,(R Z4845 u72 72),Z1186,Z1186⟩,⟨(R u44 (R Z2265 u12 12) 44),Z5634,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R u63 Z3000 63),Z7209,(R u63 Z3000 63),(R u63 Z3000 63)⟩⟩,⟨⟨(R u14 Z466 14),Z4290,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z1407 u92 92),Z5242,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u113 Z2515 113),(R Z5777 u100 100),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3307,Z7628,Z3307,Z3307⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4502,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5380 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2667,Z6272,Z2667,Z2667⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3793,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1051 29),(R Z4778 u72 72),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 Z2122 109),Z5528,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2895 49),(R (R (R Z6838 u28 28) u64 64) u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z247,(R Z4007 u72 72),Z247,Z247⟩,⟨(R u88 (R Z1252 u72 72) 88),(R Z4883 u72 72),(R u88 (R Z1252 u72 72) 88),(R u88 (R Z1252 u72 72) 88)⟩,⟨(R u109 Z2324 109),Z5660,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3046 u127 127),(R (R Z7309 u28 28) u92 92),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z530,Z4349,Z530,Z530⟩,⟨(R u93 Z1492 93),(R Z5270 u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2549 113),Z5850,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3326,(R (R Z7709 u28 28) u92 92),Z3326,Z3326⟩⟩,⟨⟨Z900,Z4538,Z900,Z900⟩,⟨(R u103 Z1808 103),(R Z5421 u100 100),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2743,Z6440,Z2743,Z2743⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3832,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1116 u24 24),(R Z4801 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z2185 u108 108),Z5566,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2961,Z6946,Z2961,Z2961⟩⟩,⟨⟨Z314,(R Z4036 u72 72),Z314,Z314⟩,⟨Z1317,Z5194,Z1317,Z1317⟩,⟨(R u45 Z2383 45),Z5702,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3100 u92 92),Z7362,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z554,Z4394,Z554,Z554⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5304,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2586 49),(R (R Z5988 u28 28) u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3382,(R Z7740 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z933,(R Z4584 u100 100),Z933,Z933⟩,⟨(R u44 Z1835 44),Z5447,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u102 Z2774 102),(R (R Z6524 u28 28) u92 92),(R u102 Z2774 102),(R u102 Z2774 102)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1160,(R Z4822 u72 72),Z1160,Z1160⟩,⟨(R Z2237 u108 108),Z5593,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2984,Z7085,Z2984,Z2984⟩⟩,⟨⟨Z366,Z4227,Z366,Z366⟩,⟨Z1358,Z5218,Z1358,Z1358⟩,⟨(R u80 Z2477 80),Z5740,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3202,Z7525,Z3202,Z3202⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4450,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R Z1604 u127 127),Z5338,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2626,(R Z6098 u64 64),Z2626,Z2626⟩,Z3456⟩,⟨⟨Z979,Z4675,Z979,Z979⟩,⟨(R u102 (R Z1975 u101 101) 102),(R Z5469 u100 100),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨Z2817,(R Z6568 u64 64),Z2817,Z2817⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1019,Z4714,Z1019,Z1019⟩,⟨(R (R Z2054 u38 38) u39 39),(R Z5511 u100 100),(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨(R u88 Z2876 88),(R Z6805 u64 64),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R Z167 u12 12),(R Z3988 u72 72),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u88 Z1229 88),(R Z4852 u72 72),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u45 Z2297 45),Z5639,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u63 Z3012 63),Z7225,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R Z483 u12 12),Z4296,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1411 u92 92),(R Z5248 u100 100),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2519 113),(R Z5783 u100 100),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3312 u127 127),(R (R Z7691 u28 28) u92 92),(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4515 u100 100),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1735 u38 38),Z5401,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2676,(R (R Z6358 u28 28) u92 92),Z2676,Z2676⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3810,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1070 93),(R Z4782 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z2150 44),Z5535,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2927 113),(R Z6847 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u14 Z261 14),(R Z4021 u72 72),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u29 Z1266 29),(R Z4887 u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2332 45),(R Z5668 u100 100),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3051 u127 127),Z7317,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z538,Z4354,Z538,Z538⟩,⟨(R u93 Z1496 93),(R Z5274 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2553 113),Z5857,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3335,(R (R Z7721 u28 28) u92 92),Z3335,Z3335⟩⟩,⟨⟨Z907,Z4547,Z907,Z907⟩,⟨(R u44 Z1820 44),Z5427,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2755 u38 38),(R (R Z6496 u28 28) u92 92),(R Z2755 u38 38),(R Z2755 u38 38)⟩,Z3572⟩⟩,⟨⟨⟨Z87,Z3842,Z87,Z87⟩,⟨(R Z1121 u24 24),(R Z4807 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u44 Z2192 44),Z5570,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z2965,(R (R Z6960 u28 28) u92 92),Z2965,Z2965⟩⟩,⟨⟨(R Z326 u39 39),(R Z4043 u72 72),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R Z1330 u28 28),Z5202,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2395 45),(R Z5711 u100 100),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R Z3104 u92 92) u108 108),Z7395,(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4402,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1528 93),Z5310,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2590 49),Z5996,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3393,(R Z7762 u64 64),Z3393,Z3393⟩⟩,⟨⟨Z944,Z4654,Z944,Z944⟩,⟨(R (R Z1894 u38 38) u39 39),Z5451,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2778,(R (R (R Z6532 u28 28) u64 64) u92 92),Z2778,Z2778⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3878,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1169 u24 24) u31 31),(R (R Z4828 u72 72) u100 100),(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨Z2241,Z5603,Z2241,Z2241⟩,⟨Z2988,(R (R Z7096 u28 28) u92 92),Z2988,Z2988⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4235,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1375,Z5223,Z1375,Z1375⟩,⟨(R u49 Z2492 49),Z5745,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3208,(R (R Z7578 u28 28) u92 92),Z3208,Z3208⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4462,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),Z5358,(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64)⟩,⟨Z2646,(R (R Z6128 u28 28) u92 92),Z2646,Z2646⟩,Z3463⟩,⟨⟨Z984,Z4682,Z984,Z984⟩,⟨(R u103 Z2012 103),Z5489,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u103 Z2829 103),Z6580,(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1027 88),(R Z4768 u72 72),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u102 Z2070 102),Z5517,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u88 Z2881 88),(R (R Z6829 u28 28) u92 92),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z194,(R Z3996 u72 72),Z194,Z194⟩,⟨(R u88 Z1236 88),(R Z4856 u72 72),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u109 Z2313 109),Z5647,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3023,(R (R Z7243 u28 28) u92 92),Z3023,Z3023⟩⟩,⟨⟨(R u76 Z499 76),Z4316,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),Z5255,(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,⟨(R u49 Z2524 49),Z5839,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3317,(R (R Z7697 u28 28) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4527,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u102 Z1756 102),Z5408,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2680 u100 100),Z6378,(R Z2680 u100 100),(R Z2680 u100 100)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3817,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1083 93),(R Z4792 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2161,Z5539,Z2161,Z2161⟩,⟨(R u113 Z2939 113),Z6857,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4025 u72 72),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u93 Z1286 93),(R Z4892 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5689,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u44 Z3060 44),Z7324,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u76 Z543 76),Z4363,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1500,Z5294,Z1500,Z1500⟩,⟨(R u113 Z2557 113),Z5866,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3351,(R (R Z7727 u28 28) u92 92),Z3351,Z3351⟩⟩,⟨⟨Z922,(R Z4571 u100 100),Z922,Z922⟩,⟨(R u44 Z1827 44),(R Z5433 u100 100),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u102 Z2763 102),(R (R Z6504 u28 28) u92 92),(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3848,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1133 88),(R Z4811 u72 72),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2205,Z5575,Z2205,Z2205⟩,⟨Z2972,(R (R Z7042 u28 28) u92 92),Z2972,Z2972⟩⟩,⟨⟨Z343,Z4196,Z343,Z343⟩,⟨Z1343,Z5206,Z1343,Z1343⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5715 u100 100),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3158,(R (R Z7513 u28 28) u92 92),Z3158,Z3158⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4412,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1535 93),Z5321,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2604 113),Z6008,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3422,(R Z7786 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z958,Z4659,Z958,Z958⟩,⟨(R u102 Z1966 102),Z5458,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2787,Z6540,Z2787,Z2787⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3882,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1175 88),(R Z4834 u72 72),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u44 Z2247 44),(R Z5610 u100 100),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2992,(R (R Z7119 u28 28) u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z434 65),Z4246,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1382 u28 28) u31 31),Z5229,(R (R Z1382 u28 28) u31 31),(R (R Z1382 u28 28) u31 31)⟩,⟨(R u113 Z2507 113),(R Z5768 u100 100),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z7583 u28 28) u92 92),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 Z757 80),Z4490,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u88 Z1641 88),Z5368,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2651,(R (R Z6190 u28 28) u92 92),Z2651,Z2651⟩,Z3488⟩,⟨⟨Z989,Z4687,Z989,Z989⟩,⟨(R u103 Z2022 103),Z5494,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2841,Z6606,Z2841,Z2841⟩,Z3710⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37262 ok37262)
