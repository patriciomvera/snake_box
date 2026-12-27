import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s31608 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539285) (lf 140753863868464) (lf 57349)) (node (lf 7046897701) (lf 7527172381168909221904) (lf 7046897701) (lf 7046897701)) (node (lf 98531217821735768226848834) (lf 1130494775330652172) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638241477) (lf 972852292208689160) (lf 15638241477) (lf 15638241477))) (node (node (lf 7305658333200028598407) (lf 10940039198) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941189365777) (lf 123158187999296) (lf 26941189365777) (lf 26941189365777)) (node (lf 130305886822541) (lf 1044920335768289302) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298226494919463764140) (lf 6125057700878335901710) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 711647915559436422) (lf 963864889196724268) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 135802102669479) (lf 7527082324569524437036) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003799) (lf 1130533259983028262) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986913337) (lf 127554489745446) (lf 7986913337) (lf 7986913337))) (node (node (lf 1302683) (lf 138549404860494) (lf 1302683) (lf 1302683)) (node (lf 12685058221) (lf 8265096208204882935862) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 1130537661385048152) (lf 8389369933) (lf 8389369933)) (node (lf 3375389) (lf 972867685371478052) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335435) (lf 3162467) (lf 1153056756886061112) (lf 1335435)) (node (lf 59926672416811) (lf 10603839518) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729259987013) (lf 140754333827084) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 1153030365385375752) (lf 6912794663) (lf 6912794663))) (node (node (lf 9597722763) (lf 12885450816) (lf 9597722763) (lf 9597722763)) (node (lf 16308953267) (lf 16912449614) (lf 16308953267) (lf 16308953267)) (node (lf 5302231057) (lf 16846094424) (lf 5302231057) (lf 5302231057)) (node (lf 15973843176) (lf 9076770939857856561166) (lf 15973843176) (lf 15973843176))) (node (node (lf 79724190736521) (lf 819754099167117364) (lf 79724190736521) (lf 79724190736521)) (node (lf 466999) (lf 8265060173910305767468) (lf 466999) (lf 466999)) (node (lf 9076798002144061571222) (lf 127553751547952) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1711436585663037532) (lf 107764488110136) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 855771350710796430) (lf 95667175669776) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575583) (lf 963880277192065096) (lf 12953575583) (lf 12953575583)) (node (lf 778319) (lf 140754334629998) (lf 778319) (lf 778319)) (node (lf 3309863) (lf 8707908128071660404772) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 1153052360986968152) (lf 9463472261)) (node (lf 1062952877763674276) (lf 98967723868206) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119310502125765) (lf 1071941932995690510) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108541542600) (lf 9395634188) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 95117487743115) (lf 14362001443) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702322573477) (lf 7379508364282998194206) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430150867) (lf 828752501791981604) (lf 14430150867) (lf 14430150867)) (node (lf 7852433461) (lf 108861718052886) (lf 7852433461) (lf 7852433461))) (node (node (lf 1220629) (lf 107215269249088) (lf 1220629) (lf 1220629)) (node (lf 417835) (lf 9298059828740921819182) (lf 417835) (lf 417835)) (node (lf 123709622493385) (lf 1044936279022436408) (lf 123709622493385) (lf 123709622493385)) (node (lf 17249050817) (lf 127556637229126) (lf 17249050817) (lf 17249050817))) (node (node (lf 88255274414894044026257412) (lf 7379409277394614468624) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140750441922748) (lf 1130480481410842632) (lf 140750441922748) (lf 140750441922748)) (node (lf 140752589652184) (lf 101164197019656) (lf 140752589652184) (lf 140752589652184)) (node (lf 3506491) (lf 8707745999584586399782) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1543626759) (lf 3473791) (lf 1543626759) (lf 1543626759)) (node (lf 91277957943850287122169870) (lf 117659824472116) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5302231115) (lf 1130531059751780372) (lf 5302231115) (lf 5302231115)) (node (lf 13429788191944442740780) (lf 9003074034455920082956) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 43433863553039) (lf 918821190502998046) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339772796951) (lf 8265060166213724373022) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311307530437) (lf 1130538757407031332) (lf 119311307530437) (lf 119311307530437)) (node (lf 974963) (lf 11006246948) (lf 974963) (lf 974963))) (node (node (lf 47830836371463) (lf 954875276826345539) (lf 47830836371463) (lf 47830836371463)) (node (lf 2056347) (lf 900818886755680308) (lf 2056347) (lf 2056347)) (node (lf 2056415) (lf 1071964473856475204) (lf 2056415) (lf 2056415)) (node (lf 3178761) (lf 17181802604) (lf 3178761) (lf 3178761))) (node (node (lf 1035927981061849222) (lf 783705505234534416) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681115941660810297348) (lf 1130522262853320712) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 8707601867903835865096) (lf 1892515) (lf 1892515)) (node (lf 3211591) (lf 1044936275599491120) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155659) (lf 3490135) (lf 1153029269094957112) (lf 155659)) (node (lf 7046832137) (lf 7822338300747308433424) (lf 7046832137) (lf 7046832137)) (node (lf 98531217821735768159698950) (lf 1130504670935449612) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676901) (lf 7231952413996934955016) (lf 15906676901) (lf 15906676901))) (node (node (lf 110510650499207) (lf 11544059948) (lf 110510650499207) (lf 110510650499207)) (node (lf 4362477613) (lf 116561655005256) (lf 4362477613) (lf 4362477613)) (node (lf 1062970472097464460) (lf 11007123492) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7449927759) (lf 8560027918612425900046) (lf 7449927759) (lf 7449927759))) (node (node (lf 783713206178758790) (lf 1135014320024813612) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7010591510958326464662) (lf 7527091331768779194412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215052822) (lf 1107976778201088038) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7852597337) (lf 135251071254566) (lf 7852597337) (lf 7852597337))) (node (node (lf 156134677839884) (lf 963886874261880899) (lf 156134677839884) (lf 156134677839884)) (node (lf 4362592311) (lf 900825483825446976) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 1130534363923857512) (lf 15101305037) (lf 15101305037)) (node (lf 3490077) (lf 140748494602276) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7158066364012550996100) (lf 3178861) (lf 8707908145663846449220) (lf 7158066364012550996100)) (node (lf 59926672416781) (lf 138549069316126) (lf 59926672416781) (lf 59926672416781)) (node (lf 4899528713) (lf 738675560569667598) (lf 4899528713) (lf 4899528713)) (node (lf 15638257831) (lf 1153040260990173192) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 13423370312) (lf 13624270987) (lf 13624270987)) (node (lf 31339638579221) (lf 123159664394326) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510190665) (lf 16846258284) (lf 6510190665) (lf 6510190665)) (node (lf 7986913395) (lf 90169885884436) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731948684) (lf 963869287243235380) (lf 9731948684) (lf 9731948684)) (node (lf 532537) (lf 1008900880974069804) (lf 532537) (lf 532537)) (node (lf 1777753) (lf 130852286480432) (lf 1777753) (lf 1777753)) (node (lf 9445872513900345131228) (lf 129754720993336) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8191210140077751713934) (lf 109960827043856) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 954875276826361932) (lf 1581121) (lf 1581121)) (node (lf 15101321375) (lf 78074452492296) (lf 15101321375) (lf 15101321375)) (node (lf 3359023) (lf 828753594659766310) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 1153056760107286632) (lf 10000375941)) (node (lf 1062952877763625100) (lf 112161863598126) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119310502125705) (lf 140754333843470) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040960235) (lf 130851279847436) (lf 16040960235) (lf 16040960235))) (node (node (lf 112709673787525) (lf 15033720928) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702591025317) (lf 819741998834958366) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 891802896575283236) (lf 14430134419) (lf 14430134419)) (node (lf 134706483601589) (lf 7231862349700968775702) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 5704425477) (lf 1135012667535679552) (lf 5704425477) (lf 5704425477)) (node (lf 1548459) (lf 954858784151945262) (lf 1548459) (lf 1548459)) (node (lf 123159866671304) (lf 1130534360702631992) (lf 123159866671304) (lf 123159866671304)) (node (lf 3187075) (lf 17181491270) (lf 3187075) (lf 3187075))) (node (node (lf 1026919682631049378) (lf 6420241635954756255760) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 581699) (lf 16845438984) (lf 581699) (lf 581699)) (node (lf 827427) (lf 127552476479496) (lf 827427) (lf 827427)) (node (lf 3408193) (lf 1153030367398641702) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4764917767) (lf 9664225296) (lf 4764917767) (lf 4764917767)) (node (lf 105015105872015) (lf 109963377180726) (lf 105015105872015) (lf 105015105872015)) (node (lf 15772246155) (lf 1130537656821645332) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639757) (lf 9076473702282449567758) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 43432789794823) (lf 954849988058832926) (lf 43432789794823) (lf 43432789794823)) (node (lf 65424633159703) (lf 1134993975838097438) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470204565) (lf 137999849750566) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986667575) (lf 118758262374436) (lf 7986667575) (lf 7986667575))) (node (node (lf 100615985488019) (lf 1008918479804039244) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575917) (lf 8265060178308352278580) (lf 4362575917) (lf 4362575917)) (node (lf 1728667) (lf 140754334285892) (lf 1728667) (lf 1728667)) (node (lf 3195149) (lf 17181868148) (lf 3195149) (lf 3195149))) (node (node (lf 2617548809) (lf 810727102998806544) (lf 2617548809) (lf 2617548809)) (node (lf 112713432342661) (lf 1071941932593037320) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 6789149491433807593480) (lf 1990851) (lf 1990851)) (node (lf 3342663) (lf 891820483057057840) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 1153030368606601272) (lf 1204357)) (node (lf 11745468587) (lf 9298113855443775946768) (lf 11745468587) (lf 11745468587)) (node (lf 127008023044231) (lf 1044920335097200652) (lf 127008023044231) (lf 127008023044231)) (node (lf 9003074085041038983332) (lf 7969876220142187741192) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 109960357789828) (lf 12080021539) (lf 109960357789828) (lf 109960357789828)) (node (lf 11215908654132681342992) (lf 13690847308) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5302214671) (lf 1269808) (lf 5302214671) (lf 5302214671)) (node (lf 16040943791) (lf 747675606690611214) (lf 16040943791) (lf 16040943791))) (node (node (lf 26939175854089) (lf 900815593925050414) (lf 26939175854089) (lf 26939175854089)) (node (lf 9076653869361651826838) (lf 8265006130714777223212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610110881991) (lf 101165472088112) (lf 122610110881991) (lf 122610110881991)) (node (lf 1693418338862825528) (lf 13288128560) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1279072875734794252) (lf 1135023667417153620) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 4228309039) (lf 1008911876090347584) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 1130538761970434152) (lf 16980353229) (lf 16980353229)) (node (lf 3440927) (lf 1153022670682914852) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483101701) (lf 3342701) (lf 8781623065464292442182) (lf 2483101701)) (node (lf 90673421238059478307651596) (lf 105564659515436) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 4899512329) (lf 137998239137806) (lf 4899512329) (lf 4899512329)) (node (lf 16577781959) (lf 9003074032256896827400) (lf 16577781959) (lf 16577781959))) (node (node (lf 5167489035) (lf 13691805772) (lf 5167489035) (lf 5167489035)) (node (lf 64325255864357) (lf 7084324430306089467934) (lf 64325255864357) (lf 64325255864357)) (node (lf 1513262256589733960) (lf 16510050422) (lf 1513262256589733960) (lf 1513262256589733960)) (node (lf 16577880275) (lf 118757188632596) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422724115) (lf 963870386754863158) (lf 3422724115) (lf 3422724115)) (node (lf 12416630964) (lf 9298167914032467279916) (lf 12416630964) (lf 12416630964)) (node (lf 6510288983) (lf 138005219033136) (lf 6510288983) (lf 6510288983)) (node (lf 9335178535360133824700) (lf 108864805060676) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 352291) (lf 117657408552976) (lf 352291) (lf 352291)) (node (lf 1441187619047702576) (lf 963886874261880910) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1585320401457348696) (lf 7969633025762309292040) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162419) (lf 1044926379994775590) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221666949) (lf 3441021) (lf 13221666949) (lf 13221666949)) (node (lf 61026184060971) (lf 123156980039726) (lf 61026184060971) (lf 61026184060971)) (node (lf 128106595131529) (lf 747682760227078164) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792478797) (lf 7305649320498383061004) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 918813498284261508) (lf 16912769148) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 6936804533563976614036) (lf 7896071241543333707806) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327403610181) (lf 1044925283906158628) (lf 64327403610181) (lf 64327403610181)) (node (lf 134705544077493) (lf 9076536757075279380502) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117110136283269) (lf 918844288233209928) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564843) (lf 8265096203806836424750) (lf 1564843) (lf 1564843)) (node (lf 1558297154291384394) (lf 140749837656120) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3260675) (lf 134154915053656) (lf 3260675) (lf 3260675))) (node (node (lf 1368103) (lf 7527046280379342618640) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 1130494775062216712) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 17180983304) (lf 1892581) (lf 1892581)) (node (lf 3547567) (lf 1153040263003439142) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 864780748316999696) (lf 11208302727) (lf 11208302727)) (node (lf 855780147877691534) (lf 117659958689846) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5167947789) (lf 1130494776001740822) (lf 5167947789) (lf 5167947789)) (node (lf 15906676909) (lf 101164599672846) (lf 15906676909) (lf 15906676909))) (node (node (lf 87420906365067) (lf 783720904101576748) (lf 87420906365067) (lf 87420906365067)) (node (lf 93696104730989123407757334) (lf 9298122870339612098590) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9002984002601856041108) (lf 1130511269750145062) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 135805189939383) (lf 134151425392676) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118208171532423) (lf 116553870327843) (lf 118208171532423) (lf 118208171532423)) (node (lf 499765) (lf 9298167918430513791028) (lf 499765) (lf 499765)) (node (lf 1810525) (lf 1130533262130511942) (lf 1810525) (lf 1810525)) (node (lf 3244303) (lf 7969741127546529169444) (lf 3244303) (lf 3244303))) (node (node (lf 7046832167) (lf 7379517363785671557136) (lf 7046832167) (lf 7046832167)) (node (lf 117111747289221) (lf 140747891343368) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258181) (lf 8560036922513145774088) (lf 7047258181) (lf 7047258181)) (node (lf 3211601) (lf 1044943972181000240) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 9003056044246666379320) (lf 1204359)) (node (lf 15772016811) (lf 100066161770526) (lf 15772016811) (lf 15772016811)) (node (lf 8486466154191170060422) (lf 1071941932861472780) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986864231) (lf 9076680864566774104072) (lf 7986864231) (lf 7986864231))) (node (node (lf 1006739467) (lf 12215148598) (lf 1006739467) (lf 1006739467)) (node (lf 12282405043) (lf 138552156323916) (lf 12282405043) (lf 12282405043)) (node (lf 61028197556239) (lf 16845930564) (lf 61028197556239) (lf 61028197556239)) (node (lf 17248936173) (lf 1153022669206519822) (lf 17248936173) (lf 17248936173))) (node (node (lf 1140957193) (lf 107214061289518) (lf 1140957193) (lf 1140957193)) (node (lf 3825655861) (lf 7896107278036934131756) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415255) (lf 108862053597232) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072827) (lf 15972810800) (lf 2072827) (lf 2072827))) (node (node (lf 1288081174635470870) (lf 1135024766928781398) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 516143) (lf 7822338331533634011208) (lf 516143) (lf 516143)) (node (lf 794719) (lf 140754334613612) (lf 794719) (lf 794719)) (node (lf 3309861) (lf 8560181053094384680996) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 1153056757825585222) (lf 4630618117)) (node (lf 103915460010125) (lf 116559775957036) (lf 103915460010125) (lf 103915460010125)) (node (lf 7047159881) (lf 1130511268139532302) (lf 7047159881) (lf 7047159881)) (node (lf 1908841) (lf 78074720927756) (lf 1908841) (lf 1908841))) (node (node (lf 5167489029) (lf 14227767331) (lf 5167489029) (lf 5167489029)) (node (lf 93091568025198314593337364) (lf 9297933719155262193694) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1513262256455483408) (lf 747687708499165220) (lf 1513262256455483408) (lf 1513262256455483408)) (node (lf 8389566579) (lf 140747420860436) (lf 8389566579) (lf 8389566579))) (node (node (lf 12013707411) (lf 918839888039215168) (lf 12013707411) (lf 12013707411)) (node (lf 499763) (lf 864786791201767470) (lf 499763) (lf 499763)) (node (lf 6510288969) (lf 1130511270958104632) (lf 6510288969) (lf 6510288969)) (node (lf 210014640521278) (lf 134153572876356) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1400995) (lf 6420178585559972954128) (lf 1400995) (lf 1400995)) (node (lf 141300197728441) (lf 9298122900026426048596) (lf 141300197728441) (lf 141300197728441)) (node (lf 123709958095064) (lf 8559964864919107715080) (lf 123709958095064) (lf 123709958095064)) (node (lf 3424567) (lf 8560118003799113007142) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1006706695) (lf 3359103) (lf 1006706695) (lf 1006706695)) (node (lf 61026049810447) (lf 109963242962996) (lf 61026049810447) (lf 61026049810447)) (node (lf 1044945627757707400) (lf 828747553519894548) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13429788191944845590604) (lf 1107962482066325516) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 918828891648401540) (lf 864780749256523806) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9002857884217955877012) (lf 7896107270340352737310) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 1071946881670430756) (lf 64327135043605) (lf 64327135043605)) (node (lf 1103514964915290292) (lf 7969822184643240591382) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 954862087049461892) (lf 1135017065582231619) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1466523) (lf 9297978767246163886132) (lf 1466523) (lf 1466523)) (node (lf 2056413) (lf 1044942876092203076) (lf 2056413) (lf 2056413)) (node (lf 3416479) (lf 134155988795496) (lf 3416479) (lf 3416479))) (node (node (lf 127005875364007) (lf 6715398548333900709904) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734412161093) (lf 882790748243132424) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 7231862342004387381256) (lf 1876131) (lf 1876131)) (node (lf 3260741) (lf 1153055656166457382) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355835527) (lf 963849490866397200) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664227982) (lf 112163071557696) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 112713566560397) (lf 882790749182656534) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590605) (lf 127552879132686) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 96217938927759) (lf 918841537910636588) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015777091751) (lf 783720898397323308) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426915254343) (lf 1130522264866586662) (lf 65426915254343) (lf 65426915254343)) (node (lf 1112522164304265398) (lf 101166210285606) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 963857191810515078) (lf 117658683621454) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1024061) (lf 900819986267308086) (lf 1024061) (lf 1024061)) (node (lf 794717) (lf 1130538759688732742) (lf 794717) (lf 794717)) (node (lf 3293461) (lf 9002758795676143108132) (lf 3293461) (lf 3293461))) (node (node (lf 3825606693) (lf 7527136352371890192400) (lf 3825606693) (lf 3825606693)) (node (lf 8412670170696942895236) (lf 10403020812) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 1153012773199069192) (lf 7852564549) (lf 7852564549)) (node (lf 3342675) (lf 1071975465952673840) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 90117) (lf 3359063) (lf 140753998102576) (lf 90117)) (node (lf 7046733833) (lf 900799095546380304) (lf 7046733833) (lf 7046733833)) (node (lf 98530627489893313900199942) (lf 85221546786828) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638241445) (lf 1044909887320358920) (lf 15638241445) (lf 15638241445))) (node (node (lf 1122313) (lf 10603749406) (lf 1122313) (lf 1122313)) (node (lf 4362477615) (lf 138551351017536) (lf 4362477615) (lf 4362477615)) (node (lf 1062970472097464516) (lf 1071941933532561430) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1957999) (lf 738668407435853838) (lf 1957999) (lf 1957999))) (node (node (lf 783705509597364358) (lf 1008900885470511148) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 135802102669463) (lf 810742496161595436) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426780905495) (lf 1071947981182058534) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986815065) (lf 129753513033766) (lf 7986815065) (lf 7986815065))) (node (node (lf 1269907) (lf 138546787237955) (lf 1269907) (lf 1269907)) (node (lf 16980091061) (lf 8265105215404137693238) (lf 16980091061) (lf 16980091061)) (node (lf 761933) (lf 1130538760896692312) (lf 761933) (lf 761933)) (node (lf 3391773) (lf 1044925280483147812) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597579) (lf 3195235) (lf 9076689904751377694788) (lf 1597579)) (node (lf 59926403964941) (lf 116558836432926) (lf 59926403964941) (lf 59926403964941)) (node (lf 40136939708425) (lf 698140415144149006) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 8560262102494514708488) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476770955) (lf 13087801408) (lf 11476770955) (lf 11476770955)) (node (lf 16308920467) (lf 117661971955796) (lf 16308920467) (lf 16308920467)) (node (lf 6510207049) (lf 15570526312) (lf 6510207049) (lf 6510207049)) (node (lf 17181819116) (lf 1153040261392826382) (lf 17181819116) (lf 17181819116))) (node (node (lf 79724123619464) (lf 864790095440904244) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362543157) (lf 9298077842039919706156) (lf 4362543157) (lf 4362543157)) (node (lf 9076770979996205891734) (lf 138004279394352) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711436585662906428) (lf 108863999754296) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 999886538786652302) (lf 98965710602256) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819292335) (lf 1135017065582280776) (lf 12819292335) (lf 12819292335)) (node (lf 6375989279) (lf 1130538762775740532) (lf 6375989279) (lf 6375989279)) (node (lf 3326247) (lf 9076843009546522525732) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000343173) (lf 3424633) (lf 9076897081329353392216) (lf 10000343173)) (node (lf 1062944631225090188) (lf 100067235512366) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128106595147973) (lf 1130534357884059662) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 101164465455116) (lf 7449976939) (lf 7449976939))) (node (node (lf 112709673787531) (lf 14362001475) (lf 112709673787531) (lf 112709673787531)) (node (lf 103916265447589) (lf 810734799580200990) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309199059) (lf 1130504672546062372) (lf 16309199059) (lf 16309199059)) (node (lf 68727329169461) (lf 118757322850326) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3556941843) (lf 954868679756505152) (lf 3556941843) (lf 3556941843)) (node (lf 1414164371881738282) (lf 918829986730311726) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 123159866687700) (lf 1130531062167699512) (lf 123159866687700) (lf 123159866687700)) (node (lf 141304224555201) (lf 129755660517446) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 99517413499013) (lf 711647911196475408) (lf 99517413499013) (lf 99517413499013)) (node (lf 140750441922744) (lf 1130481580922486792) (lf 140750441922744) (lf 140750441922744)) (node (lf 843877) (lf 107761266884616) (lf 843877) (lf 843877)) (node (lf 3522875) (lf 9076680881059448520742) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617368583) (lf 3506559) (lf 2617368583) (lf 2617368583)) (node (lf 91277957943849737030778894) (lf 123157382692916) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 99740291179273090748661770) (lf 1130533258775068692) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16980484331) (lf 6051207674188580175886) (lf 16980484331) (lf 16980484331))) (node (node (lf 25840603750411) (lf 918841536971112478) (lf 25840603750411) (lf 25840603750411)) (node (lf 65424767508503) (lf 954849988058923038) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704738771141) (lf 140748495478820) (lf 134704738771141) (lf 134704738771141)) (node (lf 974951) (lf 101166076067876) (lf 974951) (lf 974951))) (node (node (lf 47832447049751) (lf 954875284275494988) (lf 47832447049751) (lf 47832447049751)) (node (lf 9224227824150015983770) (lf 7822320306140008218676) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826971) (lf 1130534361507938372) (lf 1826971) (lf 1826971)) (node (lf 3211529) (lf 135255903092846) (lf 3211529) (lf 3211529))) (node (node (lf 8486322024707295297670) (lf 9297942718657935556624) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115943859833552900) (lf 1044920334828765192) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 9002749773083725561864) (lf 1990891) (lf 1990891)) (node (lf 3227975) (lf 1062950674377408560) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 7969885253729721565240) (lf 77978150488493595035746308)) (node (lf 7046897673) (lf 954842291477528592) (lf 7046897673) (lf 7046897673)) (node (lf 127008023060679) (lf 882790748511567884) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547845) (lf 8560117987306438590472) (lf 16443547845) (lf 16443547845))) (node (node (lf 110510650499205) (lf 11677319203) (lf 110510650499205) (lf 110510650499205)) (node (lf 3288702993) (lf 117661166649416) (lf 3288702993) (lf 3288702993)) (node (lf 8707854107422429315212) (lf 16845668388) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927727) (lf 8781388847497343172622) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187857) (lf 810743601377476654) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925158) (lf 8264961094718503436332) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038389123694614) (lf 1130538757541249062) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852597305) (lf 17181229094) (lf 7852597305) (lf 7852597305))) (node (node (lf 156136825323532) (lf 1008922877850550356) (lf 156136825323532) (lf 156136825323532)) (node (lf 4362592303) (lf 918839882334961728) (lf 4362592303) (lf 4362592303)) (node (lf 16980386013) (lf 1099005862830047336) (lf 16980386013) (lf 16980386013)) (node (lf 3522845) (lf 7231952429390097743908) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1089541) (lf 3195245) (lf 1153049061109858372) (lf 1089541)) (node (lf 59927477723173) (lf 95669054717996) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729259986953) (lf 747682759824424974) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 8707908112678497615880) (lf 16577847527) (lf 16577847527))) (node (node (lf 7453250302387237781643) (lf 13690830883) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864371) (lf 138552827412566) (lf 64325255864371) (lf 64325255864371)) (node (lf 5167980561) (lf 15973179502) (lf 5167980561) (lf 5167980561)) (node (lf 7986896979) (lf 9932505108) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731948680) (lf 1008905283517022260) (lf 9731948680) (lf 9731948680)) (node (lf 106115288719541) (lf 1135001672419491884) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287348821) (lf 138004682096688) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445872513900345131196) (lf 130854232637496) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1335331) (lf 112159850332176) (lf 1335331) (lf 1335331)) (node (lf 11806208975238779568176) (lf 963882476215320652) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14967038111) (lf 6051171642093026263048) (lf 14967038111) (lf 14967038111)) (node (lf 3457327) (lf 882796790993518630) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11074117765) (lf 3375485) (lf 1153056760509939822) (lf 11074117765)) (node (lf 1433647) (lf 11677581358) (lf 1433647) (lf 1433647)) (node (lf 128106595147913) (lf 698140415546802196) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726091) (lf 135249326424076) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552868493) (lf 15033172035) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702591025301) (lf 8264961087021922041886) (lf 134702591025301) (lf 134702591025301)) (node (lf 8929188018558074372242) (lf 1130512369127571492) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461525) (lf 7305649325995941199894) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5704687637) (lf 1135014321366990912) (lf 5704687637) (lf 5704687637)) (node (lf 1548443) (lf 963865983540903982) (lf 1548443) (lf 1548443)) (node (lf 778333) (lf 1098979474550980664) (lf 778333) (lf 778333)) (node (lf 3195139) (lf 127557845188696) (lf 3195139) (lf 3195139))) (node (node (lf 1026915284114751620) (lf 6641602564839673528336) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 614467) (lf 738675560167014408) (lf 614467) (lf 614467)) (node (lf 876647) (lf 129751499767816) (lf 876647) (lf 876647)) (node (lf 3440961) (lf 8560262118987189125158) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4765048839) (lf 13087408144) (lf 4765048839) (lf 4765048839)) (node (lf 131404458746023) (lf 112162400469046) (lf 131404458746023) (lf 131404458746023)) (node (lf 1053954476615417994) (lf 10403102742) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307900154029) (lf 90169483231246) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 43433863667727) (lf 963857187447791646) (lf 43433863667727) (lf 43433863667727)) (node (lf 93696104730989123407855654) (lf 7896161313535881281566) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834406084) (lf 828753601303609382) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986798679) (lf 127554355527716) (lf 7986798679) (lf 7986798679))) (node (node (lf 118208171532435) (lf 1135019267223158860) (lf 118208171532435) (lf 118208171532435)) (node (lf 532541) (lf 954862082686828596) (lf 532541) (lf 532541)) (node (lf 2056395) (lf 1130522267014070342) (lf 2056395) (lf 2056395)) (node (lf 3244301) (lf 17181884534) (lf 3244301) (lf 3244301))) (node (node (lf 7046750245) (lf 7822230214356251344912) (lf 7046750245) (lf 7046750245)) (node (lf 125908377215173) (lf 1130534357481406472) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990819) (lf 7231871349203642138632) (lf 1990819) (lf 1990819)) (node (lf 3244363) (lf 972885277557686320) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 8560262128882793775160) (lf 1335429)) (node (lf 11611234443) (lf 94568603549726) (lf 11611234443) (lf 11611234443)) (node (lf 1035945575462789314) (lf 1130531059214909452) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892455) (lf 8560172030501967134728) (lf 1892455) (lf 1892455))) (node (node (lf 109960827576454) (lf 12080930868) (lf 109960827576454) (lf 109960827576454)) (node (lf 1466419) (lf 116561923440716) (lf 1466419) (lf 1466419)) (node (lf 7449731143) (lf 2056240) (lf 7449731143) (lf 7449731143)) (node (lf 16040911023) (lf 7969741115451901263886) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140973577) (lf 918829992434565166) (lf 1140973577) (lf 1140973577)) (node (lf 9076653868811560468630) (lf 9298023798844391161900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881943) (lf 138001057775664) (lf 122610110881943) (lf 122610110881943)) (node (lf 1693418338862694456) (lf 14496235568) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1302559) (lf 1008923977362178134) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 1135012667535769664) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 140754334580840) (lf 1826911) (lf 1826911)) (node (lf 3473695) (lf 7305793448880598712356) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630585349) (lf 3162479) (lf 1153040265150922822) (lf 4630585349)) (node (lf 90673421238057828838834188) (lf 109962706092076) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57730333745221) (lf 828747553117241358) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781927) (lf 1153052355618258952) (lf 16577781927) (lf 16577781927))) (node (node (lf 3020038157) (lf 639011) (lf 3020038157) (lf 3020038157)) (node (lf 64325255864341) (lf 7379472335485979164702) (lf 64325255864341) (lf 64325255864341)) (node (lf 1513252360850833424) (lf 16846340214) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 16577880243) (lf 134150351650836) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422740499) (lf 963877534855512118) (lf 3422740499) (lf 3422740499)) (node (lf 12886417590) (lf 819750794927980590) (lf 12886417590) (lf 12886417590)) (node (lf 5973401673) (lf 17181138992) (lf 5973401673) (lf 5973401673)) (node (lf 7986864191) (lf 118760409858116) (lf 7986864191) (lf 7986864191))) (node (node (lf 417827) (lf 123154966773776) (lf 417827) (lf 417827)) (node (lf 1441187619047669808) (lf 1135023662652096590) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 141302345490649) (lf 8559928836122088685576) (lf 141302345490649) (lf 141302345490649)) (node (lf 3309875) (lf 1098969576328527910) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13221798021) (lf 3473789) (lf 13221798021) (lf 13221798021)) (node (lf 26941189316623) (lf 138550143057966) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107668906121) (lf 1130494775867523092) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792478765) (lf 747674507178983436) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7527046280383705464964) (lf 16912449603) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9002857885867424759972) (lf 8265006123018195828766) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972254741) (lf 1130531060825522212) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135041812513980628) (lf 8560036930209727168534) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 98966046916740) (lf 109964249645128) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564827) (lf 9298167915131978907694) (lf 1564827) (lf 1564827)) (node (lf 1827037) (lf 891820488761327684) (lf 1827037) (lf 1827037)) (node (lf 3318163) (lf 135254426697816) (lf 3318163) (lf 3318163))) (node (node (lf 3691372583) (lf 7822194185559232315408) (lf 3691372583) (lf 3691372583)) (node (lf 1663171) (lf 137997836484616) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 6125057697579801018376) (lf 1925349) (lf 1925349)) (node (lf 3178821) (lf 8707908129171172032550) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355786375) (lf 918841536031588368) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664260774) (lf 123157516910646) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7315496973) (lf 85222217875478) (lf 7315496973) (lf 7315496973)) (node (lf 16980484301) (lf 107761669537806) (lf 16980484301) (lf 16980484301))) (node (node (lf 96216999387275) (lf 810742501865848876) (lf 96216999387275) (lf 96216999387275)) (node (lf 101717107957927) (lf 9298167906335885885470) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002017000365523092) (lf 891803996086911014) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135805928259798) (lf 135250937036836) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 118209782210711) (lf 116559171977294) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107765) (lf 864791189248278582) (lf 8389107765) (lf 8389107765)) (node (lf 6510321749) (lf 1071965573368102982) (lf 6510321749) (lf 6510321749)) (node (lf 3326223) (lf 8560036937906308562980) (lf 3326223) (lf 3326223))) (node (node (lf 3825524745) (lf 819734302253563920) (lf 3825524745) (lf 3825524745)) (node (lf 8412670172896167502018) (lf 140754333794312) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852630117) (lf 8707610875103090622472) (lf 7852630117) (lf 7852630117)) (node (lf 3244369) (lf 1062958370958917680) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 9076843020541638803512) (lf 1335431)) (node (lf 8633859947400709554314) (lf 105563719991326) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1035945575395639430) (lf 1130534357749841932) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927751) (lf 1153029265873731592) (lf 7449927751) (lf 7449927751))) (node (node (lf 2885787659) (lf 12214362166) (lf 2885787659) (lf 2885787659)) (node (lf 12148170899) (lf 14227767374) (lf 12148170899) (lf 12148170899)) (node (lf 61028197523471) (lf 13288824902) (lf 61028197523471) (lf 61028197523471)) (node (lf 17248936169) (lf 7969885230639977381902) (lf 17248936169) (lf 17248936169))) (node (node (lf 3288473613) (lf 954858784151855150) (lf 3288473613) (lf 3288473613)) (node (lf 3825655861) (lf 918828887218683948) (lf 3825655861) (lf 3825655861)) (node (lf 135804116066455) (lf 138001997414448) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056435) (lf 16375513136) (lf 2056435) (lf 2056435))) (node (node (lf 1288081174635470862) (lf 1135030262339436640) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 516127) (lf 8265060189303468556360) (lf 516127) (lf 516127)) (node (lf 6510338079) (lf 1099009161364930670) (lf 6510338079) (lf 6510338079)) (node (lf 3326245) (lf 8707755005684329529380) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483200005) (lf 3309935) (lf 9003056061838852423768) (lf 2483200005)) (node (lf 130304812884133) (lf 117659287601196) (lf 130304812884133) (lf 130304812884133)) (node (lf 5973286921) (lf 1130512367651176462) (lf 5973286921) (lf 5973286921)) (node (lf 860233) (lf 675616913140924428) (lf 860233) (lf 860233))) (node (node (lf 42334217674757) (lf 14228414548) (lf 42334217674757) (lf 42334217674757)) (node (lf 93091568025198314593222676) (lf 7084333437505344225310) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728595) (lf 1130494776941264932) (lf 1728595) (lf 1728595)) (node (lf 68727329415253) (lf 90170020102166) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12013723795) (lf 918839882200670272) (lf 12013723795) (lf 12013723795)) (node (lf 499755) (lf 8265006131814288850990) (lf 499755) (lf 499755)) (node (lf 123709622509781) (lf 891813891691561016) (lf 123709622509781) (lf 123709622509781)) (node (lf 210014103650366) (lf 135253084520516) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1466531) (lf 6641539514444890226704) (lf 1466531) (lf 1466531)) (node (lf 106115624304824) (lf 9298167936022699835476) (lf 106115624304824) (lf 106115624304824)) (node (lf 1153045214564942040) (lf 90169080578056) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359035) (lf 1153022670817132582) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1543577607) (lf 3383707) (lf 1543577607) (lf 1543577607)) (node (lf 61026049777679) (lf 112162266251316) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044953874296258696) (lf 1130504671472320532) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 13429788191944845590572) (lf 140746883989516) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1171471) (lf 864777994370547742) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424645268) (lf 9298059819944828796958) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400632900) (lf 1130534359360454692) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9298262528114529304756) (lf 9076626829067826954262) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 116560313360516) (lf 1135017070347386952) (lf 116560313360516) (lf 116560313360516)) (node (lf 2056371) (lf 864790089736650804) (lf 2056371) (lf 2056371)) (node (lf 1810587) (lf 1130531062973005892) (lf 1810587) (lf 1810587)) (node (lf 3449251) (lf 135255500439656) (lf 3449251) (lf 3449251))) (node (node (lf 819750800901554310) (lf 7084333429808762830864) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 97926681115943860034904130) (lf 1130511267736879112) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925351) (lf 7305649318299359805448) (lf 1925351) (lf 1925351)) (node (lf 3293509) (lf 1153056755678101542) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208417415) (lf 963877532305375248) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 12885540928) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871693) (lf 1130511268676403222) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127590573) (lf 130851414065166) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96217938911371) (lf 94568939372588) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015777091735) (lf 8264925065921484406828) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106488855) (lf 1044926383417786406) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805122822326) (lf 107763280150566) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 963870386419851410) (lf 117653516173379) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12953559221) (lf 7896107283534492270646) (lf 12953559221) (lf 12953559221)) (node (lf 6241820749) (lf 140754334302278) (lf 6241820749) (lf 6241820749)) (node (lf 3162391) (lf 1153012775078117412) (lf 3162391) (lf 3162391))) (node (node (lf 3288637449) (lf 864770298527350800) (lf 3288637449) (lf 3288637449)) (node (lf 8412670172895966150788) (lf 738675560435449868) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 828737101985349640) (lf 6778560549) (lf 6778560549)) (node (lf 3375445) (lf 140751984590896) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 286725) (lf 3408215) (lf 7305793459875714990136) (lf 286725)) (node (lf 3825606665) (lf 7822320286348798918672) (lf 3825606665) (lf 3825606665)) (node (lf 98531217785703672605851654) (lf 137998104920076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443613413) (lf 1098953083654111240) (lf 16443613413) (lf 16443613413))) (node (node (lf 4899086345) (lf 13087522846) (lf 4899086345) (lf 4899086345)) (node (lf 3288719377) (lf 112163608428616) (lf 3288719377) (lf 3288719377)) (node (lf 990904631520952460) (lf 1130534358420930582) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449960527) (lf 7231862345302922264590) (lf 7449960527) (lf 7449960527))) (node (node (lf 783713206245908618) (lf 1008913530458210348) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 100617327796375) (lf 8264952087519248678956) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151174) (lf 1130534359494672422) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986815033) (lf 130853024677926) (lf 7986815033) (lf 7986815033))) (node (node (lf 1269899) (lf 138551552344142) (lf 1269899) (lf 1269899)) (node (lf 16980091053) (lf 9298122883533751631926) (lf 16980091053) (lf 16980091053)) (node (lf 1024093) (lf 1130533264412213352) (lf 1024093) (lf 1024093)) (node (lf 3440925) (lf 1098968476816900132) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335443) (lf 3228003) (lf 1153030369411907652) (lf 1335443)) (node (lf 26941055082509) (lf 117658348077086) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973286983) (lf 1130485979371716622) (lf 5973286983) (lf 5973286983)) (node (lf 16577798375) (lf 8707836055084459556872) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624254603) (lf 13422362659) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 123159530176596) (lf 1482805) (lf 1482805)) (node (lf 5302198289) (lf 16846225512) (lf 5302198289) (lf 5302198289)) (node (lf 17181819112) (lf 1153049057485979662) (lf 17181819112) (lf 17181819112))) (node (node (lf 79724123619464) (lf 918833290969448500) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362543157) (lf 954857684640317484) (lf 4362543157) (lf 4362543157)) (node (lf 9076798002144061472918) (lf 129752774836272) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1711436585126035516) (lf 118759604551736) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 999903581552459926) (lf 100065222246416) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292319) (lf 8265105225299742343240) (lf 12819292319) (lf 12819292319)) (node (lf 778271) (lf 140754334679156) (lf 778271) (lf 778271)) (node (lf 3375405) (lf 1153049058962374692) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 1153052362060709992) (lf 11074084997)) (node (lf 1062952877763674252) (lf 105564793733166) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 110514274869385) (lf 1130537656418992142) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742795) (lf 108861046964236) (lf 7315742795) (lf 7315742795))) (node (node (lf 112711552835723) (lf 14362894422) (lf 112711552835723) (lf 112711552835723)) (node (lf 103916265447573) (lf 8264952079822667284510) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916691) (lf 882795697320525860) (lf 14295916691) (lf 14295916691)) (node (lf 139104664576213) (lf 135249997512726) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5704425491) (lf 963875879145463872) (lf 5704425491) (lf 5704425491)) (node (lf 1564861) (lf 7822338317239982850094) (lf 1564861) (lf 1564861)) (node (lf 119311374647496) (lf 1130533261190987832) (lf 119311374647496) (lf 119311374647496)) (node (lf 17248821441) (lf 130855172161606) (lf 17248821441) (lf 17248821441))) (node (node (lf 125906229502117) (lf 7822131135164449013776) (lf 125906229502117) (lf 125906229502117)) (node (lf 140750441906360) (lf 698139315229851656) (lf 140750441906360) (lf 140750441906360)) (node (lf 876645) (lf 108860778528776) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 1153029267886997542) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764852231) (lf 3539327) (lf 4764852231) (lf 4764852231)) (node (lf 96218744414351) (lf 138550545711156) (lf 96218744414351) (lf 96218744414351)) (node (lf 15772262603) (lf 1071941933398343700) (lf 15772262603) (lf 15772262603)) (node (lf 15906726093) (lf 7305586271203111387150) (lf 15906726093) (lf 15906726093))) (node (node (lf 43432789794827) (lf 86866653634590) (lf 43432789794827) (lf 43432789794827)) (node (lf 30239992635415) (lf 963857187447881758) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307415701) (lf 140754334023716) (lf 119311307415701) (lf 119311307415701)) (node (lf 974935) (lf 107763145932836) (lf 974935) (lf 974935))) (node (node (lf 10256632915856606773254) (lf 963882483530252364) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1548349) (lf 9298059832039456702516) (lf 1548349) (lf 1548349)) (node (lf 1728715) (lf 1130537660042870852) (lf 1728715) (lf 1728715)) (node (lf 3227913) (lf 17181818990) (lf 3227913) (lf 3227913))) (node (node (lf 3288653861) (lf 7084360451406527102992) (lf 3288653861) (lf 3288653861)) (node (lf 117111747322053) (lf 1130531058946473992) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 1153011673687425032) (lf 1925315) (lf 1925315)) (node (lf 3260743) (lf 1071957873766367280) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 8560181064089500958776) (lf 1106053)) (node (lf 1400875) (lf 963849490866487312) (lf 1400875) (lf 1400875)) (node (lf 118210990497927) (lf 1130511268005314572) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547813) (lf 1153022668803866632) (lf 16443547813) (lf 16443547813))) (node (node (lf 79174032212100) (lf 11678277678) (lf 79174032212100) (lf 79174032212100)) (node (lf 35737416605713) (lf 123158724870216) (lf 35737416605713) (lf 35737416605713)) (node (lf 1062970472097415308) (lf 11141341222) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7449731119) (lf 9002749776382260445198) (lf 7449731119) (lf 7449731119))) (node (node (lf 26939175854093) (lf 819750800632234030) (lf 26939175854093) (lf 26939175854093)) (node (lf 9076653869361651925142) (lf 7379562415175108132908) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748167) (lf 140748629696550) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852466233) (lf 12348489776) (lf 7852466233) (lf 7852466233))) (node (node (lf 156136825651220) (lf 1135023665269669972) (lf 156136825651220) (lf 156136825651220)) (node (lf 4362592287) (lf 954868679756595264) (lf 4362592287) (lf 4362592287)) (node (lf 14832804045) (lf 1130537662458789992) (lf 14832804045) (lf 14832804045)) (node (lf 3359007) (lf 8560118002699601379364) (lf 3359007) (lf 3359007)))) (node (node (node (lf 872488965) (lf 3244397) (lf 9003074065242245660740) (lf 872488965)) (node (lf 59926403915789) (lf 98967589650476) (lf 59926403915789) (lf 59926403915789)) (node (lf 5973286981) (lf 1130494775464869902) (lf 5973286981) (lf 5973286981)) (node (lf 16040911047) (lf 9076842994153359736840) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155085) (lf 13691543628) (lf 1155085) (lf 1155085)) (node (lf 64324987412517) (lf 138553498501216) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510190609) (lf 16846274670) (lf 6510190609) (lf 6510190609)) (node (lf 7986896947) (lf 101165002326036) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731932296) (lf 1135006073083625524) (lf 9731932296) (lf 9731932296)) (node (lf 105565532897460) (lf 8265105209906579554348) (lf 105565532897460) (lf 105565532897460)) (node (lf 5973401685) (lf 138005084799024) (lf 5973401685) (lf 5973401685)) (node (lf 9445872513900345000124) (lf 135252279214136) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 303139) (lf 9664315408) (lf 303139) (lf 303139)) (node (lf 11806208975238779568176) (lf 1135019264605536332) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 123160269340830) (lf 6124958618387998687240) (lf 123160269340830) (lf 123160269340830)) (node (lf 3506479) (lf 891803990382477350) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221601413) (lf 3391869) (lf 13221601413) (lf 13221601413)) (node (lf 26941189349415) (lf 116559910174766) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107668906181) (lf 10403086356) (lf 128107668906181) (lf 128107668906181)) (node (lf 9224444023324234301610) (lf 17181016076) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552835717) (lf 15033983072) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702859460757) (lf 864777995108745246) (lf 134702859460757) (lf 134702859460757)) (node (lf 1744981) (lf 972867689868099620) (lf 1744981) (lf 1744981)) (node (lf 139104664461493) (lf 8560027923010472411158) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10182981059645083369476) (lf 918844280247222307) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 2056381) (lf 1008901980485697582) (lf 2056381) (lf 2056381)) (node (lf 761939) (lf 1130537659237564472) (lf 761939) (lf 761939)) (node (lf 3219847) (lf 129756868477016) (lf 3219847) (lf 3219847))) (node (node (lf 1026919682161262724) (lf 7084324422609508073488) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 680003) (lf 1130493675550572552) (lf 680003) (lf 680003)) (node (lf 843811) (lf 130851011411976) (lf 843811) (lf 843811)) (node (lf 3506497) (lf 8781623047872106397734) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9597689991) (lf 878296495001272336) (lf 9597689991) (lf 9597689991)) (node (lf 131403384938639) (lf 12214452278) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679437) (lf 738675561106538518) (lf 1679437) (lf 1679437)) (node (lf 16980484325) (lf 91268994875406) (lf 16980484325) (lf 16980484325))) (node (node (lf 81605370723237347941498886) (lf 1134993975838007326) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93696104730989123407855638) (lf 8265096195010743402526) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8117540287063797563540) (lf 1130504672680280102) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986667575) (lf 129753378816036) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782145171) (lf 1135019264605519939) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389140541) (lf 8265096207105371308084) (lf 8389140541) (lf 8389140541)) (node (lf 1663131) (lf 1044943975603830854) (lf 1663131) (lf 1663131)) (node (lf 3162383) (lf 747687701318516772) (lf 3162383) (lf 3162383))) (node (node (lf 3825606695) (lf 9297969740255699828752) (lf 3825606695) (lf 3825606695)) (node (lf 117111478853765) (lf 1130537656016338952) (lf 117111478853765) (lf 117111478853765)) (node (lf 8929278100447367282850) (lf 7305658325498614562824) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293515) (lf 1044942872669356080) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 9002983986652628320312) (lf 1597573)) (node (lf 15772000427) (lf 95668115193886) (lf 15772000427) (lf 15772000427)) (node (lf 963880284776317062) (lf 1062934733606715404) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449944167) (lf 8707745983091911983112) (lf 7449944167) (lf 7449944167))) (node (node (lf 109960827576452) (lf 13087703092) (lf 109960827576452) (lf 109960827576452)) (node (lf 3691421747) (lf 117661435084876) (lf 3691421747) (lf 3691421747)) (node (lf 5302181903) (lf 12349300792) (lf 5302181903) (lf 5302181903)) (node (lf 131407344877742) (lf 8560036925811680657422) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3288473615) (lf 918841538044854318) (lf 3288473615) (lf 3288473615)) (node (lf 1515577) (lf 7527172396562072010796) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 107762541953072) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693418338057388088) (lf 15570108464) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1288063580368977934) (lf 1135024764781297750) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 516151) (lf 9298167925027583557696) (lf 516151) (lf 516151)) (node (lf 6510338135) (lf 1130534364192292972) (lf 6510338135) (lf 6510338135)) (node (lf 3490079) (lf 8560172045895129923620) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409392645) (lf 3211631) (lf 1153049061244076102) (lf 1409392645)) (node (lf 95119232770189) (lf 112161729380396) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933166948361) (lf 1130504671069667342) (lf 48933166948361) (lf 48933166948361)) (node (lf 15503777959) (lf 1153055654153191432) (lf 15503777959) (lf 15503777959))) (node (node (lf 5167521805) (lf 639043) (lf 5167521805) (lf 5167521805)) (node (lf 64324987297813) (lf 774706002561171486) (lf 64324987297813) (lf 64324987297813)) (node (lf 1513262256589733904) (lf 2097307) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 9224480056519836713138) (lf 135249863294996) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570224147) (lf 1135007172595253302) (lf 5570224147) (lf 5570224147)) (node (lf 12886417588) (lf 7896026214343152943150) (lf 12886417588) (lf 12886417588)) (node (lf 6510288981) (lf 17181925424) (lf 6510288981) (lf 6510288981)) (node (lf 210014640652382) (lf 127556503011396) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1351843) (lf 138548129792016) (lf 1351843) (lf 1351843)) (node (lf 1441187618913452080) (lf 1135024762163740750) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 141302345474265) (lf 7231799291609604079624) (lf 141302345474265) (lf 141302345474265)) (node (lf 3391797) (lf 1107976775717486630) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7231862348606289805445) (lf 3506557) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 61026184060967) (lf 100067638165556) (lf 61026184060967) (lf 61026184060967)) (node (lf 1044953874296258756) (lf 85222083657748) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 68726792429613) (lf 828739301008605196) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 918828891648401546) (lf 16913031292) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9002857885867424759956) (lf 7527172388865490616350) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327403610133) (lf 1062939682415673380) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135041812513980596) (lf 140747555078166) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 116558232961156) (lf 954873077803057219) (lf 116558232961156) (lf 116558232961156)) (node (lf 2056383) (lf 819754093462863924) (lf 2056383) (lf 2056383)) (node (lf 1810643) (lf 1130512371275055172) (lf 1810643) (lf 1810643)) (node (lf 3326211) (lf 17181638744) (lf 3326211) (lf 3326211))) (node (node (lf 88859811120685952352403462) (lf 9297933711458680799248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728707) (lf 828747552714588168) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 738665108900970504) (lf 1990885) (lf 1990885)) (node (lf 3195205) (lf 9076843010646034153510) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10134610055) (lf 954842291477438480) (lf 10134610055) (lf 10134610055)) (node (lf 1071952929991475342) (lf 138550679928886) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 59928551661581) (lf 137998776008726) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980484269) (lf 108861181181966) (lf 16980484269) (lf 16980484269))) (node (node (lf 87420906365063) (lf 819749701120606252) (lf 87420906365063) (lf 87420906365063)) (node (lf 101717107957911) (lf 7084333445201925619756) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002018649834291348) (lf 1130512369261789222) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 135805928259766) (lf 17181212708) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 118209782145159) (lf 116553870327875) (lf 118209782145159) (lf 118209782145159)) (node (lf 499757) (lf 7896071254737473241142) (lf 499757) (lf 499757)) (node (lf 6510321741) (lf 1130534361642156102) (lf 6510321741) (lf 6510321741)) (node (lf 3457297) (lf 8707610890496253411364) (lf 3457297) (lf 3457297))) (node (node (lf 7046897703) (lf 9297978747454954586128) (lf 7046897703) (lf 7046897703)) (node (lf 7822338331541218279556) (lf 698136016963354636) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693637) (lf 9002758780282980319240) (lf 7315693637) (lf 7315693637)) (node (lf 3293521) (lf 140750776483888) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1153049060304551992) (lf 1597575)) (node (lf 1417261) (lf 109961766567966) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 1130537656284774412) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 7969885227341442498568) (lf 7449927719) (lf 7449927719))) (node (node (lf 5033271307) (lf 12885426211) (lf 5033271307) (lf 5033271307)) (node (lf 16308936883) (lf 14362001486) (lf 16308936883) (lf 16308936883)) (node (lf 5302231113) (lf 16845946950) (lf 5302231113) (lf 5302231113)) (node (lf 17248919785) (lf 9076689875064563744782) (lf 17248919785) (lf 17248919785))) (node (node (lf 3288473609) (lf 1135002774548742190) (lf 3288473609) (lf 3288473609)) (node (lf 4362543159) (lf 7822338316140471222316) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061571270) (lf 118757658394672) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056427) (lf 16509747248) (lf 2056427) (lf 2056427))) (node (node (lf 10551960982613777367054) (lf 86871082516496) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575607) (lf 9298077857433082495048) (lf 12953575607) (lf 12953575607)) (node (lf 778327) (lf 1130537662861443182) (lf 778327) (lf 778327)) (node (lf 3162407) (lf 9076689887159191650340) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3342703) (lf 9076843038133824847960) (lf 4630683653)) (node (lf 130303739076749) (lf 123156845821996) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047028745) (lf 1044920335231418382) (lf 7047028745) (lf 7047028745)) (node (lf 15638257865) (lf 90169349013516) (lf 15638257865) (lf 15638257865))) (node (node (lf 5167751181) (lf 14227767363) (lf 5167751181) (lf 5167751181)) (node (lf 101716973740197) (lf 783713201815928862) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 90170355744804) (lf 5839167571) (lf 5839167571)) (node (lf 8389566549) (lf 10066722838) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161207443) (lf 918841539252813888) (lf 14161207443) (lf 14161207443)) (node (lf 516147) (lf 900815588220796974) (lf 516147) (lf 516147)) (node (lf 119311441764553) (lf 1130512370469748792) (lf 119311441764553) (lf 119311441764553)) (node (lf 1720439936224313406) (lf 17181474884) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 1351717) (lf 6715326490739862650896) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 9298167937122211463254) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589668572) (lf 91268592222216) (lf 140752589668572) (lf 140752589668572)) (node (lf 3391803) (lf 7305793449980110340134) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617319431) (lf 3408255) (lf 2617319431) (lf 2617319431)) (node (lf 91276186993368266130636814) (lf 12080234548) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1044953874296242312) (lf 891797948303196180) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 13429720636300764741676) (lf 8707691942095406694412) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 25840603766799) (lf 900806791725080606) (lf 25840603766799) (lf 25840603766799)) (node (lf 1499191) (lf 918821190637289502) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 1130537657895387172) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135041811574325428) (lf 1153056754604359702) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1237015) (lf 112161125417036) (lf 1237015) (lf 1237015)) (node (lf 1400987) (lf 8265006135112823734324) (lf 1400987) (lf 1400987)) (node (lf 1827027) (lf 1062957274601717828) (lf 1827027) (lf 1827027)) (node (lf 3514795) (lf 17181769832) (lf 3514795) (lf 3514795))) (node (node (lf 1035927981531652258) (lf 7379481334988652527632) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926090784102505085681668) (lf 1130512367248523272) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990887) (lf 7969732104954111623176) (lf 1990887) (lf 1990887)) (node (lf 3342661) (lf 882806686598234160) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355901063) (lf 1134996725959720976) (lf 13355901063) (lf 13355901063)) (node (lf 3288719405) (lf 116561118134336) (lf 3288719405) (lf 3288719405)) (node (lf 130306960629957) (lf 891797948437413910) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 135249460641806) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96217938911367) (lf 107213927071788) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802505339063) (lf 7084360466799689891884) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426915254295) (lf 1130531060959739942) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913385) (lf 108862791794726) (lf 7986913385) (lf 7986913385))) (node (node (lf 963870385950048390) (lf 117660831105102) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559213) (lf 963870381587415094) (lf 12953559213) (lf 12953559213)) (node (lf 8389369941) (lf 1044953871208480856) (lf 8389369941) (lf 8389369941)) (node (lf 3211543) (lf 828752495148138532) (lf 3211543) (lf 3211543))) (node (node (lf 7046832165) (lf 7822284257551779889168) (lf 7046832165) (lf 7046832165)) (node (lf 1630279) (lf 1130493675819008012) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 882780298319101960) (lf 15906709733) (lf 15906709733)) (node (lf 3391829) (lf 1062977062656868400) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 90119) (lf 3424599) (lf 8560172056890246201400) (lf 90119)) (node (lf 7046897713) (lf 918813494055895056) (lf 7046897713) (lf 7046897713)) (node (lf 98531217821732469624815622) (lf 828747552983023628) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676933) (lf 140746615554056) (lf 15906676933) (lf 15906676933))) (node (node (lf 9740205138888510980100) (lf 11543085091) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 35737416622097) (lf 13422411848) (lf 35737416622097) (lf 35737416622097)) (node (lf 1062962225558880396) (lf 1098963531296833558) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449960495) (lf 7305649321597894688782) (lf 7449960495) (lf 7449960495))) (node (node (lf 783713206245908614) (lf 1135001675037114412) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 135801968320663) (lf 9297969755648862617644) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151126) (lf 1130537658029604902) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986683961) (lf 134151559610406) (lf 7986683961) (lf 7986683961))) (node (node (lf 4093812749) (lf 963886879429279828) (lf 4093812749) (lf 4093812749)) (node (lf 1564735) (lf 9298167919530025418806) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 1071984265065775208) (lf 15101305045) (lf 15101305045)) (node (lf 3473693) (lf 1107975676205858852) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597587) (lf 3309923) (lf 8560262135479863541828) (lf 1597587)) (node (lf 59926672416805) (lf 123155906297886) (lf 59926672416805) (lf 59926672416805)) (node (lf 7047028807) (lf 10403037198) (lf 7047028807) (lf 7047028807)) (node (lf 15638257863) (lf 8781623031379431981064) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 13422362691) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579237) (lf 138552693194836) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510206993) (lf 15838961772) (lf 6510206993) (lf 6510206993)) (node (lf 17181802728) (lf 1153056754067488782) (lf 17181802728) (lf 17181802728))) (node (node (lf 79724123619464) (lf 954862087988478004) (lf 79724123619464) (lf 79724123619464)) (node (lf 466997) (lf 963864884029276204) (lf 466997) (lf 466997)) (node (lf 9076798001593970114710) (lf 138004547862576) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020088509751603462204) (lf 127555697705016) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 999903581552459918) (lf 105562780467216) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819226783) (lf 9298122893429356281928) (lf 12819226783) (lf 12819226783)) (node (lf 15101321431) (lf 76974940848136) (lf 15101321431) (lf 15101321431)) (node (lf 3457325) (lf 1153055656032239652) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 9076897090125446414440) (lf 13221568645)) (node (lf 8707709974640019669132) (lf 109962840309806) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668906183) (lf 1130538755930636302) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449960523) (lf 129751768203276) (lf 7449960523) (lf 7449960523))) (node (node (lf 95117487743109) (lf 15033172003) (lf 95117487743109) (lf 95117487743109)) (node (lf 101716973625493) (lf 7084369466302363254814) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309215443) (lf 1130511269615927332) (lf 16309215443) (lf 16309215443)) (node (lf 139104664576181) (lf 6125057705276382412822) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3556941829) (lf 1135012670153392192) (lf 3556941829) (lf 3556941829)) (node (lf 1548467) (lf 8265060175009817395246) (lf 1548467) (lf 1548467)) (node (lf 123159866687688) (lf 1071957876786708536) (lf 123159866687688) (lf 123159866687688)) (node (lf 141304157438144) (lf 135253218738246) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 810742502000967812) (lf 9297870661063897497616) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 565315) (lf 10402988040) (lf 565315) (lf 565315)) (node (lf 942181) (lf 118756383326216) (lf 942181) (lf 942181)) (node (lf 3375425) (lf 8560181054193896308774) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617434119) (lf 98966985793588) (lf 2617434119) (lf 2617434119)) (node (lf 131403384971431) (lf 105565330604086) (lf 131403384971431) (lf 131403384971431)) (node (lf 13758980235) (lf 1098963531162615828) (lf 13758980235) (lf 13758980235)) (node (lf 15906726061) (lf 7969669057857863204878) (lf 15906726061) (lf 15906726061))) (node (node (lf 25840603750407) (lf 107212987547678) (lf 25840603750407) (lf 25840603750407)) (node (lf 65424633258007) (lf 1008893184392675358) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704738771093) (lf 91269867372582) (lf 134704738771093) (lf 134704738771093)) (node (lf 974903) (lf 108862657576996) (lf 974903) (lf 974903))) (node (node (lf 10256777044238822162438) (lf 1008918477656555596) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362575925) (lf 918833285265195060) (lf 4362575925) (lf 4362575925)) (node (lf 2056403) (lf 1130538759554515012) (lf 2056403) (lf 2056403)) (node (lf 3326217) (lf 135256305746036) (lf 3326217) (lf 3326217))) (node (node (lf 3825524773) (lf 7379508356586416799760) (lf 3825524773) (lf 3825524773)) (node (lf 125907840344261) (lf 1130533257969762312) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925283) (lf 747672308155727880) (lf 1925283) (lf 1925283)) (node (lf 3293511) (lf 140749836845104) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 9076689898154307928120) (lf 1138821)) (node (lf 3154485291) (lf 1134986279256702992) (lf 3154485291) (lf 3154485291)) (node (lf 127007083520135) (lf 891797947766325260) (lf 127007083520135) (lf 127007083520135)) (node (lf 15369543845) (lf 7305793433487435923464) (lf 15369543845) (lf 15369543845))) (node (node (lf 900799099506311300) (lf 13087653934) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4362477585) (lf 138551887888456) (lf 4362477585) (lf 4362477585)) (node (lf 5302214727) (lf 16845684774) (lf 5302214727) (lf 5302214727)) (node (lf 13503516619794991923246) (lf 9076536752677232869390) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1140973581) (lf 864786796906020910) (lf 1140973581) (lf 1140973581)) (node (lf 9076626847213796245654) (lf 864785691690139692) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748119) (lf 140754334040102) (lf 119311441748119) (lf 119311441748119)) (node (lf 7047159865) (lf 13153894448) (lf 7047159865) (lf 7047159865))) (node (node (lf 156136825651212) (lf 1135023662652096579) (lf 156136825651212) (lf 156136825651212)) (node (lf 532543) (lf 963875879145553984) (lf 532543) (lf 532543)) (node (lf 16980353237) (lf 1108013062084804712) (lf 16980353237) (lf 16980353237)) (node (lf 3408159) (lf 8707691955289546227748) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409359877) (lf 3309933) (lf 8560262136579375169606) (lf 1409359877)) (node (lf 90671650296583557193433100) (lf 100067101294636) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7047028805) (lf 85221681004558) (lf 7047028805) (lf 7047028805)) (node (lf 16040911015) (lf 1153049057083326472) (lf 16040911015) (lf 16040911015))) (node (node (lf 3020005387) (lf 13690830915) (lf 3020005387) (lf 3020005387)) (node (lf 31339638464533) (lf 6420241643651337650206) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510157841) (lf 16846323828) (lf 6510157841) (lf 6510157841)) (node (lf 16577896691) (lf 107762072190996) (lf 16577896691) (lf 16577896691))) (node (node (lf 1543675923) (lf 100066497511478) (lf 1543675923) (lf 1543675923)) (node (lf 105565532897460) (lf 9298122878036193493036) (lf 105565532897460) (lf 105565532897460)) (node (lf 53332287348809) (lf 135250333057072) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445872513899808129212) (lf 17181376568) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 319523) (lf 116557896908816) (lf 319523) (lf 319523)) (node (lf 1441187619047702584) (lf 8265096220299510841420) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843297) (lf 639585917098639368) (lf 1843297) (lf 1843297)) (node (lf 3244337) (lf 972868784883105830) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (node (lf 26941189349391) (lf 117659421818926) (lf 26941189349391) (lf 26941189349391)) (node (lf 119310502109321) (lf 1130493676355878932) (lf 119310502109321) (lf 119310502109321)) (node (lf 1941613) (lf 6789140486433576091660) (lf 1941613) (lf 1941613))) (node (node (lf 774698310208405636) (lf 16912449571) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702322458773) (lf 7822284265248361283614) (lf 134702322458773) (lf 134702322458773)) (node (lf 46734814781461) (lf 1130522264732368932) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664330421) (lf 8781388851895389683734) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117110136283283) (lf 918844280247222339) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564851) (lf 1135002771931119662) (lf 1564851) (lf 1564851)) (node (lf 778323) (lf 1130538758749208632) (lf 778323) (lf 778323)) (node (lf 3227907) (lf 130856380121176) (lf 3227907) (lf 3227907))) (node (node (lf 8412526040113556504708) (lf 7379472327789397770256) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1614019) (lf 747682759421771784) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 135249057988616) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522881) (lf 9076770953051996094502) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10134560903) (lf 878300893047848976) (lf 10134560903) (lf 10134560903)) (node (lf 131404458745999) (lf 116560447045686) (lf 131404458745999) (lf 131404458745999)) (node (lf 7315497029) (lf 747682760361295894) (lf 7315497029) (lf 7315497029)) (node (lf 15906676941) (lf 9529851918) (lf 15906676941) (lf 15906676941))) (node (node (lf 81605370723245044590043142) (lf 1135014319085289502) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 93696104703966975552176150) (lf 9298113863140357341214) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834406036) (lf 882796796832153638) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 135805995245751) (lf 130852890460196) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 100615985488007) (lf 1135019269370642508) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094074925) (lf 8265105214304626065460) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956932425629850) (lf 1130531063107223622) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3211535) (lf 6789149506826970382372) (lf 3211535) (lf 3211535))) (node (node (lf 3288653833) (lf 7084369458605781860368) (lf 3288653833) (lf 3288653833)) (node (lf 125908377247941) (lf 1130538755527983112) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 7969741112153366380552) (lf 1876069) (lf 1876069)) (node (lf 3178833) (lf 140750642249776) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 9076770962947600744504) (lf 1138823)) (node (lf 11745452171) (lf 98966650126366) (lf 11745452171) (lf 11745452171)) (node (lf 1035937878814244998) (lf 1130533258238197772) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274567) (lf 8781532959386884407304) (lf 7047274567) (lf 7047274567))) (node (node (lf 1138699) (lf 12214255651) (lf 1138699) (lf 1138699)) (node (lf 92487031301390908245950482) (lf 123158993305676) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7449731087) (lf 13154607172) (lf 7449731087) (lf 7449731087)) (node (lf 16040960233) (lf 972855590743572494) (lf 16040960233) (lf 16040960233))) (node (node (lf 26939175837705) (lf 95668451000366) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737953558581) (lf 900814488709169196) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441649815) (lf 138001863180336) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693417238545760312) (lf 15838576688) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1288081172555022350) (lf 1135024762163740739) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4228243487) (lf 918844280381472840) (lf 4228243487) (lf 4228243487)) (node (lf 6510338127) (lf 1130537662727225452) (lf 6510338127) (lf 6510338127)) (node (lf 3227941) (lf 8707745998485074772004) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483134469) (lf 3244399) (lf 1153052359779008582) (lf 2483134469)) (node (lf 130303739125925) (lf 11543363628) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259970569) (lf 882790748645785614) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 1153056753664835592) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42334217707533) (lf 1597518) (lf 42334217707533) (lf 42334217707533)) (node (lf 93091568025198314593337380) (lf 8264916051025648255006) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1513262256589701136) (lf 2097403) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 2007157) (lf 17181081620) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 900825483422752832) (lf 10134659219) (lf 10134659219)) (node (lf 516157) (lf 8264961095818015064110) (lf 516157) (lf 516157)) (node (lf 5973385289) (lf 882806692436803640) (lf 5973385289) (lf 5973385289)) (node (lf 210014640652350) (lf 130855037943876) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1368227) (lf 6346391609265000529936) (lf 1368227) (lf 1368227)) (node (lf 141300197744825) (lf 1135030259721961550) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214564942040) (lf 7969669054559328321544) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3424565) (lf 140748628820006) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (node (lf 61026184060943) (lf 105565196386356) (lf 61026184060943) (lf 61026184060943)) (node (lf 972888033719779464) (lf 137998641790996) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 68726792233005) (lf 891789696731316236) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828891447050372) (lf 810737553727979550) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002839869819446395028) (lf 900806792127774750) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 51132995510293) (lf 1130533259848810532) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135041812513849524) (lf 7305739397988488773654) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 116560313360530) (lf 963880277192015939) (lf 116560313360530) (lf 116560313360530)) (node (lf 1466539) (lf 8264961099116549947444) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 1130522266879852612) (lf 1810635) (lf 1810635)) (node (lf 3350935) (lf 130857453863016) (lf 3350935) (lf 3350935))) (node (node (lf 100617059360903) (lf 6641611572038928285712) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613893) (lf 1130504670667014152) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 6789140484234552836104) (lf 1876163) (lf 1876163)) (node (lf 3227973) (lf 1153049059096592422) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208351879) (lf 954870333050617872) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260750) (lf 109964048269376) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130305886871749) (lf 1130504671606538262) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906480301) (lf 118756785979406) (lf 15906480301) (lf 15906480301))) (node (node (lf 96216999387271) (lf 918828892922937388) (lf 96216999387271) (lf 96216999387271)) (node (lf 135802102669491) (lf 7379481350381815316524) (lf 135802102669491) (lf 135802102669491)) (node (lf 1761367) (lf 972868789379727398) (lf 1761367) (lf 1761367)) (node (lf 135805928128694) (lf 11140464678) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 819742003734659206) (lf 116561319460942) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8389107757) (lf 8265006136212335362102) (lf 8389107757) (lf 8389107757)) (node (lf 8389402717) (lf 1098987171132375110) (lf 8389402717) (lf 8389402717)) (node (lf 3277077) (lf 8781397866791225835556) (lf 3277077) (lf 3277077))) (node (node (lf 7046750217) (lf 7379562399781945344016) (lf 7046750217) (lf 7046750217)) (node (lf 8412634141899923931268) (lf 1130484879725854732) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 9076545756577952743432) (lf 7315693605) (lf 7315693605)) (node (lf 3293523) (lf 1044953867785797680) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1204363) (lf 3539297) (lf 9076897063737167347768) (lf 1204363)) (node (lf 26941055131661) (lf 112160789856286) (lf 26941055131661) (lf 26941055131661)) (node (lf 4899528773) (lf 1130538755796418572) (lf 4899528773) (lf 4899528773)) (node (lf 7986798663) (lf 8560181037701221892104) (lf 7986798663) (lf 7986798663))) (node (node (lf 5033287691) (lf 12886237248) (lf 5033287691) (lf 5033287691)) (node (lf 12282388627) (lf 15033172046) (lf 12282388627) (lf 12282388627)) (node (lf 6510207053) (lf 14496784472) (lf 6510207053) (lf 6510207053)) (node (lf 140753462198504) (lf 8781623034677966864398) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 10035244958226898321416) (lf 1135014320159031342) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 4362543159) (lf 7896125292435443646508) (lf 4362543159) (lf 4362543159)) (node (lf 8191327264458147414166) (lf 138003205521456) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072701) (lf 2097200) (lf 2072701) (lf 2072701))) (node (node (lf 122606218043535) (lf 94567664025616) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575599) (lf 954873077803106376) (lf 12953575599) (lf 12953575599)) (node (lf 6376054815) (lf 1130538762373087342) (lf 6376054815) (lf 6376054815)) (node (lf 3227943) (lf 8560262117887677497380) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 1153049062452035672) (lf 4630814725)) (node (lf 846771849111306380) (lf 138550008840236) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 57730333745161) (lf 1130531059349127182) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241481) (lf 91268860657676) (lf 15638241481) (lf 15638241481))) (node (node (lf 81000834017446539126980612) (lf 14228676692) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716973740181) (lf 8264925058224903012382) (lf 101716973740181) (lf 101716973740181)) (node (lf 102158438002440724053245970) (lf 137999715532836) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389566517) (lf 101165136543766) (lf 8389566517) (lf 8389566517))) (node (node (lf 7748434236364146507923) (lf 105558351306816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516139) (lf 7896107279136445759534) (lf 516139) (lf 516139)) (node (lf 123709622509769) (lf 1130522266074546232) (lf 123709622509769) (lf 123709622509769)) (node (lf 17249050849) (lf 118760544075846) (lf 17249050849) (lf 17249050849))) (node (node (lf 3557138469) (lf 7084261372214724771856) (lf 3557138469) (lf 3557138469)) (node (lf 1153027620231151800) (lf 698134917183275016) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589668568) (lf 9127198728) (lf 140752589668568) (lf 140752589668568)) (node (lf 3473723) (lf 8560172046994641551398) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4764803079) (lf 3441023) (lf 4764803079) (lf 4764803079)) (node (lf 91277957943850287122169894) (lf 116560312827956) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1663051) (lf 1044920335634071572) (lf 1663051) (lf 1663051)) (node (lf 13429788191944845393964) (lf 8707754992490189996044) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 43432789811215) (lf 900827138461597726) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339772796967) (lf 7822338308443889827870) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400518164) (lf 1107975678689460260) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023543) (lf 91270471270436) (lf 2023543) (lf 2023543))) (node (node (lf 30238650327059) (lf 112163272900684) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056363) (lf 7527172400960118521908) (lf 2056363) (lf 2056363)) (node (lf 1827019) (lf 1130533261996294212) (lf 1827019) (lf 1827019)) (node (lf 3547567) (lf 135255768875116) (lf 3547567) (lf 3547567))) (node (node (lf 1035923583015338118) (lf 7527055287578597376016) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926681079912863791333380) (lf 972862740790706184) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 8560027915313891016712) (lf 1892547) (lf 1892547)) (node (lf 3162439) (lf 891813885987192880) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13356032135) (lf 1135014318145765392) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622125) (lf 117660629778496) (lf 35737416622125) (lf 35737416622125)) (node (lf 121509793800333) (lf 1130512368188047382) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127393965) (lf 17181032462) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 6420178585566483398790) (lf 954857684640227372) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101717107859607) (lf 7379508371979579588652) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426781003847) (lf 1062940781927301158) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986913369) (lf 118758396592166) (lf 7986913369) (lf 7986913369))) (node (node (lf 963870386419851398) (lf 123158389325902) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16980123837) (lf 1008906378532208694) (lf 16980123837) (lf 16980123837)) (node (lf 761941) (lf 1130533263338471512) (lf 761941) (lf 761941)) (node (lf 3277079) (lf 891802890870849572) (lf 3277079) (lf 3277079))) (node (node (lf 3825508361) (lf 9298023783451228373008) (lf 3825508361) (lf 3825508361)) (node (lf 47834058006599) (lf 747682759690207244) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443580645) (lf 891787497708060680) (lf 16443580645) (lf 16443580645)) (node (lf 3424597) (lf 140753058463792) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p31608 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19028d7c7e70d1e205441d51ad84aa1a3a8d5c30103c146a61e3803307c1467e1e7919ea34f1e0c3c7514384320d8a3ead1430fa9469635786f2a33f01448cf51a38c521de28d0c6230d29467e22683f8a33b0f2430f84f9080d466e006801d0c16138c1fc5199a19a1f823d0c8150f41465e2af84828a27178c34a450f8a26143c2b74525878e17e426883e08a47148c2ae8524a1cf01fc8735195898214828c9c6af0c1617b28c8c60b09c644ba3cec3cf0f39463e30f8503080d46360378090862318c40398418861f0c3c1a7831081a7010409080d2a31717fc320477190821dc28c4c011001a05da41cc00d02f1104e1e884128eff20e43bf518788a6024a16dc079082d0b5e16d834705ad46162cc839b23071ce48c0d05f033145fe2c3917d8b4e16e2865c07f219505fe28a841282f705fc00c817aa2f70c8c8b95179a2f245ec77581ff1e4d45ee101820b1dc545e66e48dc1040236ea8bbc1b50096071a8bac38d0b3644428b9c32914ad1b762c385410b711b5e36e85d50dad45c62c5873f0b7902de2c080b72226195c11888530f4f20fc3d341cf8c1e073a8b7c0a1019d0bf634a86a085ef0bf417b8362a2db0e8c184516b826e05e2069c0a101a51bee38c87468def1bdc2ee86faa11f0604847856e83c718cc0f15169873e43922e0c3cf0b0e16241fd45bf8b82154c2df516790ca1f0e1a187d10f850bb6176916590be1ee642287b8a2c70904124821301a145862d485b8a2bf0284068515d830a03428adc4c30d6945660508100a2af06e41098028a2ab0e7c1dd5153803617b2821c621080b0f24202501fa03e1c2c3849016a03f407c3879042a2a30f240358406a29f0a641b150138e021bfc809514d836e18bc2f644cb827a143c265514b8252024a8a4c62f00e2077a8a3c06d025145168a289ed0d7a27aa8a2c6bf0d8228428a1c8490ec51ebe42087ae8feb20543fa5141a2561fba3efc7df108e1d8242cc85910b61fea6fbc1f1041237da89fc019003e040289ecd2d22771bf46985139887a109c5ee5137842209c26a6cd4d055e31a289ac14b0d7a31a2899c4db226321443ffc8450ffd44be1e7844f008e0fe2426c5ed0e361ac42b74799835a1e640e043ad87160eb2421c0db04c51d664268759103216c2389c8510e261d6e3ad8842a25b15dc39043df878e0f7a200c3c9080144ae42387dea25344a48958f0103ca3baa895c1fd03e23b7a894cee11e2a07ac77b51278ab615b42425125936226940b1899ca247149c2a25121878e17c421783dea23f08441b1511d8236045471c511b8d9e1cb206cc13702a9035606a800f01b1444688885b0a23316341f28484a22f0e5c075819aa20b0e2c88246cb8d961b142f651158dca1cd2889c3770cae1c92888c3b10f23206c40e87cc834b06040d2474d8a0e43143c8472f8b6213540c643c58b221cba0adc7190e5a1cbc35786050bd9055e0ab801102b50f0e0da80450c1a0b240e64095878a0d141e14093812a0034049474b80161d343a5441b80fa106a887c73b0a37417440b441b87a2146c318841aa21b18041f94779836e0bfc0f047538ea61de2885c2a106c544262c68488a20f0a64185510586da0ec2881c01f02f144061c18385039d43fe09b817ca1fb0f3c0da8053005143ee260856ea1f3110c3cd50f7842208fa419c847106531066218c410add43d6307805307ed1f6e40a87da8df31abc37c479b8c4e43c209cc13906c51d5e3ab879a81570614055441587a21052878c3d1082d439e1e890f08f1b439c3c650f38d0609da878c635082d43be31981e0a1db06dc0f150eb827605da874c13702ed439e42d8816a1cb084413b50e38b1a13b2870c63121bf0f4420d50dd87a218d420d50db836e18d40f150d9898213ca86bc7d70ed721043b550d586fe0f023bbc8390eed20b6420882ca1a7162424250d18b160e0c867c7190e5d433642487d4a19718d40f050c98f062062863d0691031200e401885b1095202640e8808a18b1d6c40347998fb620543cc50c386fa428a860c7b7108a1e1285fc6bf06e61c8a85ec7b7108a214285dc21104e542e61da8854a16f063c39280ad0c9e428a85ac62b0de942ce39c90b1a0ba212a857c85d215b41a484b50ab86fa0eea84bc371212d42a6189827b86ae09ea853c1b903760d8a852d0a1075d428e1088244a143414c39d509f88ce15ba84ec719070a19fc398509b8dfe1bf47a5509980ea040284bc5850d7e1c8a84ad07f075d424e3e48783909e1e0a848c32f1e19069e07e81a6a11f04f40d247b58f92213c3da508d87a60f542b7508b8a5a12f426e5089857a420a843c18d0e46050435b84eea10b0a64841c21107020d8a840c585031941fe83487c8a0fb0c9452c507b852a0bb2410c5850e451e7630583f8820f211c3ce4105820a005c08347cf90ca0eb43afc75f0f9d1d263a488210b9d41e639d907784c241d643087ab907e1eaa839c5a50e751ea642d87a8a0e304dc014506f819a0912836c181034d41ae26084eea0d3213c4265067833641963e3906390b61e32830c19b20bf218c3cac81d0f29417642d8858a0b702b4122505986f60eea82bc381048141561d8905390b2216c3e3475d87160dac13f83b101661f340c783b58eba1e221d9c3b5066e0eca828c57906d60632827c59b071a0662826c4650905) (ReplayFast.packedGroup 6 0x64c0775121a44a216a86bc5f5013200e411480bf21ae0f7a413c0632252112c77341938326209c0ea46f99de61be4778511b899a00f41f04ed188de4482765d22509653a3e775870f1dc53a363c483329d0f0b2c27543bf873e0efa742c62d21bd17e629889b080cf162424140639cd6018c0338071083217e47734e63829e04fa42dc0392235019e735806700c617e624a8a86881317e41f04067a2524454773406380c6019c740807108323a14188c0470121019e90b80631cc6216c0338311222a3a1c74286210c023b3c2368093021648f42a391cb1d1e16bc3118503108a10248a084b4862347ac74491930622464474786fd1d19018e031807122960242763c34506253a2e91780ec80c7024c0858e8b243a216c90b85470b5e490c7638edf012604a40858ecb1dc2472c84286231dda018c7774ecf808e3b2630083f69d8f019424a8ec91d8e011c30091cb0c420fdc91e862308da3b4476784b504b61fbc083912b03aa1bb42045243a43a3b9a920c1151dc148fe2af85bca47b1894320523b8742068291cc2071dc1487e90f8ee6a39f18948e752379696058c59951a58c4a469291ac9e9064a27ea42dd21d10b521064208f8d1ede07c47be523389b22e62918c5c307bd3b2e773841f1dc93b26765841f1d9148be3b8874ea45b1634915c4ed2453159424252278abe16e2912c7f30fad488e2d481a2a44302643a5521f9dd213ec75d521d80e6105288ac07310393a2e88a80731d15486e23380aaa4333324665856ea1530e8c8545217a31a452e020914aa42b11c41ef521387be170c2024e859d0e107c74252118a622a2a903c617080947ae74484271d0d464e744842f1d09463e30b840522f7450425b511b88e2448288ac4151d150b3616684eaa0270e8c1854e8b9dd6109c773485b9dd21094773484f8e8a0252424c3a5108f16a48364845892a124c745484190823e0c0f68f72908307d41038f6c907f18bc0ef482785ba05ea412c7770015106631a8418903b189c20c472f8af21cba40dc07b240d1dce03690f080c7018c3b948158c3647aa05bc377016d204e1e7919290230f248c7480f875245ea406c6fd2025202e38c911a8fa3167488a41c1835a07021edc3c707b50f761e383dc87c70f1c1f141d5835e0752203c3c9080d069e1d381a688070f242014409879210223c5c7d10f151fae40e87ea8f8b207440d47558f8a1d523b3c7c50ecd1efe40a87be8f7b20543de47e7902a1f9a3bac83f0ee91ede42287b68f83213c3e047b1909e1ec23f6c85b0fd9118e42084628fe721043f9476990921da23a8c8470ea1173e41385ce8ff320942e74551902615423fbc80f0aa11fb640585508fd720442a847c1901a154225fc7f9097d1efe3fb84be88c71fac23147bd8fda118a1a1c7c106851ece3df83428f631ef41a142978f660a5a3a8c7b1052d002e3a8800a8e9f1d3c00547558eaa002a907c62100d61254202520d8c5a104a8eec06523b945fe29d917e86230f4418842db87a20b6a0e7c1b5039d456e38d915a89970f54265504380d6410a1e2c7190789445e2d19116a1570e7c8555101836a4402886c3cf221904fe0c1813e8d6b1c6c35a421b8372086a0efc1b703bd07760db81dc88d70f4c23541cd836a07320e4c1b50391072e0da81ca83b706dc0ed43f5879e0fd21fdc3cf07f5193638e864c8e5b1c64396472b8e321caa394c7190e5110661e88418838f06d40e341a38302068a0d4c181035106860c081a08e631c64398482186f220821fbc3cf07ed0fce1e783f2a1df01ec87751a380f6468a86dc07f21b543d61e790f4a13b164484e520b80ca01ac740520986620dec1995207836e05ec07c81da849303c4014424384860d241245205888a43c28dcc07321bd099e2a8834304ce20428a4c62d21e1421630391b88f130e8c842426b8f120d0c133c81d0f81078603881b7229218bc133826b03c147161dc91c4a40701c441e47a38f8a1e8a900c467091107860f091ff85e60d8a8fec62b0a2642d28fdc62b0de547e6023844f231947de046800f020543be0db830721dd47d61808332a3e706dc180863303b920f60db883c82ff18c40bf47fd909e1ff28f8d093075547b61e491eca3df01fc86e43e1878e0f820f1c07b036e0c1c0f150cb836e432a8f6c4fb080d201e2a88807108a203a865c2ff219546ae03c90de907b18cc8d548378d5e208e31986f28f3f173c41a88491045105e31383d100e6105a3b9c2530c4206bc1e4849b23d620dc41e88410f8a1f8c3cf8773081207540b180eea3d7126c8f4c6430d1d20ae424882a8edb211c3b651e7908220da8f2c2290bea11d48e151e3808602428cfc601233d478610b8270a33f13948cf47bb90b61eec1a151df89a600f40a651dd8c36126c20251db87a2189c225841689eb06dc86544f189e2155427a46f98c4a1be21fcc3cf07f1476620291d781da1dc43f151d586ae09c28e9c5ed04321a4413b51d1869209c28e7c6410baa1bca8e6c629239711448d851c9807a134c09783e102ce1f4c3bdc8470ef5471e181817ca3730f3c02691b8a38b0b1419a42bf858a0afc1b151c38c8619728e0c2cb02ad46fe0978166a37b177c2f08028a3770bd41b147a18f421f9a8dcc48107ed11fe23f84790add46de42488230b9d46d60db81e0a367189c22191b18c02)) (q (ReplayFast.packedGroup 6 0x33529bac5d7039535762b681830ab606140db8029079e175c2459375182a35740e58cd49abb0f3c6ae822508e223e29bac55b0ada0f3c24593750ab615b41e7848b044e23e49bbc47308de302a9bac5d726ea08a423988f8a6eb072c5fd5373844e2fea405c58f0706202a93dc63500fe49ea0e4c2c903914dc605e818e8ccb199433785eca6df425439247cb8f721f2a9b6c16b02e200a29b5c6730b22130429e83e5269e13ac82686caa6d316642bc87c0a6cf148c29384c10a914d9610b8276a6c70f3c1e98482a6c319b433185eca6bf1b1c36685eca6bb1664982851b0b614d6e1d285ab02e606929acc5dd0ba21b629abc45d08ae189c86f53558af24d229a9c3a502de06829a8c579269243242d8534f8c7a102c22a534d8aca157c290534b83361e363c685b0a6930dd4059818ea17b17442ed86810d413e8605680db02513dd6325846a9bc30da413f9348857737847d081f71ee909e685e82ba84eb09e41a88274a693083c11853478ce6120a980c59f26014d1636f830aa6871b942835341900a41a495a42618d1a098299fd0530e714cb62c5932ca0ef1a3483b873ca67b18cc0ee533b8aee42fa99cc6c305714cde264813ea66b0dfc867533386fe1d0c1e0533180ee076a98cd31910a141ce1cd9072a65f0dbc0df832705754b6e0a092daa65b1d0c86751678dce0a548b38738a657075c19853298d7e1b94993c713104143ce06d90f2a64b1eb413053238c1207223d6c7950f594a7e2c3929ea6430d0415b531f8e82025298ec6570b021c9a889c5812225141e25e852d0a0d4c6e2d385bca6331ffc26e531783ae45b298ac6710ccf199c2f65313871e4b962ce92e4a6231adc410530f8dca4c361c78738a617215c95a53099012141a983d05d260b16649514859897a14b437284dd10b21ce2981c59f20ba4c061cd92e4a167167c1cd86e521664ad2967c385259d4bfe2c485b8a5fb031c0608028a5f7157c24452f98c0e0fe297bc84b20ba4bd62d292a2a5e741fc39252f189de159424452cf8b164b3a977c60b07ed4bb631781dca5d701dc13b52e983d23ec2400c78b10014b3e39f92cea5cf1cfc2df52e58dca1ce2971c84b217d4b861bc85850c9e1c9296fc37d25594b76260851ea5b71adc16a52d983a60baa5bdc6e50dce2dea96bd22709114b561bc8724a5a701dc0144b638d7a1afc5b152d180da0422967c675219d4a66094812d047e01b494c52cd8cee4b2e0658244a59315f485f52c786fe4ab2950c3a725414b161cd90610e714b0e3188412a58302b43278244a57f1a3439d52bd90ba4aee83490bea57302b40c852b78afa1af439152b58d7a2082959d0b10e454ac63ad885e8fd71fac43152af8ffe136a956c39f07814aae1cf8276a5531bb439c52a7a0ba4a8a952c5a125470e543738738855b0ab4119529f8b4e4a7a950c0f9108d4a7e29d85baa53b03e413b529b8c52077294cc045012120264048862a52f18340e4471790a21d6c38b5295873a0cac82c5293809e071a948c15d0dbe0c32947c60303914a360e481c70ba200340ef528b80fa1052944c7750f254a1e4d689a101d62672942c603250701140e5511588964452838c07520e14a062d581a4a4ff01e48a4440989b2102286ec07721b946668cc9042a4df183c9375269809e49a293ec5ab20d949ee307805323d51de603d8778a4f300640a95277809e183416781cca4eb01341fa52738c1e014c1fd52718bc6174c36c526f80a60fe2936c5110a1a15ba935c05323d949a63019267858e0732932c07f21f1498e03e879aa4c317ec1ef52158bf6485292fc4650c99497614c830ca4b7189c16d5259889a190292bc62724ab111c32052538c521902928c63503bd493e30d805f005a124c08c91dd8fbe101202cc05923b9493620e8640a3bb47743efc7df010d08e61618238a49701c404852498c1a0732923c29907460c32922c5530a41490e1c090a2a483032c243522f808a01c48f6521f8c06072a8c7c495231d485e2ae85b8847308e40e35213893e26b28f6c6290c0647ae8da81df039a1e240e551d78c1e07328e9c27f133d471630781caa37f01bc0465193808a071a246c07323b5121e24385570919452e33b86a0849304dc124916aa1bb09b441f4ee580d247b2031c0631cd53aee1ce83bc9d5300e423888148f671e9c3d94e8f8b621f0440c481589661fc43f790cd2256484a3f2c06523ba095c8eb470b8a622a7237cc63303bd064e150915a81df08642f6406381de01c4031841d0df20ff424a80650e16480c6448c8b1de6187c20287e30fca479c3bf819308a618a48d181df236a487c75d824b05ba46fc77a8ea9238a078434e8eef102a3bb20c9c49500ca10749018ef30c3e10143f090cd1dd6064c37e8ee91de2113c77285f12482463c2d78543099a139c1f0803d1d5120de3728a9c8e171be424a83fd01de01c40db80631dc61c2c22986291dd2077c8da870d0e0e0e8c7788ef30bfe1abc87791d3243e25f2385cee31dd61c143858ef3106e3bc2413d19923b91e8e051821a8df31be4773419383263baa37cc0ef00e243720c9ce8f0e06480c77940ef9cd63b7c920882700c610740c9845308a23b847728ee900ca483c3f487a30c42094c0ea82dd092a1f8c3b880ef01da000c3f090cd0a4a3aec17486f883273b840f88eea81df) (ReplayFast.packedGroup 6 0x331204dc35d00ba30542b6855b079e1214648835304e2026c0b285c7a6ea133e34b937882cb245448c8471092a30da04dcbff17ea1254129891880bb06140c190fd0ada156c24281b500620114014805d19222fe40c28183036a011401490fd192e156c2b48471083e254464681f103da328c64a845324d213b464f8c4d09a6258a02ec3d1193500c62e3803100ba32449ce8b4502ca30542e484cf0ea211c4607809b030d1d466a984930d2e3582267c5c700621724648939d168a059460a856d0306158c2ad8569030a43f434b84cf092607ec66c4187830e303a018c183030a00c487e93a08b93171c5a285c9181e10a4648811d182a4e740b287510c364e9a3a8c05f23b917262e3805d19224e745a28165182a11c43a88d5308521a5c2e447518b8e32449ce8b4502ca30541ae81830696061487e823f030a060c87e856d0ac6156c2b484cf0d3a06140c190fd08521d441128ce28ea306140c190fd079e158c2ad88fb162e00a422683ed0b6e2c940fd8b290a6a3332003c41f007212cc75487f1000e1da405f405d80ba171e6488b45273a2f140b2405d99222d142b681830ac6156c2b4818500ba10a42188d5321fa133e0fd921880bb324408e8c15273a2d140b28183030a0174607805f03f62fec87e93a118161a5c40a81878926306204dc495270e2fd202ecc9103f600b4648811d273a2d140b2856d0ac6156c2b4805d2432017c10287df0b8d017602e8c91023a4e745a28165030e06140c190fd1aa600b40f7820519e634ec31481df236a468c934824b05ba31f404d8c5c830f00b4648811d00be1f7c0c342919ac20a4461b418780ba324408e939d168a059460a8205030d0a4686e8cee830f017c0c2818321fa00b414884cf030e1d448218405246233ba3a8c493092a1a5c2b6835d0ac60d4c2ad8569030a06041399372830f017c0c2818321fa00b431481df236a468c12582dd0d2e17247548493030e026c64145c9a49e3582267c05f0fba1d9c043429180be06140c190fd005a34dc0f78ceb099e0a422e1c4930965133e866876907be33fc2e18c33080a43742498d4680bb00b4648811d182a4e745a281650bfa0874112805d0ec61d843b290cd22561fcc26785c70d2e06140c190fd1aba013c2e484b3092634ec6a98c5d039210246bb45c99ac2061c6a384090392366a2e3c56d0ac6156c2b492191982017c9bd91a3107a31b44088cde899f0814648405d99224e745a28165099e017c02e805b19e631f48d184d7840a34ea267cc91005a099e08e8086830f33646a3926918c905962b681830ab606146088be31ada00b408e84290792017c0b28187044a33440da90fd090a11646ac894d12a202bc014804f18be099c148c763010d099e866874b028a0f720c3cc1117c635b408e816500be10a4016856d0306156c0c281fb19a206d487e848508b2356458a89510052013c0e18c5f16be052c04387d507b905960c1818508e2356487e809d83f6334204dc05b025e021c3b187610eca43343b4877b0f5e0f7c1ee80bf02ce059414885c70b92135c267814b013a026c0c3859f071a1d441334b45a73a328c60a85fd168a158c2b490f917aa432c92b883d0a424d5c40e4bd5992230545e2869d040a35425e2cc15177f1a745f84b45a7522f3c5df93a3182a17f4648856d06ba060c1a9855b0ad206140f6937b17aa43f49349257090a2f645e284ed17be11c4269869704e62fa412a8b44a75330549d185fd192215b40c1855b0ad2061408e81ef040a4dec5ff8ceb21fa49a492b848519de13b46288cf708e2134c0968a08a74f1a5c60c53a599de32e4238822516294e8e9ce8c9117c607bc67d4d41840a35029d0c02d0066302a9cfc34b06a60eea018c031005a2fea9cecc91273708245e35399813204343f2c49b0fc94e5e03291d8a72b017c20353938c9245329c8c1eb1979315629481830ab615a40c28d151d0e315427684d3117e22ec0144e878306156c2b481551d0e054a9c7c3010de94e3602f805d00b6346467390cb18e546f60c1818523794e2e12d8ce6a713176c34053858d3a34ca60acc151921274608d847113a14dde4e780b51629305660a8ca699ff026408680be982b0d2c1ae824519fe4e145e38c15008e325c2ad856d008e122c1148475146930562b6855b177e011c022848b182a4ddc51a5385a70a2fe29c3c1850302042413681ef17fd4e16239856d0ab6122408b822901060d2c1ae8245025a274286bc47521ad4e0e41787db07bd4e0617f9188a6ff166c9a553738212310266ac62903bd305666a937318293356112822919a94dd69ba825704a6340a9bac56d0ac6156c2b48c2b04aa3102692c1850302042267fc34b06ba09142b6855b19fe34946019375091232f4116847311ed4dd61a5835d048a35760c1818526e933fe67f834b06ba09140c181851aba089c114937517f5357667f834b06ba09142b6855b1aba122c9bb88f6a6eb072c0da85d7005123e61c683ae91ef060c0c288f711f200a26aec34b06ba09146ae8183030a43f49ba937da6f211449bdd37b03ca07ec5e7537b997207bc5e55379a6f207f40f88cb8a6f333440f28cfaa6eb06140c183cf005217642b6855b26f533fe1a5835d048a35740c1818519fe4dd401481b526f14dee24483f6a6eb0d2c1ae82451aba33fc9ba937983ca))) (q (q (ReplayFast.packedGroup 6 0x1472408c811001a0104018405d8306061402e4811904a05741a5835306b2204447d806d00e201cc5f485fd13a22f54229923d06261a741e0833297ab05742b185690a3e3a1c5ea81e500c5274634b85fd00e601c4036818513a22fec91e808922ba2fd633b80ce91f72044412815d0ac615a4048808d0062048447d8be90896114c28f8e8717aa018c0f28c551a3923ee8de815d06ba060c2b183530ad206140db883d03be00a413b83d10a4e018c64881fd0d2e328a408c82511f6024440881b717e923ee303815d06ba158c1a9856900da01c4039827117ea2fa434b923d0a4e018c5fd81e526ea30ac6798d0911f62fe25fdc56302ba15a4293835306ba09c46178d1919ce34a469788fb04b62fe62818b4a97d34de45f44bf588a24df45f4cd212722339a412c609039608f40188071104a171c5ecc4510cee3b3a412c23d006201b41a9835d00e209c404d89d1104a1a5c5ec937501122682412c825006127462b6855b090a00c40368073013630bc6018d151a3212544e84bd986ba0d2c94c809297ab15a42ad84ed0ac6057428f8cf719e633bc62884fb09a62a8a5e2d381237d2d161ae834b030a034406a804b04812c6e2118404940f060c0c281b700fe00a24efc56d0ab6061406a80cf009a120a4e8c471083e281c0448b9692bb16940cd4905a44a0f7a267c0770211045e08b84cf120925362c292d4922f245c0f7849319e5245e2498d18922b34cc0f78d0c922734a40f78d02922341941d7490586ba0d4c018807704e601b40c0812d020923f6690842b1a3123ee24b84951ae523de03f925087571f241d547d58b0a1c922f1c83d0a41045e267864f062a0d741a981810062026c13b811700e201ec03f91f3024e178c3ea88f713b626e4144836b071a272433b867513be278c2c1936e91ef15b42b1855b0ad2060414189bf01d61a3462047d593c20a0c4fd45e38ac615a42938c2f1a5231cc68c8d2f092e140c506411786ba133c1a982770136178c5e38127022e30bc6948ce7092e096c4f0411783de4dd461581171a05178e094803100de158c2b4807311ee147c2678353013615b41a5855b06b2024c41285fd0d3a114431e848506660c4c8d286f30e5a178c340821d0fa923de0188129230e2092439c427231d209603885c79922328c0f88c8c8b87170c673820919f5170e0f781f71a41133e34c8cb4852308146754187904a053208bc49713c1026e0188c9117f2043408b8c2700da2f1a02ec5d70bb200a2018c03100ba06dc40881870b86026c213842f1aa5026e2e1818700ba026c31781df049632445fc811b0d0600c40db881103a2133c6a982910c2e019404c849523b1133e0c2818300ba06dc26780291922026c86e8bf9023615b42ad803110221214238812910e5133e2e18c91030e305402e8031036e204404d869721ba2fe408d8045099e11c442d87d70fe612cc0fe8c29092a33222e1cc91030e017401881b7030606141e88029008a07f464444cf808a23da0c3cc1500ba15b42ad8031036e2044242809b0d2e43746488bf902360d740c1834b030a3564238818707a200a4022823f19a2089451a4187987a20446ac8183030a35b420f849512be2e5c503808b0051026e648803100ba133c04d81b710220d740c18353030a06040c38045237a00a40ef82770202042c1e887d4830f3244018805d099e026c2b6855b036e20442428c1506ba0d2c11f85c3030e18d42e388f713a2022c87841878ada156c2428187163623dc23885c691ef35640fe8cc4830f061c47b847113a2022c58a841f085e35b247bcd53092635822e1c183030a00a447b85d70bca1a0447e86a5093e1cfc482409b843a026c0b2c0451ab9026e0db881102ca026c2178c11044a334204dc1b70ac615a42e1809b0c6a171c1128cd1040e3304865883d21be43c422485208b8720440b285c30b8f2fec0fe8c108b87046c112847119a2336489085c2899f00c464884cf043a4a142e3416582ca302a267c35d06a60174314803103be09dc0db8811030a0604267810102161f565fc8c9b1956325c3d7c493000f11c400347518bfa19022e4cc8903f23252267c44b0ee50176267805c8b8f1d445fc409b8ada158c2ad8569181e089490c405d80ba324460a85c7192217241a9835d04e2026c1a5805d047e00c43d785e111e2089405e8cc91226481489347af9922026c02e803110221f5420e93790ada158c2ad85690f361eba408c183030a0f3c02380288fab32442e4835d01360d2c02e823f006215b42b1855b0ad212149bc87d508961ebe3d78cf28fab4de42b685630ab615a43cd93a50f5f079490c45c980ba1724648409b80ba324404d85c997fe07945fd409b86a60d7426782710ada026c1a5805d047e00c46488c150ab617243ea84850f5e11c440888fb044a2c5404589d091f7046c65c920b1852188424a809904a64762408c183030a00a447b881112b91f561a9835d04e217240c18185008e46f401485e70faa1a549ba4811844a125461447d5a6fa24422e4c183030a107c3d780470052172434b937511e2245c11288448f5f331461b8cef044a12541298af88ef7280405e89ce8ea3089464445c986960d6420e8427084a4be46688d7d09c613941128d8b18be0b6415a88f28137026c267c35d00ba305464883531a4a133c1394165844a) (ReplayFast.packedGroup 6 0x35ce07e8d72a02b037c5c84ecfa17220826f0cde11d531e9c3c341c38386457a748d06d0142339a743cbe90f1d3a0e186807b03bd39e636982d69cdb0c7c5394e6ba1260ec2733c58d198936be83283b09b370f942434d8f815a20426c5c3e719b1361e1ab834906ba03ba6bbcaa902c6289a6b9c0fb005135b60d2908f02f9358614e86b49abb0a6c0144d598702420c853829d0bd9354e2c683e518ca13aa172d117072e4c920cac25d05ca06526a8c7c90f06317a6a3c6b705b1350666c800d008e437c22d421b88ca119c10d4d3b9cda39ac0f58e7881df429c07783629a6f0a1c1468afa9a5f012c90f4d1587163452694c7c91a4b41a447d4d2180ee20f205bc28d016d34760e982851ded346688e8e41021e39ba68ac389166d343608c8e409a130a741b14d03879e0f4422a4cfb81ba066a5d7c47d175d32361c08c8c99ef39bc679cceb169a037c55f4cef838a090a675c0dd01c22b9a673c1a520da01d40814ce3809a0fea66fc01f02f9336622e91b908a9334603881da999b08441c0809b211208fa664c34104bd33161f28482814f029c10d4cbd81be168c0cd4cb98386090a64fccb50f1132361208c87857a0d8a641c2872209320610a925e98fb0e2484a4c798ebe0eba639c82102821adc2784c6f871a066a636c7c90f0611f205bc36d222602dc42b833f0ebe0ec2635c3a506c531962b2848298bf16149a44c5d86ae091a35dc6bb236d31561c081c518a308441204c4d8d221a4c2f64c4b883e3aa2439c11510e5310608690d6987b16949624c378852493a01bc037242930ce29c92108f7f0f343df44bf879a12fa14bc1b3052d118e1e584628f7b0f2c3de4c0786ea301a5fcc5a517f12f661ca8bd890230de44084c2f807e49820e4c60d0391102601e8408985701bc8b54c2986ee4c7211cc04b047105fe1e8817e984f126c30d825723d1308e80f86fd0e0a1c0c80a41a78302069a503c3d1140d306602991c4982b0dfc9964c1188a23b3a20cc07f0831073e02981ce981f0e6c831905d0b4a2fe40cc86df02ba1482605d321045d301e2c193709807160c8f8937097ff160c1d7909326e12fee2d2884b10ae418c82e875f033641cc12b910497f30e6c39c4be986f216143c19069031a4b6c4104bd98b3a4aa25eac57f26912f3e2d2906320ba0664171873888fb160c23e4bcb8b3216c25dfc5950af216c23a6c74d03312c6e1a28240830f026401a8186957b036c0cd49178e82435248ac5a90e8a16f228dc5b10a361ce2489c54d0a960e3c37293090e7123f6139827701424b4a47dc36d256d20462c2818e8fd319dc122477189f2399a3b7c67f078911f605a818e85e311dc23e856e85df0bc419e82ee8ed3182411d81ca8ecb114420b474b80de43fa333cdad03ca36aa2e6ce831d2207a46d741118306061408845c3801a43c22b4c0750211135e03688fa852319dc06840ff830a0604136807701fd059600e9152822f052c4d14111836a012c014409d8be20f7a04dcca7005b045c08885c3013a08f4018807f022e044404e823d00620a442e1807700f60d742b183530ad2026c1048d6d190230f40b2802d102209dc6c385271b1e095c5fc4165892a35b204dc1170222170c04e823d006201dc68c8c2f092a026a04ec09d1a42080c65e409d84120272088c165178d00b6324811706b215a42e1862f05221de404d820903f635b461e8c8119a20f2402f81110c1208f40188c11003a00340168099229a07340e582c70592087462f86b5025e47cc12580ed0ede1dc43b4874b0fc61d9467f85cd1636021c2368d59083a43d204dc117052223f468c8d21271a080c30b8cbd080a08f43f4809b18061d9c016808685230a4410582091a210a466a08d20822f1a5c0b28bc7022e0a4469482051a8d0a460b28abd047a2f1c08b8031052201fc26b8667122e01dc48a849b1225135e26b8d18922f18942fe924c922b30cc1028c2e9227186c0b28abd047a2f1c08b8913005a00c402b809b23b9244e6018205180d045e3338625122a17f455e823d006200340e6805702ca2f1c04d85630ad21a5c91e88111226045c20e832b0dee103428f891724b22efc0f78c031a323aa468a4bbf97fe33cc7548cee8ccf199c48ac165157a08f45e3803100f601f403a869712262efc48a8d1903de33ca5dfcc2f03de30aa48ac03100ea0d4c03d835d04e2026c24d891526ea4e2a48ac12313c1199e34e8165178e199c314891485232efc1488ce6977f07bc0f98d108ccf2af411e8031001a487c2fe81cd003a05945e3835306b2199c1868bbf0d3a24525dfc35d06a601dc0ee869704ed199e0da85fd06b215a416486b50ccd08f6025823c957b05945df8abd0d3a338a55ec1fb270920461ae835323e64bac41e45c9902217245f149d180920492408c81119f607a4668481183ee080c65c45c9979e07ac5e5423d8c1208f40e5416593a232340388811192200c40b285c893a3204464a81ed192123ee0908030904b096c24d9237157920461ae83530ab615a4408882500da01c4039806f04e231bc6398c2318fa07c40f28253190231b434b928524d20f0c6418bd91896321c279849b18f213645a448259022060c0c08031008202448de816511f631ac0bc81770606209247dcbe90ef231b463981fd1901059611e8164904b158c2b4844b08a6)) (q (ReplayFast.packedGroup 6 0x2d441174e3b86ea0b4c16a81bd028238ea72cca5106f606541bc8cf301660a041078c5f0f021e1c3d3822f037a0b4c729c29307321eea71dd37303112d460a091c48f5b01b404647758b5606a20cac7ad0d9e065401d8b5119e638ec0598375154a1dd45ea4e3b96a2038454f4b9197221dd2679c03b14792d4659d8afb16a20dac69b838f249933ae83f83b08f5b065435b803b19d643e43d680b306ea1dd462f8aac8eeb0e6410782810f021e1c3d487750f4e097408f81e9045d1eb601d86b7032a43e467580e10f5933ae5888b3115f60dac69b838b07622ebe83f882084c30e640708260970f11bc6174af3874241b2576c58d09052afe14c8b868f5b3a1c5db43bd8b5605cc0d442df874241620f1d05d24162ca20cac37b264a06543d68abf0d9e0dec01d8741078a0ef41ce810b01aa0e64107828106ea02cc72181e305c21e043d4825d22c62b2c16f87ba85c30dd45ea8bae83c70e6406e8acb15da1b9c3c087bb05be0b847298e5903c638ea55fc7ad0d9e2d445ea878120c62afc1cd8e8c8f5b00ec1bd874115f62adc1cb83bd073a449a0cac37b264a065234fc3b510c506561bd86b726120e64679819505320e743d68281041e3a1c5798ceb19f6074434f4e879d9e317a3d6c03b16623a1c9304195a6121adc01d839921aa33cc89393850f5a0ddc1078281032a212c9885385a70a2bca9b9cea9045d449e930879510c6449a984c6b7007643e27d8c2011f614ba63c593b0a1f32d4c76790d68f5b3b3c87c469f8f5a0972302c6050bfe1a7a6f8c0b31661374e6f48dd3040237c292bc5670ab213b286acb8721aa2b2c928c7810732458e8318cfa9d574dcc6e08ef903ee3c9a746ccf312b933de142828b15f52b4e1b583af0f8e1f2482e878324a11e5e84983ae8e9b12f42cf874c807700ec9df8cf715a61c643cb864f01363a323cbc03b04224efc67b8ad3275e0e8c199403b95a619d401d465ba7220104984403b99ee4edc9df831515a64ef401d909d07661f243c193c2807733dc9db93bf1e2e2b4c38f8381043a0a9408582cb0d8e1b341648eab1dc200ec2fb81c10f2e20b478b8ee10bee090410a8243043a197c32d846d0c86458c78c8015008245346df81e91ded3e0e92b8f8325d2380a92bd25703ee080c7b653c58c7a1a829e1c36b08fa2a5a9e0c06d00e209c29dfd3bd06520a3c78653bd99ee2a02160c357058209029ddcf0d27730ca454053b7851e0a1459d53af8e320e0464682410ab60b24398531f9c0e3edc0f48f88a58b0e0415e93aea4af37540f58de699ef33dc48b8ad299ef33dc5698351076e19d41c09183a4ae1caa80ac015004e055267bd31f15a533ae2d2839b05320c2c9c086df02ba460a569d2c519d633dc1cf83a715a60e8c5bb86e7202a30f29d5c37908f92e460708b90a7531b9461e508186f2420267bd2c5150233ac1ce83a114a20a149d4933119ed4ea6675839d2751463e0e98f0a99d74b146758a80a3030e6c2d2918120e533ae67593ab155a0cac8c74b838dca2e0a8c7ca73153e0de41ca86e70b42463c42e8738a5e30e6c97853b59bf2381c0f88e2ea75742ac675538185320c22675d2c527024eac540832b26624c74528828519d639ba9d5d2c527562cec1428f1f27561d1a6a3c3791a8d46e61bc91b8a76702b48de53b190ae1c9a9d7c23706c54eb60f28dbaa7574e0419593a994a234745394291852208fa9d3c1a500ea41b29d2c84b20ba2f629d0cef71b7e07a4770539d9dee39bc12d8f18a7230104046538da7162f5c1038be4a7172f4c689820b1a454e1e0378176a70b1b9c61e538187024b141dd8a80a6fb417439b537b8c4a1bd2985c37921021e2c98553798b3e0e6c5ec816323014dd69ba81ff03e63b7a9bacdbd03ce36ea9b9d37303ea07cc6e453739e02082c6de537187324b929b7c1a123ef01b48fb533d80de05f28aec37922b94cb6020823ea5e3084413890bb01b61a0c978895ca64b0e841dd46f980e21be2990c07123694c760ed933100f60682984c01701a14bee02182d6a5e3417c83952c587524b12975c4d50e454b6e8c491be98ab19c462a52d58b0211cc39252d3a67a436c0ed807b0a454b1614792049a8f420441081411a8d4b060b881a28cc3050433052bf8b1a4bc2908d211170d4aa61b68722a5331d1c79752918df632da930cab719f62bea92cc211070619d4398925785920902576cab717aa2bb2928c18f0a9615fc39c86e71701198605681888cbf19842e2865e98bb0e0462e82d0a49f19dc121419581ba0652926ce6b17a948de735847ca34f469c23e5231815a063a1e2c673078948561b5847ca423074c5a9520b8b424afa902c7471e3d47ce9528b4ca3e318ec38a51e9871a32f2893d127161547765fc9291033147663c1828d21fd47160de82d6a23b0e3c88e50f3a0e643cc4ae51b98b0a46e28dec3b5102146e639291a5a17220428c7d0690f0616144088725015a193c921516b8aa64bea8aed0690f060e042c28be910221c941ab92c0a2a71c7410a8362832b418c3d481950f75449e97a8ab699f7169467d51218d061a8288ec84b10ae31e65e78c789a530db469483b0a20b01b404750ff8f920ec2596cc5f165943e662f8ab6a1af317c57d50d598be2c2a847c397033542268348724a107060c14d9082a03f16141bc8ecf0319) (q (ReplayFast.packedGroup 6 0xe143b747cba7ba298a175c29507124c443e582ea997b469c65e5411870a0d8a9e9c37127a542b685687c9064a0ecaa07c14b1d654ce61b8933908f90ae61b882b92639503600f80190205502e2c6856f08f213ca5ddc6c1177550263278242a80f42dc3e44cf38cea33cc3955405875e500e82992f4a8030a5415b53ff874642ea852c38f21494ff6721811b1e194fee78f93f9822a39fa9fbd06320ba43ca9fac36727c938ee2ce8e3a8e4f193c35b872698db0dc463693e4a7e70a1c78f53f1850e48de1b59236a7ab0dac9ea53efa63a42e496453eda1724eaa9f5c5d30d290ae60a582b8a7d30e849f3c37d07814f961c793d0a7c719cc39453e18f8e4f7e82e92e4a7bb0c9454041d1841a074413853db90ba2fe29ecc6270bd90ef61d283bc8f670abc15487b3045d0a9e1b782a6a7af0e8448b53d5871e4f4e85687c927a30c941d742a78f021e1c3dd87a7054d0d061a483ba854f0d04153822e85db0e5437682ed17b14f3e30493bea79b075c13853cb853e0d8a9e4c6830fa14f1e10890a30482012c9e1c60303994efe02281cca77b418c82e8bb706ae43ca9ddc211216e21743c790f2a76f1e2c42b90bea763425c85892e4a70b418c82e819909fa1ce29b7cea90aca446299cc78b10ae425a992c14b26712ef65de9096a63b0dc42bf814b03194c461c483aea16f0de42c2878320d242da879c39b21e54c2635f8e86a5d3161495e92f4a54f1e0c0c64b5d80a6475a5abc5ff0da90c6618c8b5706462dda18cc319063a2d7215cd0c1057142260088019011941de2c2837925d22042679c24504822af6025924885c3008400980d081df157c24240a380960124168403b814633cc01d924d20ee0b8401d80a319e6493484492a720ee0e8c14c83830e32042c06a912704561ea436386cd05922af40c080ef03b24e8255ed2a719e60e0c085803b01aa1ea436686c72112449c051924d20ee0c541d182990e322a0464883b3214e03bc51387c7189a07641c685a520c62af413a52a799e6028c926803b20ee4eea930c0d51c994226930803b1502422419992611cda3c325c1c6e717054a260898dbe8f4b1e943e3526199e6028c926c39f122d484682e930ca40b456403c806d08b147ce0068154972b03645ca51dd84ee09cc03b9158a2c71bdc8105127804600540674bcf872a2f3c3c050e38b4a0e6c0cc50d787061b3c2c7873092bb0e6c4ae4cf3955a33cc01d91dc99ef0fc40a890e299e733cc893832b19ee435a245c58d091615942795127a24e33cc8b191271501477683b9204a38b10746175163851a48128a1caa50a6e2a32736ce6d1501449e05190fb86f6455287cc40b08b5435e53992a5153d43561c785a1075e414c9515089851a28f283bc28f05162c42830c68301b609d282cc53d09823aa61f290e29d1b34544254e59837206dc1394e559fc63df41168e549ca741cc1cd85a520c12e561688b95039538ee376873c9b771c748a14d1d898214f42c683e509d5345682e8d150d0641ca68ac39320c641744ae82e701b61eec106827682df05bc0b480289a13078c03d827085cf0e542d28bf905ce066267bc69f18bd2ef642585a1254d2d4e38d8d0883c709dc13881898c5e46d2051cb53070600ec0c480a3065633dc0f1818901460cac085803b16a60e0c06a87a90d9e2a0451e8a510eba15fc5524b538076062467b80a306564812590c58d21f52c2e6e48dbd03d636ea569c00d0205028e0c48b0b01460e0c01d8cf715a6078e7208b210f5219cc1648a811e2e3b8411681e315f52b4e01d8189015a2c2c0518383062a042c06a87a90d9e2a0468a8ad29617028c3a080a3070600ec67b8b0b05c12c8605980b516412cb6007808c9617042c1e280d4814700ec67b80a306f64812051c0a3007633dc170ce41016628f2051c03b19ee028c902422ba722010400b80ce814729cc01d818919ee042c17083a11a3a36fc5a98b0b041e0f040c0839901460af4770822b0d3a080c78a422b8076062467b82bd1dc20a4c0858f171d2216ac11586f70f763c743c086e9165a2ef2051c03b19ee324c08583630146033c00680490096076c16c8ef70d6e38ea68ed36f00de4e42585c3a116164c7468e4b5380762d4c59b90d70f0241748f942e185c2294271dce87242137c64048504899313242b74d3786d20ec24b3c96712d200a2635d069256d2ede2d2839b20c641748ee4b9585a2183416a4b91874a0c2a5a8c29918d52d36844878e968f168483b4b3190c61cf210dc21b06c50b865398a270dce037461e4261873632f208fd289023d0656021815483130b840ca826114a200ec5988383031233ca3d4c5910f512cc6143828116211ea6339873083130dd4059820f0312394c71d47a5a0ba2fe2170c261070606543a0880b0e560f1432787a50f520dd40598281041e0b84594cea904611ea613083830e820f1401d8b2109422ca23d2c26107061d041e28b4709422d32130c19500762e446f887a51a6e2d4401d8b31041e06243d48261176d2e462c287a516a21d743d28b51007634dc0f1c38b06d62afc0f187c696a300ec69b836b16a6435c3c187c9157f0e3c1d847a580761e945ca8b3b16220de40598b9118bd1e96528837b032a00ec72c8b311be20dd4140820f1c760a4c0c48abf1662083c1c887ba83130dd43c087a50312) (ReplayFast.packedGroup 6 0xf44a4346bb90561aec32c54db8c5e1c7424a869504da2f0aa6cc71b1045535e38d86310a2a1bcaa6ac6fd1ebd534638d871929a1040e03c8102a9a73a4468654d185922eeaa67ca69063e29daa66c5190de54f6638e871b07a24f6223ac47507bd532e3728b3492671b94499537b8e364dea273c4e70da5532628b928aa98f109c2178d54a97752ec69f54c5892e2ccaa61c5b90df553062e886f2a97f18ac34a54bd8e3a1c6c0da83cf0c1e17b26a7c70f0e06353aa5dc7051b05241623785f5120a12e2a4ec37f293938e60388e388003107c23785f5080a00041ef54b98c4e1902914c58d245213caa5bcb0b040607dc76f49d180862742598c5a50732445c34687951661526e1c78577293552d629a8573179552ce33b86a2a9631f243e694af8f0641a43e2872f8e5e2082988c31f262152b62d483a103491e662fd8798957b0b2455e54a3a94620ba9c1c1e71f6d45463109150a3cb11d401c938323c952ae7718ef903d237020e0c03f038152a67359050a67f0e3c2ce933f157d529e2c384eaa94b15942ab84eaa9471f6c1f154a18b1a13aa3ccc79907c5527e03881dea3e700648f9549d8e861cb2835c5870a7641aaa4dc36d1796146c40c881f20d21d7c9548701075d52661bf87410789497e31384128cd319a492f53d186ce4f42a4bc5950a6216c298cd2c90d864c62a35c3710319517603b8cd4833b0e6c0ce45098dca1422a11c3990a3521ce032887296270dac589520b8726508a8e4c3992415459e1ae809b0c9e0d2c12248fd9cb223f2605c36f181521662ce8858a21f0e548b34815883e2052124c07504913fe61e391c898070dd460143ed87da398c014479786d61e5a6eecddd28b92fee1c58bfa9f9b166488785b09d2f0f440db946a9c2338442178e229d273f347498e9f04aa3a5a7e6cfcd1ff23ebaa4ac3770e45524e1ba818e9bbf081c10281f91bbd52463c1947496270dd4589548f802e003406b548d86d60e3c3cbc797031d51de3009476a9171394576542b81ba50aa85cd0b92225416e5f4881106ae416a847c0dd211d522600b800d019d521e31a85eca897166c3c09063022a066a671c48119c54a26877851c9b534a24a25811d1b5136c608a811d1b6151a6a348e2303e237baa2cd45909e552162b2855709dd520e2cc930ca9033244a3fc11d178d51ce0da947283870e0412081c304894e367c182c31a462f4c0fb8ce8a7174e349c54b1386f22c4aa3ec5391351398e2628e62a2b736fc78a81f71ded0a7614e915a93e34d744f84b5183022d42a3dc67521ad4e369c682050412350aa3cc3d50bd2177c37a851ca8ef01341fc547586d6063aa39c1b904812afe1b68abea8e31824340546fa4de121aa36c15d0a4551ae31a8664a8d307bc1048fcaa8cf18041fc5065a0ca34daa32c38f19d5518e553852b155551868638722a8bf14c429a8aea85830e04160543d8aea15cc4b14bff86ea2ffa398c38326be1cc228dc5990a353436a1e8d0ca8bb3e047d781e91c01516e2c884829bbb516c6f781e51bb9516e0fd81ef1ee151361b588f8858f0b1ca265459a1ea0b5aa2bc539174d5156224812aa8a70324014544da1ea5132731c29b1cc551462ec85e70d01513e3049282a71317449c4544d859213caa25c1152511456e364915aa89305440465447983213b416784ea9b4f181c1f94ce38c0e338a563c34f068a0b6208cc329158d044e08c810f0226369aa22c0731c73011404741199c7204646d45289a51239ba3c6c59b0f1a06627c6c38d20cd3dce29885351545321e022910485870b0c6434dd39ee651147c681eb0406374aa22cf73041607d46e94f8d9bae07dc7b74f739ee63e340f381ff1ba53e367dc81e91c153dce7c68f7303e6377aa21d443288a07ac1018deea88b37740fb8f70a8873e7c71181e91f95510628c81a4a87f182c369543d823604746d3543b86ae0d2416c4d0d9a1a36faa1cc07500ee4e024e6c1e71dc127264e489cc9abb429c6ae8362a86f01cc095543584ae094c78249db8a6a14e450249cd939a2bd414589da9f9b095c1298fcc93930a3c4e44ff984b63fe2a19c5dd0ba21b4aa18c535144533ae1b68ceb255150bea18828f285d50c64dc8283137d50be1428abaa85b23ec1b69094955f50b45578287136d50b613f828d137150ae1cb937e958f0c845634adf8a6a2b7aa14c53514f9509e2988a3aa697166c1c6934a93930a0c14489c8a84b0a1c1468a2a99bf005c66f49cd850a09f44e650f3a0ba418c10883a321e5508e2cf81630339424e60390931a6d1f3e1c787cf25c950862f485d70db1097e13e820f04bd4c8e60c932322ee121a25dc4bb0a4d50262c786cb0e591f561bc878320d220443ea80ad28110ae636082b8a83f0a548d3541d86c60bcc1384d779aee29ca5ddc60d0da92db65b68bbb16e12db635f8b6ca83701d40bc4b2d80da2cb40804ad3801e2b4aa0cc00f001a0402a0bd08926794596022808c9c770e543768e3b22ca4b62664c1d30642332496c47b3a0ba1f42176c16305d90a9e15387b303214eee1be839f27754a5e0fb8fb699f70e6467d51958b564652949c3a32779122e94b932322ee073c949848a96db1af45b65415a2ee3b8a3e5c3a90f95504e1b68724909b18c442652b1a5621cd29eec5d127d5469e107836f0f61144e2ee85128edf))))) (q (q (q (ReplayFast.packedGroup 6 0x3b42e5827d0cb9027600380390ca231ec16387190be2041c2e2849527862eb43f087e3219a1fcc04e83db096600f408a86bd1af117161338c310412081c5e18c3524060f0c62386fd1889041e86e81070b8a33a410483df17a117160fb81f117a60f7e0368d66820f30140f88c008073001c3288039020e0f7c163871b1a4e348c61885f508ea43743e98ce9225607dc0fa915117a6344c27b83c323f644f2083c0390ca20f7c0568007058e046c35381070412216c10381f10fae1fcc25984b90b5e1bec64790dd0c5e536c61a9321008a0caca7141078e36361461f85f508ea43743e98cfd2256454427b86e523f6364201cc0070d3231ec30480070072343c08381f729a1041e6878d3503e22f9416381f103da350c1e18da51b1a364c63081071b210f7e0328495021e312a133cc3f186207c461640398e3643749c9895f092a3122003c65118f61c7438c81b50072099c6ca823d0c121a0460d821d1a5611c408d8007092a310c1ef8beb0b8a362410381f11a9234141e192031b39171634e8da087bf0ff438d85610ace082410281ef1b12352468291a30c5234842938c85262a367c281896484cf00e432882c70bea11bc2e28beb00be00cc1ef87dd0ece099c69545c58ca211bc327803918f61a84163871d06be1c6c1a681b50c064a1469c8495188609140efc04502cb04848af403998f619441fe816509260b1c38e871b0ab21c642b381b503be08f43048681043a1f9c01c931512a6257c22c8471180a081c6048da5078613cc6318c1d09b225da01cc651092608f463d871d0e321824340821d0fce177c01c8471180a081c10481f118122f0460083c30c66307437e8c1e80731944249823d18f61c7438c86090d0208743f385f107fa0b1c5cb845900720f7c86685c48fcf304c691811b000d00e6304823d007a00e45fb938f180a36941038c088b8b124c30d82c70fc21fc420284b300ae042c8b241df98f6194435081658926186c163871d06be1c6c1aa81b50c061f9c2f6816512be11bc2389257107a077c12582770b8a100427b86e529b23d7a2e2c46f002a0734163871b0e321f843f190cd23ce1a3c2e289191b2e49dc369911b18c524662378471182e1c644c282c708121af463191a912ee2f9c0909448907b349c1af83551a0209cc12a89188fcf124c3148603058e1c741af871b06aa06d431e8d3908de11c492b8d011a4e09cc12a8b3c8ca320f46ad86511abe1a746b446519aca358c2498d651ac6186c61c883d1ab6180c63d82c70e3a1c6c0da8d390ca211cc41d8c0d0fce101402b805f17b6359e09091649acb30e4327883d1ab6180c38e835f0e360d340da86230bda00540e58245107a356c30181b50e361c7431185ed002a07340e590dd19e231ec1af8d1703de2f6c09081c28ca320f46ad860318f60b1c38e871b036a34e468b86510c26188c3148d6319e2190c8d646518e3a1c6c38c85ed02ca26143288d690d36358c30d868f0496095466a8cf09a732e5c4af9266987320f46ad82c7187212546b287e31a72345a6b2c0650e36101420186130c3e13dc3798d669a73479c6138d630d3635a241ecd17040e08240f88d3917b633c4038883d1ac94f0e0328495240d35966b28d66a71f1c7438d81b5047a182460992678c7a17b223ac03908e9495e11e869d1841318e237847118c608f45fb513997ce08246934107820e356a891c71b0c664e3a083c4090fa6041c89591390c2618cc3158cfd1b1201ac8a8904309ee448c37b51398e361bcc37a84f70602454467e512385ba1a340ea47e98c1a1fa26d2c04f24cd364e6c986fd1b4935e662b92771a591fa638d871924ee1fa26b5cd0f03de34d259ac6ff17dd1fa692b86d2858f107416387e921ea2cd463fc429083e2f6a59ac2c7083a1fa487a94dd17ba10c46aa47e9966a0b1ca6e835f069a15841aa8c7b183252f431486230fd24b341398e91020a32741af835504e610a45f58bd317a22f0c12a94ee98f715ac2ac8485047a120a3f4c56b0ab21fa460c84848fd30d7c1a687e8966b3294a6e9139058f537402282c727862d7459a94c71add2cd61638b5d008a4f0ca6e94c71ad50b1ea75806d29ba01bc038801d083a1c741af871b06aa0d6c0da827129e6531c1638c3b19ea31fc68d8d6f04a6180c91e85ed062635e431182e9298a35d2163d4eb29ea5374a7994c71aae01bc038806d003a107438e871b0ac215642b381b51ad64a1430185ed29da31ec1638b3498f7174491e9122966b1744a63835506be09c42b081a9083a0d6c2b38309083e356c63d8d17247a188c2938b34a9eb107404954f3883a306487a94f1a9da024aa77c495022a2782a76c35f069a4b3263bc35506b60c4c2b081a9166a31c40f68c76966b2cd461681ed18692cd6a768ced1a16341428182e304ae2cd2a76c82503da3522a75c045083a02426b5c41f1ab5355e6ab842d083e35aa6abcd55084a355aa71c35f069a071c0e686090489537620e94dd29c653a6022807301215376a6e93d9087a356ca73d3d9036a183ca4394e599fa53460f78d229acb1c1437e8d3929a235926cecd9f0dfa3672a71c1b529ba2f6c307856107a2156438e856b06c221345f793d917ca1074937843917c2538627186fd17d9537621794dca9bf2f440f88bd2a9bb32949ecc1b50c064f62a43c71d0e36) (ReplayFast.packedGroup 6 0x22fe59e85b09057259445847e78fce25944158919116120ae3f385bf07a20f3c22a87e70bd21c7c2eb882b0da6259434e874516f222fa5bec38f075d2de62c283cf0d7a40b445888a308e60e3c19487968fcf1f9c46649658b121fc23f3c3cf0b321f9c40c878320d22594506881110422534056864f090e1af44b14b3d8b2e16544be4b338a6223123f3c5850b621f9c29a88be941b0de43c19069140f4b5440847e78fce270e45b849f116125963c1906918e6420248cc47108de46e2426c78320d2420426c882090570f3c1ea8587105613b441ec6b70282407a415c3cf07aa529a3f8c3d3079e4d8c242864f0fd302b48dc47e787a60f3c1ea858d09d62bb424286b70c9e02b483b42c789260b1a1f1c4d907c50be617c91fe8fbb01c48f147679dd23c4c0fd8dc68cbb36c478944758bea11d2306c60d1d8213f47a3460d89f613e476244d589aa3abc2688eb289ab13542698f388b9713b497784ee8b8b3d2c78982071e490fb687a80cb18310f7e2c385b885d30ba478a82011e190ba60fe81f91e4d0b1e20f9199170d094e01f83e082cb162ca4e403980a6001c503927a800f001c60c80530072059422790f50122024c03680cb025105961298007297a05941748633058d0d861bc909512990b1e1638ce903ea344a174c25302ca353c12994bb02cb059401c80070c1e15642b383c30b95099e222921c82cb001c939860f007244bc0b28c1904ce19dc6bf4267800e183c939825302ca306438d87190da6099a163c1f1040e33b2133c7090cee365a129c039000e094c2288ca484a7001c87a803929e2306201cc0070072094c13394e7000e52f46b786290c19099e129803904ce082468d4267800e2d7412981b50c1e521c31c836084a7001c5ae8253059200e45ee8bed27b20f7c5f242538072001c30781b504a62f749ec948729be2f92129c039000e094ca738d1b040a34f2129c639271500e600394bd007218a49c5800716ba0b2401c94bd0c6618a4652913d04120ff40038039297a18cc314816518322f9c5f28bef0cee43d493994e108b500e60b28007297a0b1c12982670072349c691823d0c46301461b8d2a80730b1c00394bd04a6099c174862300710ba60b281ef1a02341411e8c371801099e1af835517a62f445f2862304e62fac24982550c7a2cf2129d4df0c72001c1b08b5c82cb059432e825317ca2f4c2e2865d000e193c30783cf0e3a1c6c8a686a084a719740038c190c9e0d7c1a68245297a1f9c3f4862f04a635bc68d81f119e9094e3f480071832193c1af834d048a1f74a5e862f0cba094c24a826684a7001ca5e87e90c5618bc60c864f06be0d3412287e70cba2d7402983cf058e15841aa871906b6159c0da87dd0d4e094c06580c121ea49cc836844f01120fb436e851d02f61d1c195830a84a746fc1aa835f04e215841ad85670352149c1898767089e1fc441582e929de045412989c3141a058c63842e9985a30941748c4690572ccc14289f28fe30d541ad83131a3e33a46988c7509f20ba45be47e98c9e197435047dd800e014c3ee47e7800e30642229445019643d23eec06d0edb0484046465d800e3064327835f069a09140b294bd0c260b1c9ec86230c5219742288c110196024a3b3cba116f24de456b465d97ba2f4c5f58bd10c86124c12a91af208519462b085592985183668d81ef19e9178e34f91c88b973694277436181060d7c1b08355271608249c641df8e8a151a0b2c0070c9e52f40b281df0c521a820efcc8f03de324a0b2c007297a188c3178164820f15dca114007820e4f6465281b5020e077ca43860d09ea4f640038083041234b49c583012275077e003810727b20596a7281f7041233a201cc1ef19f9001e63d8007058e1c741af871b069a06d401c860327b235545ee92850b9635c4122846f0bc635d469c81df02c9178e34d8d7a8b97001c9ec869d1af500e601c810682cb125c61d4039836a05942e5803917ce1824a4394de8b8b07c45e840398b8a0f4463d871b036a1fa42f187090e06365c6d180390c624c522f1c3d10e3a15ac1b085610ab206d46bf8d810c121bf44268d828b8b01142e245cb82ca0f4463d871d06be1c6c1aa81b51b0a356c11e86091826521c2f68d2308e233f43168d8904e60954524416582ca329464c80450b96171603985c48b97172c2f181b5290e183465745e38b9601cc31a90df0bc61c2468f82071a7d178e2b085672196178a2e5c46f008a193c1e88c7b058e1c7438d81b50d4218b42f6860d0b96341c328870919f1194668380730ab2159c22491e318a613cc91945cb80e607c469687091a3e1716224809082cb05941e8871d0e3606d45f28beb0c5a17b43068bed07bf1bf43848bef29ae2f820b2c64f2241041e0038c9c81db07c464740398e3a1c64a3840078ca231ec163871d0e3606d400380390c06188c2f68015243e1a5c00a835f069a1a6c122810708de34d40768c4921ba35ac0b28bf2820f1a6c6cc40398ca200e42378471020e361411e8c12820f001c328803908e2041c11e86991841041e328803908de349c89c820703e23514680920307863d7c37e8d968073001c01c809d8d3232da01cc039000e1944163809d1b0a348c60980ed187e437467e81ef07be2f92076c5f500ca125408a84b3102a1fc43f7800310564334895876d0002)) (q (ReplayFast.packedGroup 6 0x1af4a4a45ad919a177c2f486f50b5a16ac59989331ea516b61e88027003a05dc29185ac908321044ad81f903fa07947dc495b9a7a079c7d849098166393246acdcf104b3c743f3c1ef1e11179641285e529321f9c484488f916e472444745e592b620942f288cd07a60f3c4b28485090e44642b885910c9e1664618853511aa16c24b2d127104a256c1e883cf29322f6c4b28457024222c24b2c5e5119a2094a4c895b17b62fbc458c86d116225925f7c3d107a60f3c090845913261a749b18aed17e62fbc618881906ee31aa4c9c86d07a23d242498f6492b7256c2f288cd104a526469048d5903241a44a688d492b72094a4c895a932316649a8487b8bea4792412c5e513862332268c007199e331c2688cdc8eb31d643924681800e15842ac886d07a20f4c1ea8cdb092648622f2c7450bbe0f44013801d0bd20f5443d85530bca0df49f483c1073a1bd40bb85271049179643d858b0bae21b42c485e50d021a8a43dc5bd0b4e21ec4c8839d266526462ef85e90de624cc7b5496590da0f4473a88ef892e3d12462c0df275122c624a84931cf521fe229809090f721b42ef85e90b7a169c2d486f3133120962ef85e90de60df496f83c1073a209243bc0cb09092096499801d0bbe43b4011810910da0f4482590391dba3a9c4128fda90df42c4889486d90da239c4668b790cee247c1e783d30b1212148938993015a1a64341886f12ca26442bf88ee90df30d43f8486d9162239c46688c50e8a17942ef8d4311ce23344378587184223142f285d7002a008c06b868110f6239c46687450fe2175c2f486a7230e1b4c686887f10da21dc05e86570d7a398243dc8e7119a1d143f885df0bae04b443d86a690df308447388cd118a1d143f885290bca177c2eb8015004624542de86950b4e4ab496f809506f6035c34083150d4e21bc096887b88a61902437c01d0046040468c887b10fe4ca44374d43a5be1a52610c8e7119a23143a285e50bbe0dfc6a148c5918a228a4c9c8e7119a17942ef92a10d29231646288e7119a356c6b188df9326308446f4d6391ce23346ad87f10a82405420e88e702160f441e78f3d1e923adc01e89051ec21a5c78f8f5d10e639fc86e81f11e15356e47388cd1a9f1cfc61c4d498e7e264c4ad48df8b7a0f444c988df1e9125be3f3896e9a8b3dbc7be81ef1bad34f67d481eb1fc1257e2298544918b21ac47388cd06d61fc434188b1095611f445487810a7e23124a9c0f90779231682e87d1118925464a8895f0952254a4a8c49f09462542473cd3d1385238e473849f11c5139e27382d0988f0dec6234d43a55a1a5269fcf891f4a07c47bd4d3d923e30e269cc0db1ca52f0e07c8bc29a43128c5ed48ef91de41cc3f3885d12121e0ca49493d91c64d2c49e4d1f87160ec2499c6e7126534161ba8229031d340e003835f069a090267cc791075d33b695d8818995f3e9c80081e51fb132762c684f291df1f9c477494b929624f2642c00723d531ee2bf86c1211531d60c687830f922df2639c1bf05123df248fc591123d200698e880109b90b9610780eb05c931c626a8eb098c7163c630c7410cea4cd2628c67518a1314e3a0880a989341fc47c4c43871e310a623c32b1d750b561bd82d48847108c6e44c459b823c842118f2298870d9c9f093e485db0a5418d82ec987f1b948578bf898773e147bc81ef1bc50b5614c832b05a91cae1c286750e5530e63f388d4986f0e647e64c35931615044ad4c318fce2642616d37529552cf61ce93e69297127c4a0491f87a60f3c9a347f1967a16fc3a2869d0e7e2de43f885710fce26144a5896f071e0ca41b58bff0f2e0ebc48480ad0f8e30b482e91c9123d1fc62df873f167a1a6c2dc91610b4e1fc44ccc7e7130a23bc4cc86e51ec6125c61e4c2d8bae00541219243039930262c5871907a60f546044c258b4e1472610c58b12b530260c08c08967b16fc39f8d03167a256e3f3895a983f18347614c1d83fa07947e54c1b874249f2609cff31efe08b472b4c01873e44da59ecc01084a0f3c59e83d11e6130262d4856e98030f4479f841d0bbe175c32083cf084e107c8134799807e1e625fbcf331e7e108c6e34bf38b2223525f7c5910a5215c42d8859717b71f9c4c24bc3874e41b246fc5a912a6237c24a8bc18926394a5bcc58926c5264e1e8899317822de420f8c9a97830f4420f8c9c96f3262c4c983d307aa2cf42d985b50add2cf61e88b3c93270f441e78c991e7a3cc464b842512fe3cca3f3c7e7083a177c2eb864113252cf6216841f1e7d264e1e883cf13263cc42138f349327107c2178f4093170f441e78f3d083e3d224b4c42d084a383a4b1d0b9180d24660d881b30f61213682e91c890570e9c0d247f18bbe17a437947e7915221343f3882b12321f9c4b487f08fcf24643f383cf12d2258c4c58c991e7a325c4bfc5b50b6642324b1c7e71232258c2a08a0d10ba25fc4c985df07a217a41e786f30dca1f44249902292d31c7c2eb85e9099a1b4c1e786bd1e71258e29f88cc9233246424f88b6923325a459e48bf86f60f02426c8a90fce246442689630fe2161445f881912d341a44a683cf0f062044056864f090e22c245fc5290b6222fc2cb853d12ed258e3f3854112ca258a3f8c98b12d216343f8484d923222a44268b3d903220ac3f385290b0a23342d88597116d) (ReplayFast.packedGroup 6 0x34e65b81ad194a0acc1a6800706be034c34e8241231a01041f140d3996e06b41aa834d077619441aa87190e3632dc5ab81ad05660d341dd87470f3e034c300804707f24734835869b222a239c1af835504e60244499806d18ee45cc68940d3996e105c06986250c521952069ccb7035a0acc1aa834d0d3a15642b584830d36105c003835f04820d6c46f830900e2335413b80d307c70f8c51648dfa6f64c8432a479fa33e1f7446f937b082e19561af869b0d3a001c1a68241126619543cf82c685671c6c38c82a516ae0acc021927923c60aca422c02502a50ace0038845198633741598c4e908b353415882b518b50f8e00383e3197e30141168d26858f0b1c68d47db8c524c82268c00703fa13420d6c1ad19251dce2c287968bdf07f40f28cfc89a308245e643e3800e0f8c2688cd687c7089c1128c16835b06b465281fd000e322a0efc041012106b600a8cb7000e1c741af856b0e360d342ac8913036e18a489185ed0d3a462c2f786010d36090424181df035a0f8c64c8ca9000e322c113846f16290f8e03b85590ad6120c3b98d5f0fb6034c1f1847318191f6e63f90e71aa91dce2ac856b0906107c21887db17ce1dcc6b847db80ee11bc1f190e717b90f8e00385590ace478c06984f307c6089c268c22917f90f8e003835b069a0b6438c8b1d164644d458041ad800e32fc6958d271a2e34b469881ad007e190c23783c70c321aa42e787db170e0f8c2188c570fba2f4a0efc015196e244c314869d0ab215ac38d871d036e17b430084830d36439c0ef8d2b1a36247c6938d17092611bc5cb41df802a244c3148cb706be1a6c1aa827719aa01c487388e3000e0d3434e82410e361c740db85ed0c02462c89184d10256077c4e444d1929613440fd8b3517d913466ab85670ab213ac003856b0ac248642688845173d252e0038ccf03f62f823cfc5590ad6120c1ad8355062607946858d0119e2089c23786e716110b1e6748d271a560b1c68b4655800e0d7c1a6824106aa09cc1e48719197e336c65d8cd719c2186c24981af04aa190c57c8b4f0d1e1b8432a879e9283001c49e8941197607bc5e6494183ca07ec5e8493d800e33a465f81e917a524ce67a80071996079468d491f883e345a489c0071916323c0f28c9291cf1c6c31286f291c715842b391a32246149a46fc71b06aa0d6c18583090c4a5332273c0070e360d3438c835b0bfe139c5ab48cd871a0dac2bc818f0f06512c87f40a3802a0e8c10882990f12420c0c29167014600a4a1c93cc916f0d5c1a482d09163014c60c924323ad22a600a80c328a5228e4e88152912b00543049392911f005408880309073004441c4885a2b621b46e481ef1e0121b610481f11b7921ae8e4905f222d205619283588fe30c5494946818a62146a1d9c329051e0eca1e9c5031e7d0f3e1468d3680bf15e4013cbcb102e4174987402386d64c4200ec299176d005634088e7119a009c00e8023002a3024080805e802b00541e983cf00462f6c250896f21a62fd45bc47df8af22f2a340c02710d50d662bc83588bd30c541a945e581f20e9c87245df892e3f322ebc3a7253916b63af83a311f20c549de43d5a69645d412b8fcc87a316ac5e14197812204b2013c027032e22a21accbcb103e1d7c1a941979316009c0cb88cd0bca1d1c48f895086a70dac5be4197804e352401388de80bf22c445b4027804e017c3f8845310da353c352405f919a17944c98747123e270a013c0270bca0d4c4668681083a042c2ef83d1003a00542f483cf00461bcc1ea86f509ee4d6c1ac805f0df61d1c48f84570a5214f4096812b287a036c08480d7127a1e2404d846f192d017e43683d1079e3d9479e8f491ba2186c019805f0fbe4e52013c68107a20f3c1ea80271e7a3d246e8803300be21b47b2810b0926312c40a81ff1c9a11bc77a823d1ec1009e3408353004e0f541ac85e5119a0f4400e83cf00461d1c48f845908ae166434e85290256435c06d8543287a4d6c2d88109102e491c831815d032e22121eac10b10da0f441e78f211e4637047978f2b0066017c22c869d09263ca4237881486b3179445183251129009e01385df003a46d446a402786a62334013801d06b205dc2cc85ad0af204ac2d880f9102e4174447435986a6264c1e783d108ae14a446685e507aa04ac3a3893301b6247c29e8527287a252c2d5934b11c50d4e34085df004e00742f487f10a7e30e438c8c0902f21bcc2eb897f06b20d4c18689331225175e61c86810b1616f42b185df0bd21fc429f86f3004e007460481790e320f441e784590a8200540aa85d70e5a50844898933061e0a648f682d0922721b41e88f471ec6124c45b45d78bbe17a437985d7002a0d1c1a29101061a24cc6e78ef303fe3cb2340c5e50bae0f442f483cf066a0ccc14c845908ae14a44c9869d025a04ac5f985410a7e1cfc2d986d3133206041d281a512fe05741a6800705b20504340894112fa25dc4c2838f12261af442c49998bbe17a4379886d13311a0643683d10d022fac2498d1b03f62f725f5cd2b03f62faa5f9c5e5003a00540118747123e435c2a180d726b6042410883a3275d264e4c988b692cb036c4b24b33873a2cca5f7c39f21752596a1a939c8b5b233429485ad07a214a44b245e59872179443686750e821a8a599c32b24b92596a3c8b3292b7))) (q (q (ReplayFast.packedGroup 6 0x21047be864103e61c1c6ea84531f0115661ce85eb0bc21bd41cf890d04fa0e840db801b004a06d42ac81eb0ace4c7c8018fff0dca462c0bb89310896114c2914567876e27322acc5eb073a178437a85d9036e06d47db8fb5076e21047d4864103fe1c1c6f384531f5d13c682e87bb04a21cea275c2c70742220416384eb073e2232275c2c7073a13ac278886b125d13c61c38893052a469c44444eb858e0e1c2d2878f03360e7c2f385e1036e1a544b2434d89c211fa163c4f10e32234427882c70bb217ac38c86d50bde0d341e088f1120e1afc481857706ee3024069856b0ab2159c0da84eb1216249466b44eba8a213ac88c490b8d7e1c6460480d30ad6156448589258cae3314492490b836e349c0f28d0089d706dc0dc864f28a21a64392848104e6212c275890b20ba14f49b88928920f06d466e8d2d044e365c34e81fd1b19240e2ec85eb0e321b540da892b18fe06fc66e48f189e20d343a283c08bdf06d416385d90bd613c438c86d51862337469681b703ca341a163c4f1069a0eec2f7832b058d21163738934858f13c42f585e10dea06dc0da82c7108a343c0f28ce4908b06dc0dc81b50d361a74139884519b632ec67082550dce2432422c1b703ca342c68086e7044e23d2163c5e10bb219040db81b5197e24f469a91cb08961a6c34e82c68bdf13c4076c1b7036a03b46918cbf03d633a2076c1b7036a03b42f78cd289e3004c0dc801b03760084278837f06c600c4a4c80d689e317642f58c99181a23c4481837b07721b5464b88450c9e302435385e10bb219048e5845309e1240e4448c99037206ec1b181b51912089c648484580262112479c1b7036a32ba478c3bb18ea0dec479890711e206dc0da884091e306dc0dc81bb012a213c34d8903212e09cc425859911e241741cc93050e724d1447a4c7587760dec1b281b7037206d44208095109e1a6c1398c75125a24740df827d064e3df263acc75121609f44e64c75919216640db81bb180a2234410820f0732212c887905d11324d1439c4c0d99323034667837b0bb217ac0da86d518ea30c478f82271de931d60da900118ea3e9a667c3c1181b32640dc81bb181a0d8c0da8c89192231d61138888981b0ee40da81b71859302660686bf181130ee61d8c751f6607a47024ccb81f209c264cc09b1932429a663cf7103e23e7a661c1b7036a34fa654cf8f1fc6089472e4c9986f63262652cdfb03d23ea264cc1b7037206d48948c9911e632947768ee10d2e09f4139890a994b23cc0da81b72252004c0dc8025194a0794112827d1e0638fc485869711f932960da81b722523c5c34e8f1e993306d40db91290bb206e42f586d5192e1afc61881bf1dda3b8434b827d04e6247264bc1b7036a3c1c78d81e51de1322e8dc88d0805b06e40dd837d28e600b41b14c7f92561afc4cd4c778cfe0e14a394c7583f607946fa4c6b8296224a62dc37d002606e40da802117ef0a44a394b91836e006c01281bb02f22e440be44e789ce2fda62bc58925ad2c2ea5b8b0b1e0207a47754c4f836e06ec8094c4d8b3a4c343ea885c87571ec41d54c39844e390261ac70f1e9d30c647986bf120d301644986bf11a12fd608580130042033c60249cd939a2fd2610cc171dda089478b4c17845a08a47704c0d925a1b044c64c098d7a249a602c10b0026006c0468d0c97fb06dc77b81b51dc2004c00d81e9011a36fa5fac1b7036a2fce7718ef903ca3c324e6c1b7036a273477b4bed8c4e46aa4b4c27712d209c25f5c2771cb225f25f3c3a12665058e0b1831b0dd20e4c83d4911922206625f0c299262d13b62c383e521a615042b284ec97bb160c05a879697b73cb479287031e4d2f5e1c5827f21252f461c682871b5e423a423c3a7108d04361c6836b10ba218c43287830f2a1d7c0c7895d021a0ec2334c2190cd12f361d380f90341137e32b8b3487b30f642bd84de875b09fc1d64b798d8221625abd2e50e6b414c1a9448f891e124c3e0885d0e692ca60598b2926a92cd61b692f307612c8e1b580b323b2524a44ac21121ca09c48518895047d2c761b58c7496371e0c8349086962b0e0c3964b09871e146a400c57f02962002580d1a32196115211dc2ff19a1012611b823b06c5005605080490029056e31590cf0c92056a269c211163642ea129c5fb09a6094a4e8c0790829270e324862d0bd926662b985b09317217443187830f2a262a4c9c84b10aa418c1da898b8336061e84081871021192e2c485bc814b192c052846a802b00548384731802a1cc24c2c0151ab925fe00a940882df00540b7497d802a35ca4bbc0151ab125be00a8d8691fb005447e4111802a04424b4c0152725254600a9314929700546264933802a4db248fc01526c1244e00a936a8ccb005433248e7802a4d7a471c01525f9092600a824891bf00548ab479f802a4532365c0150d95056e00a815a8bdb00542f64029802a00a22edd0f10bb611aa3acc42722f64f0a32ac6551d3e125481846558926125c74d46519e7e1c3c7a044e7887625a220bc5770b32146c2d8833728c10f8e2bb85990eb1034e0698007192607f4645435b8afa4c62159c495272d06b602383f481a706b406982b3000e344c65f81ff17a50ace00382b317ae07e45e642b3800e07ec1028cc281a732940d68cb7000e0d341aa835b0776034c16984e70ca1) (ReplayFast.packedGroup 6 0x10bc2f883c7092610040008ed1185e0f6c3f08005007a3bcc35d8eb524ee3d9a200c4930c861f4c3eb912b106620b43f984010d1e196425883990aee1a024b3c70f1e5919862af855d2232198475445ff8bfe17f439449478592492249cc011001a05f249ac045249524b60c188e322cd24a6121892396ba121a44ac3a3042209c40eb8719070a22544718183279522561c28719074608448b3910b112924761b5911092034aa437f948291eb0dac0c545098b3a1422175c36705d50126003804891a3052c63d48c980e24e42446c00724d5220602191be90fb114c3ee41c18bf607020cec5a503390aae1a882aa90cf001c91740a588f60292422c603277d1f563358c808e6f001c66942a786ea0a9a35ad3a71ad917a61d1941c86bf0e4466442eb862e0baa19cc37926490b8600392c485870e645a342b1800e0b0a155c35f12dd0a861ce891685230a8435a424da4ee090a0ddd303102d06ae1c683ce831733e42d84155870a19fc96540d18e8a4fa204ec0cb249d0086444802101a20df4a398675037206d41be823f015a51cc3278155013a46e448e409d86fa51cc32781b9036a08fc05691b9037206d41be823f015a316c065896b0b0606ec0c7818b066e0ce40a081ab062a0cac12687b910be0272126c935108a4b620aac155123a316c4968371037206d41be823f015a032c4b58583031e06ee3c0905d013b06e40da837d047e032c4b594730376266c3a2809d12520e1c1ce88450e6d06ee24f898082ab06e40da837d047e02b4a39864f2371054e3a28f6881a3008444481b9036a0344a39824320ae0d941c280ad02aa054c2f4894682a70554056815303760a1c1c582910196259c46880ad036e06d440887810f16215c41082ab05621eec1268ede852321f42c283250f2d06ee2f4891c81a30084444889f01a20d140dc81b5047e02b432786751915034644681bb0372193c04d825101a22342128c719282103461c5867506d6193c0db81b5129a0d844258855062a0ed447a908102aa0aa415787bb049a09447bd86991eed0276327809b214e06dc6478cb704aa1a6448040219112008404e8291037206d443880d1128e0b841219057015a248c2f4c585276e2042170c871037206d43278677127217a4170823e8bd303444a3858106ca4fb4392409d911206dc5f78867013a340a148c8f111b225e44a381b7036a1f5442e878f125d008644488c91102004c0dc81b5004217a41c0829120ad25e60da8246919306d41238881002606e40da802111920d145fb48c9910206dc0dc827312f2054c0da8677048602b44648579291925e60da82e104861a5c34c8f5d03fa3bd2440c36b11e225e444049678026006c01280210f2e249c2bc896692f306dc0da897312f20d1418a81ed03f251cc420869d1ef525e661088f892e706dc0dc827304e21a0c69c492b92ba095c8394929836e3c2c12a8f1e924f160c3cb4921836e330c483c9071f6e07ac7ff490783ca07f47eb48d7836e06d46a281e503f637a2016c02d058d043e1b5838d0b360ec40879066848f0e1462840d18216004c01080d1048e2fd245dc5791645091e0dc81b5070a19d41234867873e00b236dc36b29511b561b8847c89d70d9c27545e9864a224a2f3c3a3062513b62bf814b16f103460678c7701a10c261b5858303190b462c5916082ab055449140eda8e61a7407641ab837606d41c082d082b34c1c3e3415582aa13340a9892b125a30142bc886706d606ac80f89651096215442b90630f8a1d7ca4b9311125224840ac88d7071a166c0cd904f00c204bc4c94159836e06ec1d281730bd20c220aac15302aa24ac49689270a6a526a0aac0250026056460485d90bd61b6ca07832506d626341c7893c82a713b445d815322fe176400980250bd606d40aa8e7882a7234427685d9002600942f586d502a641ac60485e6917713b418a836b12e62344440838d11f250b449e87c911761adc483497389da25cc9ad8c3892e713b4468838f062a0dac1d7893d0f921adc3c190692102050483592b506d60ebc3e3905d12e6168498649038d6e240a483c783120d24060dc81bb195632b41b148f5870223d23acc4950eb1179e2f3901e91eb06ec0da82d3107a0b42456c5a9034913b647a85eb0bc21bcc0db84ed062a2e4418744ed871e13b45ab899489db0e3c2f585e10de60dac2ec81b7002606ec0da8585126250b449e8b1d0f2e261c35b86bf028202b449482d9068a0e04189890117fe22b4276918d0c822c2a498c38f16ad23d62f585e10de60e3c47a83530f8e41744bc48f5871e06d418f893512621b94972933f189a217447a87831de608944084979a5ca24c4952897898731b9c44c4c318b124582610c7c720c641744974c1786da0c9462490be981b431ca4b4baf8a7e16fa4e6cc211c8e305c61c8e3c92cb15dc954493d975e0eba497c95d20c241ca492c53513312436834933a921715dc2d84907a102240e0a0906a91e306dc0dc83a7199517be2cc873a8bcf31ac45d4559871e42849f244eba0a64f92163c5eb058e0e742f086f509d60e7c2ac888d04fa22222acc6e7036e3ed40e9888c89d713ac163839d0ab223d22b3c1b7036a3e249c18fe68ab30e741cf890d04fa0d140dd81b50ace156416983b71e3d159e1ce85eb0bc21bd42ec81b7036a3db47c38f89076e)) (q (ReplayFast.packedGroup 6 0x6d442080250d3a06e400d801306520c9c44983dd113d006e01080ed043a0b1a009c013003600f4046810b036e06d442085e10bb219042258451083a009434d869d1efa3f8c7f28fdd03ce1026249876087bb415c16340ed87ba243c13e8020805b0094163837d01da00941db802c8807399c2b28ea8880306dc0da93a087c306d40db912885cb1a3417243dd851200821edc59127c50b2e0fd8df8858b07bc6f242bf8cce07bc0fd8e80804b0094163821d00423c7a012c1b7036a009415f82c503da07e47bd42c5836e06d47c881e51f750afe012825380420a24145827d10e2243c47888d906660e8c4b940258bc217640db81b9036a00941298567066a0ccc1628d331a6a248498f82f7057e1904229844b05f6148a0fac1f5113d094e01285e10bb206dc2f581b50ace0cd41658921263e23cc37986412006114c37f8ffa83cf06dc0da8f7f1f5a079c7ef40259d7206dc0da931f0ace24847db8f890bc2176400d80250c82472c20e845308963fbc7fd8ff504a601ac31087d322563b94203919d1daa13dc8e3900287870e6483c43058d3a3c52166c6e900010aee2d4917084930aec1248fd303d238aa124c20303d637ca11cc84d0f8d082e05e8de1180d081e4838ef483eb0c7444c41378b0e15042db40bf8dce000204cc6e50001021e47d806590964174989405ba5664c0202cc4cb0add00fe260853b0a4100f60db81b51a8a235c652402f89ea4a22004c6a50c921a9a002c53f22f9000e03080991d1500060028f5b00063cec21780090002373a004c00508023d6a000c0051eb61c240008f5f00123c2403885f11ec600147ad8cb1196608f43048045289e3c7472581cd190a1da411b82070c6a3cb47a382e105f24e6466882691cf900060028f5b00063cec78e820903e207f41038dcf1e123bcc79680011c96310443d8e7d21ba3d8a000c3c31ece00bc0028f5b196232cc11c81e11ec600047a38449041500060028f5b0006000479d402f9e3a00bc6e7800500b100be0028f5b0e1200240174037853e4cda004c0051eb607c478e4005806e3c241ed800500b6373c0018f3b0c0601142468f4700123d4c229803d1d6a00fc1e180910c823d9c0368623081239f44138f62807b00dc784926900ca3cb2004c05b1b9e12347a38845054a4a1410e8045000a00dc78480031e7600fc93483c31d6a3d9c01e84090fa61f5c3ec912b0ed61ddc8a8920f0c1a39f48df81210216392c23880bf0012477a01fcf2d006e01947844005883a00fc7798603000a52e47a3400580060012032c1ed1e39016e01b8824807f07d401bc0651b9e00fc01b8680807f373c08e8f1c806f01946e791a31d8a016c0018f3b086200fc75a803d010e1d8c86684091ece00dc7258abd0c2900de0018f3b08e200dc23a83dd1de63d7c26682c9039219d436b406580063cec01f8eb5007a32c44338ef300ca04dc78e8e7d1c96000c79d8471044a33fc094876b0fae00dc8c3842d1ea504de0328e4b1962219c779807121ba3c747b1822500063cec08d87af0491019603880410eda39f4020807100ca04dc124d1db1e8d04de762806100063cec65888671de617ec314932105ba01c401f8eb507fa107c09b887f1ea504de3068ff880cb32c44338ef32346019201fc629036e000c6588cb3007e13dc3b28dcf10fa01c49908043222a3d4c66a83a30c1a04dc4408c2b060a00a4124906d042e15742a9836311460b3406c403f80063cec35d92691de617ec01f91a31d8a1d946e7887d00e2010c3ee8f53083a112c0468f4700d21f8c73e849508061f8486683e10a4a13348e08f668fc7042c0018f3b21ba04847b18e4b0926312a3b2c6bb24d2185630a8ef28ec311bc7658b868d771aec3408dce8d7732c44338ef300cb3cb40fc8f1c80071aec6e780651eb6000c8e68f0880073c7400180651eb60794779926903da3cb2032c0650e133bcc0fe8f1c80cb000c0328f6709d20b3c0ab406580ca1aec6e7844f04151aee00184011eb6185477992690d033cb41028f1c8c2b07ec78e43db87b63bca200c2091e39082e3848f5283eb0f6c78440658006019479680771de6080c0f58dcf0fba3c2203bc60f1b490196105820103ea373c779802f926a3c22001cf1d08023bcc03b8003089e019473e806d00a60242001c0031eb601dc7a984011de600bc1e18614805f00bc7ad46158e123d9a03bc0771b9d17c634c8f6a8803000c0fe8f5a80cb000c7ad806503fa3bca032c60f00a6036c0018f5b196201dc6e7840100e200e46428f470c5e01947b1849b0be2107490393990fc6392c8f3823d184e3d7a2f8ce3907da04a2200c0031eb607c47844077800601661048f5a805f259c7a940039e3a000c7a387651b9e49943f3400380ee39f40328f1d0c023ad408a84950006188c32083fd19621074228844d1b9e3d4c01781ef1e12021c3b0912b0806183403d91a3111a3cb40fc8ef280073c7403b8e7d022a3d8c200841d08a21f946e7800300b1100603b8f1d1cfa045424a84010963180492944019cfa3c747b182571e1209d40f289e11de604ac094845107d901de200806d00ee2352200cf1d08023bcc2588dcf196222343f344b180a64a142288c11108a44149378381231a398c46f92cc88030f6c7848f1d239a07ec6e743db83ca3c72002c41f1e75000623786430c2a) (q (ReplayFast.packedGroup 6 0x15c23b6c2d1078e142c3b28667129e52644ac47658b3a0f341e585850a6e1f04299885d0ec915c61e382d10792256447685330a9a14da285c3c7295a0574285857112290b560a082d4878f0f1c46146678b06199c3b082d1079a0f2c2ce85370a161f04299815d10ba52b43b2d30111b91d861e384ab05a224dc4a285330a6d142e1e683cb0b3a201c2854667878e0b444224537879a0f241e5859d0ccd0f1e29b85290eda0f1c3f288d2878f0f1c2d3858b0b790f1e29b853b0ec21d0c3f98529079a0f2c3f283c70ff61fb42d08982878f15fc3b085370a520f1c1e684db0d6e05944694761895614dc29d89430d021fdc4a446818b4e45c22f5d0730b77125c4ae45378eca12ac2d385bb129216e425582d1126e161c4a185370fc912ae255868110d112ae3408825071e1fac1b584ab0b120f341e591610b7e1f9c43888eb0e7e265c2c287ed0bd61f1c42587610e711a062d388750a5214ec25585890b7a1cfc3404875a5fe12aa434c52910d112ae25588ae90e325ec2528878904b0b4445347dda0d21e0c8408903104100fe2d3803e8d031a0445e47af8d9e42723bbc5850fb9182e20984150ba200341fb44ab8956182c97344ab89561ddc30583df0b2645fc1c782d1104a16043d7884592ae12744bd47af871e21143d78882904b0b444ac917f132e1fae29988448fcf16943f347778b5212ac30583de8957182c16887770b5221c425585bb104912ae3bb85a90c1622042dd898f0b0212ac43a92a1123625d41e683cb0fd516ee2c585ba91031ddc43882bb0d0121c643888bc90f70c7c5ee487185a221ea3bbc77710e222f243dc537114d21c630582d125ce21c429b88dc90e315ec2d287af11a51dde3bb88e90b4a0f341e5858306d61fb43c0884b28ea301c47f92cf25aa263a3bbc7770c1621c22ddc73f0b7521c697388d2904b25643bb89548d031ddc469460b8a521a0430542cd85ba0b323b1c6f70001182e3b183c70c161cfc79e460b8b1611b416883f31b4e182c39f87288ec7234c294877711791a0629d886885a31a04412876305a24b9c47642d18d020b4441288d28d031a04294853f10d30e3c42288c290cf1b0440042cd8dee0b32422c3cd07921b94972859d1be11fa63c18d8e8ccb0f9433286b71aa6529432787e9223120962c288250b4222d2413c31f28592096340838f06da0f341e587ed0f821f1c425885d075e1c8c40ec70126191f663e087d8902702b49b74805815a366a3eec38f06da2c74481893c8d031a0443488a10fba14a43b247dd8fba16a445086dd178652b40ae8be7100a1d145d748058fe60f341e588050fca246c4ba87eba39216843f54805879a0f241e588048fe716142bf898e8fbb1d8c44147318d6e1c943278d528d031d8c3ee87310d0223b4a5685a902ba1b744c7857f0fe61d8c47685a9079a0f241e5858925fe00142948805932e167440385088fe71f7439886810ec623b41d0810b0fe625b2340c6810eca1fde29487e58b0a0f1c1e692b50d7a44ca340c7e50b521b74a56815d07421614085868112c21fce05a874527ce4982340c6dd0792162497f80050a522624284859d0d0220123f2c5850ec60f341e587e511d24ad442587ed0fcf168447247e58a821d923f1c74527cd1cc63ee8949127e168439884a112751cc62c2876311b616a42c485b90dba14a439889428fbb1f743b187e18576236a3eec76317ce2394a4c84a111c11dae826802c8a170f341e486e50a151d8e3b1876b25cd1f6642e92e48faf0db447c47d3a0c61e543e3886311f21c1c98647638ec6234c2d283cd079616143f687c11096217441086ff17f11ebe1b683cd07961fb43e3884b11f21c3495447658e8a16fa3b1c76311861d944694777878e0f3435e857d226623ea3b2c5a50eca1db68bf88bc8ec30db4954870111f115363b0854c8ccf1f04333476b8a5214fc3b188c28ecb15f439847638b3e0f341e486e50a0a1d86862885f26011cc61e383cd07961af495787f68ccf201433347098b564b72374c37b229d1b2e60e8cc6846b08d415843ab871e083c1b483aa8d77418c82e892a84bb0e440e9828504b91a061e583cd0f8115362a6854b0ccf1b9428246658b1a407c410814110aa4ecc915431b863e0c6c52b464986da31f4954461580f220722fdc5a902de06922f8c577257a4c12111c38f06da526c2bb83af0e0e1c34959948284430cfc11182211cd6063a2f6c677218517ae42e88630f061e540c78fa112b9178670381f31f6d176649c918c869f13f427c8ed684f70d3c13d456781f209d2292ced71db613e476c452182424e42009c013112913d6009892c802b004c00a44d38026270a0adc01302b5028e00980a288eb004c454440980261cc2200c01312fd05be009816e87c3004c4be43dd80262542163c0131295094e009893283eb004c48f41e78026244a0dcc0130cc906de00988e6836b004c47140ed8026204a01ec0130d9500b600985ec8053004c01440258092072a010c053128d006e5338a2f04fe290a009c01317fa0f8401280130bc21a740da85d90c82107434d810b1dc2100478b8f1908a2112c78784091e21004e009802d04a5004e01081b7036a2104012801b0d3a1a6c6278e5909a60e7c0fa888900260a2444f4021836e06d442080250bc217ac34d801b1cb20e8c37a401b836e) (ReplayFast.packedGroup 6 0x10de7a084371b8910ae7988f350856370a264c1830991266e0ab89db022e3ac237ac6f5018a00a208bc117135d265e1ee802d038a31724cac38d27a1263e8a292a888d327cc4f789d9131e26f20eec08108d207742e883fa931f03ac9a5404f848a090c02788de8637263c18d8a66931f0c6c4c7499382ea05b4014498f864a29524c6c5351411262e9fa89e893130e3c40b8c79103d261e4c089c693070c744d2498193c621ac507497f938a4b244dd497da42626aa4bdc9fd13fe4b244f249798aaa49124bac6831f9925ce29a89c492db14d44d7467d85320c4a335c67d0cd600b237ac96d00511b162bb8573142113764fb93f513cd11a6040929b08b1040e35e84dc807b1c642d584c1232a1c24362856f0c621bd401e83bd08d2040a2edc5db0add259e4b38577095e129c5d1496f87de52824b6c8df243525ae25784a7095a2e5a4b3c4c10b561c2429385290dbe146a4b2c4ad15be2f2a4aac599094e25524b0c5351719256633a90a292af14d454d4955895a16c429a8ba892a312b4548494f894e2a424a5c5ab074e41b40d2816b07c1252625384ad1715251629a8ace86bf1b9c1af4943937617c44de48f989422a82165c2cb1ef50efe460868509060dfc33a872b167a23e485183bf157a091a47cc5af0dee1a142418c610b1e26c447c88c291831a143a08482823f33ec06e811e8eff3dcc5544729858e1a8a241c6850efe23044a1858b259e19cc39f8729136216fc2de855f22d6120ca44919122b236a24a1c68505761dfa460c77f13621a1496788c101aa1cfc72645e783b2179a49fc3e50a82115a49dc33d057124de1928a60919b075c854413b827609c23bfcaa9119a1dfc1c789b10af22c8c2538b2691433dcc45048d98526086a466c68511b219cc3bf89b1070a24dc8518935015a129c4668ae4926f15e41c78937050e129c5a549378b3219cc25384af17420dac36d9111028214a429a8403176124d684e8247070a19cc851804b11c649223c8c79117952486a48881891b323644d8477f924226c20b3c1d9220d002e0b3877f001522ee1c788ba80471e9401149338dce2dd2496c39f0fc523e647c8000821b16140868bf89257161490a8bdd0f161c0442b92a891f30a1447c42d18be60b42490c4a7171d247e1b8818e923726c406a88c11c99244e1f48486921f1664a5849078d521a2c34382d185a2470a465c59b1195240e3c1905a91ff0ddc44c48f98dce532a479c37711e3166444c48eda4a24eaa460c0b501662c7a342c685155520760498dd28d0b26c434288d28d131f1c1478abe8d0b0e3c342868914751a1640e821d051e16141c788c1157e2cd467587c70be641743428a9c903b0e3c90a8bdd0f021e2c82e885710422a742d0881c8d130a346a88d368d0b168439d930d0d0a1a248e186a905a123ae2d090a4905b1c6c88547f9851a354455f42398472320a168c82d0ff1000e168800291d30b444c5418785a2061a3a7c2d10e9d002e168800a8eab0b443aa47f985a21fe22e7c2d10b9d239e16891b68e930b443a448d391a626c453f88e911ce05f45128a9d04c21e3c3c1881118be02b42f68a3a91d329fc4698a4f11ce05f445ec8bd1449239e4d88a9509422a72472c39f06fa08448dd90aa91c70e9c0c086770702084462a924316a6340c06682c721062faa470c5410cc9237622a863119b1236e1eb84da91a7234c55448d9894e12b45d542d585aa420246bc3e50a8e5212469c8d3136123563328c3291a7129c54e4825904a2e12465c59715c91cc63988722821f233408d810e91873dcc2a18f1291030cac44048bd90d62a7245ac68317dd22be949881691534cc40ed807b2475229e07582c291474adc85893049143150c7aa417d8b12245209dc13b02f9227e19a830e91370e3c1b491c904fe415244cd2b7218e24920bec07b02f9225650687c90445224e88b888da0c622263e3881710960ebc485870d12c9220e1c6827f20ca445a173c39b20c6417417387ba91030dec14c887997d216ea43ac36d2546414c988487184220e8c3c492f116a6340c0ec83dc90d3438c3b0895c908b16143c0884b1a0a2532412c6f7017d1df62c1839b124e2f3ca3a476185a21afc0309097203e21540978147076a059c40892210ef916ee3c7885d17f2438c2b8c6df02ba2cca00ec39d065600722a8c58d08ea0fc491543cd815a1e5a1e5c7811096281a19bc6ff10410b461688579079a0f2c2cc8e8f0a5215443c5936910321d84a4b85391186229c2608571066e06340a08ea9116a127c457457185a215e41e683cb0b323a3c9b48819292e230c3b085290f1e217439d85710b7622d2403c37f08011fee31f86a68aa30b442bc83cd079616642a847f78ce6435a3f9c7c706a51cd639a930c85a30b4446547eb865643ea3f3c38d0f2d1f962638d608fc30e2c9f847c18dfe1c8a358c51f0d62148a00ac3a10b56005460d476d8b56094c0d4476586ce4c422b8c8830b321ce498286df113615c48ca47618a6a22f2333cced0b61005600a81a48ae305cc441453781ea03c4014450b874e0f840d044e981ea4d4a255c577181a42fa1e4c67f213a13a492043c783a60bba168c4ab078e142c3b0858512921f841e484ab05a224dc299854c8a17142c1e3866707921db429985370ae21534470457185a20f1c28587652932)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44a06876c811f08449e0808f008a4cb2268c78f20c61e0c83488170e5d0f766388f5109b23cca09cc18302710f5e2bb85751531002635280090d2909be06e80e1144107ce2688be4834707b46fc4119905a19aa01ec119134e0f7408c803d0a9e19dc65b81a304de07ca0d1c54f03460f7408c84db0af227f431b876f0cee27fc95a86bd10a221543ff83b50f8a0f5c408463789b604644fc849f13f5136e1ee8119007a16bc2a7867709b607cc948826e89b715e408c935b094e2dcc4b0935c88d30de423441f3820a07cc73f43dd807a16bc36883dd023200f42d784db0af227f429a863711c626fc2cc8747124a4d742c8881713de496494946378232136c4fe85350b5e1bec1ee8579007a0e043a3935d12b219d44f78b450f11136e1ee8119007a16bc62a854f0e8e427436382c70faa00b426d863d2295153e08c894889b7129c2578b8888d32174a57886287bb00f41ee811908d2269a259c5b1109a205a234c1192852129c5c68b390ae616649ae85b116e6205c9ad906319f62b320f9c1f312d62b320f9c0df01c22aea0e0c455008e116a08cc03d023207040f98cb5196e1e2434842cf8c7a1a920f9c1c1023200f41c085af0e8e51ec4ac80ad0b3225b42bc89210b61070e2aa8c648383070408c81c3020a4a1c73f41c3a6b6070408c86908383136c2d787470b2200f4a3d8677038214a408c85790a92070c2cc81f3020a16c440c878328ea02b424484870aca11941f4844101da1bc40ba916b0a4d05d60ba816d0de9070e2d7947b0a9219dc294857926b61c240e186df0f324cc47e686830faa03b4205863d0c6d07ce2bc935d08d1070626d8119007a16bc167874728f625b42a7803d09b6046416785af0e8e51ec4b6871f043a11b433b8f4d0cbe20c43ab882f0fea42742bc838f038210742598fcd0d1a26820e0d35b054a08743cc8ad30f3a3ccc0e08ee90592321c9698f251b8e07cc77f47998cee2652167c46d054a08747aa947d12da14d468e83e5059e4162384c38907162762368d47b0e8d1a4619989831e5d0f76a3d83dc8a9f04149438e7689b704644be41c38af22c2208cc03d0b5e0464a3d81c30cee4a4426d874704df3c7c65a8c550d461a44349811512ee09bc73f44db8232070c0d1803d0b5e0414a3d874727f5108e368896e834716bc01e92910cee1634a3d84c1030216ac471856f08ce339c1c385ab134a094c73181a3005201e4384853d12cd0f762d7874685730dac4c541c38a9e00f408c947b070216bc0c082b9042231541d38b53058e09dc13981c307ba1d1c31486a48573129c15c42cf859e3cf43cc8ef485730dac15c898b08450ae63e48783242a253a08cc03d070216bc2bc810f09b60ae494888010cee490c05688050e8e164492c80a3023120161478f1e9003136c2a74119871e04643cb454f821e0cf625384ad15b90ae61d984db0af2043c3e487cd0f061ff43e29475094e02b415c867512ca427435b833d15c50ae6253821d0571136e25381810af200f41c084db04220e9c4718c5516a60b1c13b81c30cea200440c895489b70dac1c784db07620a1c52544db8af21f343e2842b92ae2f2a1ebc0ad067b14d4492854f09b60f5c24342b9871e0dac15c83b1050e088c5a742b9871e0cf423685790f9a1f1415c842a90031e0c8349215175223ec5d6442b8f9241a43e3905d12e22ecc5a492a92826166439d94830be6241a19ec36b067a0ec41438423895a2d0a19ec36b0f921e0c90a8ba9121e2eb215cc535179503b62c88408807b0ae44d3833d007a03b415c842303ce127c4d5442388460ae49ea89b488470ae44d1433d857226b2076c2b9100220140768819103e1e0c3af931d084503b640282b9067a165c400842b0af2127c2d8898d0a5225cc1c68367064a1e5c48880ad02ba03b2402c2b912f510ae2bc842b1269200615c836b13d60cf42cb8579113224944f6881710320e1482e878328ea02b48e4899a867b282c4f4931d0f061f2491a893b27a10ae625382b9007a0cf44008805172612b40f38b8a900b425c26e8855107a2e2a400c33d0572129c5c68573263a1e0c40c89610b621b042a78800867b0ae42538b5a857300f425384ad0af20ae40878add15860c944de8ae903ce2b8c29a8358857300f440282b9067a1e0c49ac7c927e90cf625684a720a2050482c8a90857315e425684a7064a26f44e187830f924f4419e838b05722d245d489351765270e98e8a9a93170a1c68f4805807a129c256857916ce19dc4e187c913161e0c5b5880528e9270e253836b26224d6c5aa498b8a6a15cc3c840ed8cfe164484e935924e2122424380ed269920f61da86d489bb347441e9058807b00f426e89f7094627ea26ec03d1386262c25184dc938715e43e687c51386128c4d449c3940614e45e5499b92b2275a01ec03d094e12bc5c4810f15ad25ae06e8b38807b034c0c085ab13361304253896b095e2d842c68677134a2e242bc856f08ce094c19289bd1746427449a803d0a520d624ded0bf215a215408d91bc934b0fc406684869337129c2578b61173e2e2429a8814932b16ac0d1906d02d605c41a2835120de1bd24c7c0db12b925ee0ab811726b60cbc18d8eac925316bc2a4899a886f0334494442b8f0641a44bd898f14224c744f6442393fa27ac4ca89c4884310ac21b84210845) (ReplayFast.packedGroup 6 0x4e2400441dd893e2a840ee849f0f45077624f84a903ba0e842d58c1b274e0694078816b04a606d4096808b150d077624f8a210732166424f84f7141a21743c78739260a438c4ae811f11661b7c0ae876116660772416c53514711e8e51b86d992c62a82338d0e728d9148e3388cee898f417408f43878a722872169d05d239228820eeca5d222e285a053c0a7034712a424f8a8682b714e4523404985a6193c04d8048814f12b44be83cd093e4f5c3a0837f014e163c29e90cf0cc6201c205863d0d4a1a0c0ad852302ba460451040a7879a15d424f8741070e16641bf89570b6220643c1883d0732508c7e686df0d061a94351863d0c9e198c0fa809b098e1b64229889503460e7441680a70f46049a0d1c5af03ba0cc40d14895836e3582395cc07146d1b667fd825704aa3a8ca2e8fd0870f1d041bf8c6318c21cac33a89570ab61a8c35386830a2618f431f8fcd0d2a1b641c382c122a521361cc8a14907b301c57c48318a7214d4544482fa8823d522e6c535149900963048024857f0afc2e646e9873a1ba22fdc3a50bf50b3627b82cc900b0e144ac43bf807a0efa290c06d0a41123e2d0848e90030dac49e47f5871a24423ccc37929611dbe6818c8c8eaf0dd459440a38702028a368c36b07a90f3636883cd0ead17162bb85c48da30f34368472f81d64dfa2e2c36d03150f3636585c5093e0f342ba8a2115420db42cd8a4b0716222482e8bfb1202526a1e6c4ad12fa1b2c24f85c5071e292c510859b0aea05d41b583d512ae1f4ca3d895d14ba036c19283cd0251171639785c50eaf1b2c5488597071e292454c836d109a2222399ca91094e26aa397c5c50da31b4454847098af223d2368c5970d9629241c5857906d61a3444d8fcd214a28d429a83250cea2a4c86b8a5a8b8b1714365849f112a2a822e2c7190aea127c2d581810d96292c1c58175070a19d436889570982163c86b856f14ba171419283cd04891b4619483588d9729e424f8a7a8cbf21ac54845f1943e17b624f8a208b8b084c10a846a89b30e041998416875b0c5420b42a387160a8a17bcc0714550a8e13f8d3682eb2f5c51b40ff863e4c1482980fe822f094c0d240ff86d20eb2047c6e714cd00f601e817525be00f43a081750422023c1be85af09b217b433b80cd1a06090407f90ab252a251c5ae85f10dea24a417b856d15d903fe01e817509b219dc68185ed019a0e7c10885c5022e43ec4718c8d23ba1eb407f869b1109045e01e808f02ea13642e2837d042219dc1208d030bda03343a0839f022e0a8c8ee89b504da4bc44a142a3898206042d583e106c60a8c09c8bbb2815045e2bc896d022e4d748a2901f13e9171610886771a0617b41cf916918021a6c46490ab06623234648939b19451366047897c847f026c2e2916682eb023c0ba89a10d8a26720bac175047e00f220bd0690cbd08fe1d084d90b5606041be8c1b274e0eec7488ad311be08fa0bac6d1020a105c047803d18c61cbc384853d0d9626749438c3d0dbe25f433b8e67086e05d49a6472f8aee261a384c08f007a51f420b8c630da216642d8881920d21c241cd928726fd1c264dd933b138d1b2e368803d082e318c04789a1136a250c362c86b1359105e20b803d06fa4f9c04a83510d8a1b2c33a91828d97023c01e841727ce0e7436546c5882e00f49f3835106fa33cc01e841727ce0e8404786d712da1b142cc89a10b62451440b8819200241a435d8708882f023c01e8741082e4a54365c96d0d8a16642d8881720ba2684a1191c90dce27ca1dbc3b71109105e047803d12da1d0436286d70b3245142d88417102e206482e90690da21b2c399870926fe268412b8f1a8e1325fc4e346d1807a0df436846cb9f9a41cc1cc89b88bc3308c81d454f8dae153a20bd423082e278a0d1c1a31fce3eec0f78e0c8347178410281a283bb23dc969933119a2076c2a4800d00f60772358c04707f5197e97089028be3023c68e854f822e055c8a28eb2811f00f404792df0a9d17a610481ef1fad07ce0f98bd28a9f00f4047837d07820e8478f810527f1047e9828a6c811f00f408f839f04220df42a78677218609042f4935b252a47749e38b5d0be24814136808f110917a62a7803d023e19dc86180cd04220df4120839f2156252c8ee85f122b209b49e085e929020ac22f4d24d073e129c97885e88be330044648da88b8f45a460082f30b8d17a65618ae90be22b222e3c39f04220df41b186991a0517163278b4485ef42ac108837d05ee23942f482f926ce49fc5f7451f83ae30020f6ceff1e2607b4792423f856208fa1dbd1652251047e01e811f020a16ac1d091f729a5047e01e86cb06fa34646d48c1b094e12b40568083023e0edc1dd839d070e19dc9c892db00e6147c34d84530c7e114431e87d50dea1ac4016451fa2961a0c28f853d0cbd147e2e2845507ca255a1dbc67700821bbc1db91bf0b8e1a6c229863f08a218f43ea802d098e1bd4225851e8deb154c8cb45c7a252171c8a5823527ba073208fcb43023e2b72377c0710119093633f824d21391b2e01e86cb020a0e842d5809329a51b461d0935b06620eea365c0931b51047e142811e8d2309143508215297d197e2bc84a712ae3f3231bc1051b5105b62638636806f05b401b46378dde0a422a7c4a712a1136e3658f811f5e07ac7fb44d9803e)) (q (ReplayFast.packedGroup 6 0x28ac1b68657071e1c94425885720ba1d7c972931111424d6c52140e781ce28c41c5813314764d6c8bf8a2f104e28e2099c38b12d24b92073c4df2226212c82e91c914f502ee05d8963145502ee2c080bb1462221c5098bfb182e23ec9548a3901ce28ec3bb87dd0e024f6a073cbfb11f616941b6838b0dca4b9461e933f10ba039c12b824f0f6223a4099918081770ddc32b820f09be227450d83972226212c429906320ba0b9c35d87bb0f4e438c4ae92e5046204cc07380e30176002a0bac64902ea0aec5418a3f14a6226c550417582ea29e451a8a49143e09fc1728a9082eb25940ba8a4514560e34437c289212505d6437886b02e9259650d8a1317ae2852437ca31180e1e04831911714f5192654b864910de25949268aad12e226cc01d933914c525c610c93bb144d259654b8a5112ca2ab454f896fa39225a6506885c92cb2944324886f27ae289c3a0897118c62a9498e89690f0121be3248a97147a21bc4b78a63007626cc9268aad252a29cc4b98a2707a225924b9c377073e3a34889496f952e25cc4b78a3c92e71924926886f947a1924528886f14c62a7c94a868d0b4229cc12f9075254521be51e8a9710de25be55686bf185221541da8c0690df21bc51393d70c9121be5288a3d0c922a5c4b78aad12e6298c94a8a7310de4bd24b9ca3d072e0ab610782ac92df29443248a970e8225bc4b8ca63188e29cc3738b31153d25be528836f12b3083c13e81bf017a4dcc60344df8b02137a12cc25905cd0eae13f8317052a0eaa324ca81152e19244d9803b18da298a481d30d0b422a7a444d40327e91926540897111122564556858106da19242f2868312de2a7a324ca81155a289c60b864914c61d1c65b890292b322244b88a81100a02b44ac87810f06418c3e48973144e03e40098e6d06a525ce1b58973262229ca4b9c98f0025222651e888912c62ab2444ca81147a0da44b8824b12e603e41c7897714e64c443e3905d111125de1de8aa9180e1a7c9724973950228f41b48a27071a25cc5398e6d280925ce5138a3d12e2301c3c0905d02724c04554496b8d1a47242d090a5075a2172324ca8114e639b44b586490d7e298a4b8ca8106d6294454f868d12df16849dc90a492d72a041b68a73262213643e44969a0c6445c54f496790d62a7a4b2c2cd155125863a192c692b3160ca3a495592224982097d0e312ba2fe409780e70dce002a4a7c86b14f51f863f089ac80471b9c01147038002426c7a887031eb1252687882db286d250e4e8893a927b29f40a58a56927718b48738274926b0ca45224929864e45ca488c0b5122124860e98a2e922302f44cf490f83a629aa483ca1902964a5450b43cb86f23c7c35d83ca830f04bc0c34903870242dc05187c9062a1f5a26fc27f0716137a444c3d1111124069498a2091cb057401f488991422f644448a7291432aa49508a4e91134a84521487995564de453a4869842e035a403c38116a11f4e2d788a08f8341a43c18d468ab71c643c480a30ab649623d1c0f91a122f32399cbcd0bae159c1a482ff22a916b637b809884332f345e1856101f20e9c0c08c0121ca239403d86932369057e3729422814f0304053803d146a26ac0af88bb14f1029e2bc80c102be29e41b580a702b229aa053c0a712a603040af8a7906d6029c2d6838f0b3216bc50f821902722f2c3c087d3031e3e840cd45ad8182057c53c83d704462a62110c38f0b1e0db488e82e7044225322c7c7c7108a34da111c36d071e1664a4d822311121f2482e90690f82520a0acc1592621086640b85ad103d04e694981390669057e06080a702be287c1e8873282bf030454885790182029c25185df150a14d4549815f15321d042c7821882bf0e6c2cc80c1115613dc3d18a6b25d24bd43738c3d230a03a40af88e88f4722ac16e86d91102296a3b0c299065621e236cd0971096418c43445df8736177c9bf40c181821e8a2f6ca7b0942269a060c0c10b562f0c05340c1818217b210cc2cf266a198c40340c18f46029c3b082191202030448180bd0db1240e24f839b014e1cac36580bd124e1fc43c04901818223d624f8a368183030440280ad0db3127c53d877d14d9086636c849f146e127c3b085af0e8e029c9488cb504320ccc7978a7b11bf0c745364219a1e608643c487c71542203c3eb4761814e49343b086d9893e1b623b0c8df09ee28fc443839f06f2225468a9063145e438c4ae92930ec20cac51648df893e4eec55048c98746453a457c1d906610b3e34982ce8fcb03cc07b802884332e4c87988948273417483183a327ee438c5fc892f0432057436f826503b206dc3f281f50812435c2aa855312f21524a2a852681831c641d18211070a201400980c7018203dc0148139006d19ee45785b0836b420c9d7864f0cf6026c6668b53036a03dc4b4489586f20f2a41ed3f725c50e469b280d7825204ac02080d684bf0e440e9825e8cbf41748e48a908993132401442ad86ee195c60380bd0f021e1c83b87bb0f4e0ab2135c26b269112a625486a6879b0e64a0f40a7879a029c39943cd814e292441e80a7079a197c9eb8a98907b029c52483cd014e20f41d085ab034a306c0b5853715224724251885d0f062a140458d8f025920f6053865f8cbe287a053c0a70f4712b44be40a7814e077624f8a4a814f029c0ee83cc8953) (ReplayFast.packedGroup 6 0xf0a0e7c487039e27321e5c47506450eae1d284e903420eac09443c3839e121a091d1772326048a1d5c16908e90d7e360814b263a4304997433b9fc24a3c7be4323890e12241f8846700510c260df83232829002e0a2800a85ef29cc52883ab14c503b633c80ec85db475418940b1850602c2172c14116390b3637b8b8300010a9e18b9400836306c40d987ba84df09bc52580df14290a5e2ce86e50a0e200c95b425d8736213202dc6bf06e6016a0b2c59d0dca4d0428341178b3a168454e41038142042206ec4bd0205013e1c08141029e0644056812d228e013a068c5a50d1a03ac1e140b982824ae205bc5ab022d02c643087ab10be1ee41af40a38c92028c058892d01a202dc50f8a49259e1d149f3839d14d62a6445582cd01724bd454a8a930fba217205bc16501a24b3c3a280b7073603741bc825d149632f44d0425d91da1b1211fca6d0dda2a720e4ca750dda2aaa06ecaa10b4626d4529908f01ba1e3c3c987830f5611f436a833b14ca311c12e8a7482cb0df4967874527d24f9c1a8839d02ca28545108a190d1a1b9c7b291fd000105960b28379039220443c0905d0b4a4a8c1e58a42839316040568129048a036c3278b4d12b905965298aa1039229d205bca2109422672058c0a30c9202c406a8745016e28d448489aa816f028c324816501631d1405892ad06f60d249508961073e02dc54c8a1f14b6161441e40b781624a844b0823f016225843a292ad06f60d241cf8583016e1e046038a3f107a28b205bc0b112c21d14956837b073616941a485bf073e418c82e819b01b609dc13880d702561a0c007873d249614fc2a080b7029902c60588a3514921d1414b8a991e3e197c4224297a2e24ccc2d3839d0b5a2a52058c745016225520e4c6e7166105963a2895481631d1442780b102ca072490483c1074208fe50989631451072615d91711432169c1668a2482cb02c43a285bf0b4a0e6c0b284a90392036c0cd878f0f2a1e0c43182f723921caa0e4c12901ae04aca47800f10fd059642783310e8a16fc60a816522e2314c33181b70392169c2a2863d0d4a4bb489442318dca28ea0a9c6e5149d05363728aaa81631d14623839d26660f041b280b10b7e02dc2a084a9029a1a8c31193eb0c8105369c48750816f1b5c05b8963145902de35f81528163294c51f895914c9028e32480b70162028c53c814d047e05344d392cf150629ec05a93ab0b4246e43c0878b0c9e417442b8d032546425c533878914ad05369678a830b024a8450d814d14ce4bd4974885d09b2295a0a6c211074620f49788a5703ae0e0427a88708147028c0a689ab071e4b3c54c93d314b60e0485b87c90765053605192cf15324a8450f85a510ea053453541318b0e13ba073d4070fad028e0738131071e0a5c11880e702620e3c14b80b517ba46e418a880f0c9e340c051429786520d8449393d30c9e02b492189a284630e3c43d838f14da168490a892b24221e02098d2cf041626d2073d2cf254204c4073414d874643cc97887c703ae1f5c27a880f070221c2073ca2901ce0e3c1b590f30f8e0ca41d740e7804629d2058c649016e02c453c8a91259e2a641b68a4907164f4c52d838112d502c632480b70162039a099c94f1489039e9678a83148a25bc53d40e386f22c6a05cc37926164adc0a4884b20c641744ae80e301cd02c632480b7259e02c405c813186520e3c1b08473124d02e65298a2906d60a0c1948f0d0f9e0ccc9ad8aaa816304c42c0838f182e02c449a8a41124e02b405c40b186520db40978811015a160460b838f016202e4448413194a6233c19480b081730e049e9836d285a0d844008927075e193c35c80b90f9209143c184d9041a0c2416e87b102620a5c3a9814c825f0e3c3c087830d7643fa058c583071e249c05c80b106a62c743e3906320ba039e9b8812e816f192405b813314f20e3c51a80e713560a3469b87c90f0603540598c5f1cb61cfc54c41338266039c2f6413381ce04cc4cf820b871e0a3c91b41338266039c144838f1a6e1f24834911311f226d2099c73f12aa039e0998a352542287c2d28a79071e082c54c887514d608c454a80e711f650b43f8884a84631b94144933e841729e49508a1f0b161cfc1058a950b4e16dc29f82310f8e0ca4a264231a0c6417449790730d061a8c352866d24a5082e3728c43187a0b9452d4133846228c40998963150504ce39f858b2542286c60387810f0a418c82e87ff12ba036c1058a57026629fc2d3929f0b6e29f4294853f02961b041ec8a76826716941cd86e505da234439e8a6714fa1a0c1d186a304ea09dc33181d9026508c6950823114260a9c2008a3e893b250c2094401871e0ca4a1687d714721f1c3e487dd20ba4b9451d42a784621cfc2c592a11426100451d85a70b6e14fc1538a3288031b946218c3d145a0b9606d820a854f127451b424f980e1e041c787f117fd08c61c7886e84170e0c39690cf0d9a1b1c16381f50d4a05d6314827482670d2420040bb897a1f6205bc649017604cc0ba8a4514562684a1280b70462294a0bac5ed0416137c0ba420b82ea244410584a10fc1082e13f820f071626d42c5873f0b06082c601864f054e433c1c189a284631cfc78f4175933e128451b40bb817604ce53c8a351492226c54840e7a2fe2a4a05dc64902ea02ec2c080e7148a))) (q (q (ReplayFast.packedGroup 6 0x29ba0d4d2b71471065e1bd83a107760c5494a88a9073206040cb821b1466347437b81a88437083c3e182930436399c12f8a68843715ac10d41a9947628cc1188a2f124238ec7338d0b11b1065e94a83a1019619dc05b89a522d6065c0d441a38036068c9eb8a7a8347006c1358a7b0732029c2bc83a106f62a845488a9d06f21c2c97286e510ba217c94a83bb20d21d6c53686f711520c54392871503a611bc0d18fb51f9e3f0c2278df684d7057c00d8a7b0af20e841bd8aa106f24a541dd811f14da0c5442e885f11461b9c0e990690f722a6c17787250b1a0574327923b1cc603d41e541b38cca2e820afc01b02be08bc0d984a72932269a0d9c1b3045f129c4be41b38af2129c8e4885d20d226d44d383790e4a0e8432792b5135e128c4d48d9b07ca1bd4748415f82be2a4425689ac82bf15e400d859902be19cca4c90d713f650a49a89423161e1b941df415f88da057c21583bf146e26b41078375073216642bc935501660a0413587810f0e1d5c0d9905d0f4e1ce42f7822f0c321ab434385f70e9220a432c86ff1d0d10ae294852f0a5626b4550842b0cca2a1a0afc3990af23f34a1186870d16057c1df89ad0b3215e42d8881920d21e0c9a884ed06f21c8c35482d082bf15e40af42d18b3215e42d8881920d23f341bc83e30e46246416840ff8d0a1654a3193511369006e07f801b148103fe00d857901fe029c530824d8a62057a07fc36b0af20e2c00d80ff0b2e137c34690a51f9a128c298853520fa29840f38a5e81ff006c52e4027819619dca37809c8037009c07f801b014e093200dc01b049b017c52740c78af2088c529401b875216bc00d83810cee032c33192cd018e49043a3835706a2084c129824d0f5251ec3ba93370c8a1e7200dc5790b320e3c1118a530ce6435c9ad8a4d0a6a006a336d05d0b1d03fe07f80268923301c51d42c18a5214c46198f7305731994555401b8af20dac1d4911103160c7c00d40ff857203fc160947b014e3dcc2bc94230dca197a160c0ff05720e2c2bc82c081ff03fc0538491014e14c4a138bd7152912462cc8579071611f4a11827f046103fe15c86730572435c2bc80ff26b63dcc248866c81ff16642bc838b075203fc23e935d003503fe29a882d01fe29ba15cc3a90b5e1d1c15c86630af2029c1118aab029a14c4a1146638702085633b94b3259a1a9c10a91a085730ae41eb82230cc519b6118942285730dac2bc82b904fe088c51f42b987160ae41d8466395322f5c51f464581ea14dc23a8912832f00646cd81968a4705a473142c18cea031ca3d83830196164484e809d259a4904291916b049a1b1c16082c909120d4410a83f9132e15940a2863d1ee619120d4c537024e4cf40d4465f814e195e54a8649893e2a72322c975229502de1c08677259a031c1a88213016d124615187cd0f8a226c5e58a9b0a562a7215cc5790f921e0ca3a80ad0f9a1f143e3905d07161b6c0a0859923921f7c550852928ca2cd43cc86b70c9e4afc54d40278572268415c8027117628aa02fc53100bd0ae615c849113d2472443187c50af2226ca4b83bf1395124615c84908bdb129c52e449186d612444c583bf0f9a14c43e28bbe89bf141c53242b98572137c2f6803d0bf20ea4241805f8b2a017a239c38b08e518be505889b13a517b61c585790c5e11ce23985990bd918be4b685f90fee029a013c3a9007a120c2ca8579004e0ea429884828bdb44441b4899e8b07166423e42b98572137a215c4a715350ae61d482b9014e120c2ca8287071614c423e42b98fee15e4215881f0ebe0ae2215c4a708551606a4b93df102d137e26f89b50a0f15dc11144eda6aa2caa26fc3a90b5e1d1c9f944d98b5e30cc2a38f54892315e43ae8490882f105c40c44a992d22f62248c4a7160511f62bc891c88e70a1c8e942af819619dc491809c84670644157823286770cec7be863923264a347554279a5921b0c0a5827883ef07dc740446387b23842200c3471d8d0f6621684390876384a1e1c075220615a2028c05107ed09460458089005107462af81a480930e14065867f2146427404e92cd06ae0d44109924100a6251c5ae8049025a04a49378089021105160c08251028a084c1294145827e14dc0d440c7818e32e2024c3850d9e012486b40138e32004c3c480f709e902c60a283850cea028c065909d013a4b34a4c90a306a2085492081d128f606dc164926f0c7a452c34886830c5e441c5408a9f14a229cc05891c883a30514051867501960e14851949915022a7c52887cb14c616843468367214905861f29240828b28f40519499150205141b4838f03a20e0c05187a90d6e19cc86b8aa50afe0524554935b14e61b9c98887c720ba240a0a2c0a32932051454041498b3a14b425e92e50176217422f87fd11b6516a0a2c38f06ea07441c180a30f521adc33990d7293211b451383c314e605144b38a5102724ee43f94145954a15fc2d288c71552150c372852d10b202ec61e874d1e9a05140a4809f0c8a12440b084630e9d0f0e51386e70f4a4c421c4c7db02550c2627186f485ef24ec87842eb81e64d92150c38f09d907460e894990145074651e8a6315020c241508a73052a0e241b793f50dce0bdc3e382eb01f20e9c0e887ba86132a041508a731112289a150c2a1150228f453183352772028c3398c730612) (ReplayFast.packedGroup 6 0x190c32c882910661a3c2518493094e3cfc20589a88bdf17d432194a30cb117162fa85f71e6643f47744583a78a1522297c4c119ed13be50d8a23010e28a2137c26f250d13b65f48a2889bf26d42538aa0810305fc040401d803a057c06344d18d3e00d2259d37914cd03060608a7d0fee0bbc53c40c18ae61602024d37914d50076060801b018e01242cc84b3144a0e5c00e8a9515562254831905d03322fe497a815d0dbe2ccc53844b38b5e1d046298c470af21dfc9ae8a7085732a5415c8a3a803b096400e42b992c62aaa12cc5af0a521dfc15c8c328183096423680c085a32064a5a4259818e012416880a72932096400e821510d61374239c539150d0966053949908e600762bc83970b364dfc2d880eb102e085400e8c3706f20964536447390d6255a168c049018e006c16842d5814e14a4a1880b9070d0b46053949914520b44a1884dd070d0b4605394990af228a416a8399284630dc37186e10d0e0b4216ac5990b6220648348783102e4174a4a86b726ba472416a8ac8882f284c51488f3144506ce4db84a7156901260d986490366012454a438b86f2166c9bf878d0b62432401a427f8e120c5420b41b38092029a057c37909a10126024838b018e12cc2418473015e0e5c2cd84df06da09fc4468529222e14e40d9427f8af20e5c2cd84ed26fe171413f80eb062a105c59344df8af20e5c5da80eb11064dfc597945702c319dc0b040af8af20e5c2cd84df06da02bc44984ee815f15e426f80af0b05137e1cb8bb9176a14d439744738fee15e4239886b09dd08564358aa0809312cc1c580c7003616bc024874709be0e0410a83be89bf137c2bc84c10b1a11cc29791170b9b088c5504583872e166c2bc847d269616c413f80eb10322cac6928b248a5f14a43c790630f8e0a8c0718a3e89bf137c282c5770ae62a9a239c3970da101263fb8473009215e426fc4df0b364d2c2d880eb103e1d7c1518a3688e700f423984df905a220c4ab44738b3611cc2b9862f17a2129c1b48b2488e750ac23944b38716253c063442386a20d1496683be8717031c00d842315a20a0c1c584b30af20dac36d83b102821f243c1906928ea02b43fb8af108562b642518ae489672baca2f857315ca232c259442389be16342608a1b0a0a14a41c384231a3a0f94364934f009d1416282852f0cee032c4d28d9b0ae304b4094806d012114be1c58a1304fe160a282c38b007a2abc2c144df89be286c282838104260efa282d4310a0a288c29785b10b2e2882297c819103e41a43af88fb05462ae2109d2cd0196084c295c12925a204b226fc52b0ce6435ca18857909be01245e5881f0ebe0a8c50944df807a2abc3c884de8a5719cc86b8acf128a15cc61b868d159914162bb857315dd0f561cb83d489df14d45d844ed8b3611f226fc38b1a6e284a247c47d13f511be1c685790b3614d4492934b0e121e3440c8061063e1e0c00544178702105c48543ad817a1df20ddc1bb292d061e2988684815f0e041c6859b0aee16c438483ad103100d603081870319002e1ba9493015e063401a800a816f0e3405b40c7818e2902215c3e51b361c9c91440c78036031c50a859b0af209742c08a4f014e5264529837911322934247935d0f1a146c2b88a42818f006c52280c7014e10aa063ca4508de031a247c5290cca056a237ca450ce6435c1c785cd142a29342b98fcd2696125c525442b949e2854524838d05df15d42c0428187060f1205cc58d07ca130468e934f08461b24027c1b90ed5006e027801b148202e40eec1dd149102e69eb92951496294c5218577260a0de442e88a30f0641a45268821129a128c35b864f0172291a00dc04f00362912027c281009e0bbc157836594b6127c52e42ef809e0bbc0af8a6085df0a0421583a1009e16ac053935b183606949d380f102d6094c23a812d19a2011c1988365090e1a741774365814e0e841e0836527ae16ac60d81a5274e03c40b5825308ea04b402384870c9e15e423791c90d1a217443090690f561c94583825f16b111be8c78b548857013c00d8a56878f057c1df4281809e0a02083c5310dca041a177c84123263aaa140c5ed1345086e10d881884c718fc6c5421b8b1a1e0c8349081102220844a68141015a1adc32784890aca163446b84f283532a0c53e895b1461068e3728932832f11d4096415f8af209320a4c48f0a0902de2bc8580809f057c2bc801b0346013c9eb868d239221843d5819707320e0c3fb87a90ce629f435b814914fe4d6c05b8a6704be28c2027c1a302be006c2bc804f15060de48e4885d0f0641a495a87250e4629f432786b7094629dc05c8197893e29e205cc58d1cce0f946cd8565017213ca027c197009e127c54c404f814e0dec1d083bb252a472442f90c510ba41a43c1857903020de439287230c9e1adc0d4876f041a086c06d8af3034215742a9815d04c6013c7b94263814e127c24a85091529013e2bc8529009e13ba10dd1c910c21eac3468399093e243c13141a9a39221843d5868d093e29ac12f8a34832f0dec1d0868d239221843d583bb062a4a5442f87b9032e29d4373825f078e28fc0ae80cb0cee45ac0d241978d1a4724432885d20d221843d5929507320dec2bc83790e4a1c8c32786b70352128c0cb41a986f2086c0e9825f03524b34065820d04d7210c094421ba56a)) (q (ReplayFast.packedGroup 6 0x166c33d40b78af21fdc26682a5011f0e6c9ae8897071629d2030c00b0fee00f451485770b324d7415c85b114320dec40c8299065613b2005c0b700160a9400e824b007a141420b85990b6220641cd90691f9a146c3c6937f0c320534118837707c61c8c48c86530be61aa42e788e7106a1a3c24c8e8f026a140495b87be801713dc05b8505007a0a9400e84170b3616c440c9069011e06a4282859b0b62205c83190e312ba01841cd88190f060dac0c58989062a4a4c005413994ea29bc47f8a2e811f02dc2bc803d0272166c2d8881720ba418c871895d17f241cc0ae86df1666125c047400b94de225c0058a2e827328a4511837911e102de152801d070652643d480ed0d8e0b1c33481b7027203042d78543007a0a9400e816702e2076477f81af016e28ec2378aa282e305ec37b80fd1d86000453882e30085030601e8a1b14fe0e6c060413987061ea4152801d0d8e03b41638669036e526401e813902ce05c406d85792695059e01e82a5003a15e49ae8b0906b2286436f83150746059a09cc5af1436166453e8a7b0af226649ae84a7102e299c09c89a683af0e8c0eb867c860f076433e42b98aee16642d888190f061c7c01e85af29361d1c558837707c6341478f4049814e012454a429d896629fa117c38d0726299a0f6c0fd0dee02fc53840f38af216642d88817103241743c180f32602078e0538491152903ce50f8c07142502ae10b80f308ce030c05541d184a204ac09680f708e9072623a848681db17442e980ec834344fca0d419f9832139416b418fa54e20620a8c0a70571053e2408128827710a48174113a76a17a494b8ffe80ab02348b292fa80870d6453f403d807a13dc152801d008613643e9880b02260f5c07e805501f213a41678e7f21be3d2424a8c470b9a29ea089c0fd0a460f942c683a701fe1b24261829d09e6054428583e102de0c1c8f040ff859e06e43fd87288087010c152801d01fe03e402a40ff854a00740c080ff0b5e4a5437d878900861d1c1c188c9042e035c02a40ff807a03f627b85ac80ab25f411789508087010c2d78055252a03f202ac0430b5e015407ec7f70e8d0156021858d054a0074471803d0b2a13dc1d387410dee000407f80f901fa01540898c3301a6127479f850309fe3b0c0cf86b508be15e4747411387ca4d5c115944924590156152801d00861d041d380ff01f2238c01e84f70b5e151c02a822b282e074488c4055807a13dc2d78547054a00740218741074e03fc07e80fb01f2238c0c0811322de0f846cd91191cc61a742b5805504ca2212089c043007a13dc2d7854707ca0a9400e83a71272069437a869d08b247bc44240ff807a13dc37b80010b1a0a9400e88e3074e41b40d0855d0abe24e407f812b00de1d2c04883e51d52399c27985290c9e1adc5df881920d244b40e440ff89ee337c49c858d0b5e505c06781130bf203fc88c854681ff511c3b3404381fe4a542d7803d09ee230c0218f730a861d1c65082a5003a06041c187a90276232416482651dd2079477f40ff81fe0a9400e803d09ee3dcc2d7854306661d1c09dc3830ce61ea42c886cd0d8e0b1c3508669081218a40f640ff8b5e00f427b88c3054a007402180f91ee6238c2ca87410af216c440c808f0f0641a425380ff129a34144cf4043807a13dc7b985af0a860a9400e8595074e010c0b885790e8e16c494a808f034204ac73b8497092a01bc7a78e851e7d010e152801d11c600f42ca84f7074e16bc83681a10aa6157c09d874707061ea436686c7058e09dc13a82ab03b2010a09dc5af1ee6150c94a8741282e19747b985790b6220648348783098e02b4244864f129a03fe07f89d480870ccc021405586f626143748938808724e45ca8357027500f6152801d00860dec956803d00860a9400e8741118203e45e18219252a164c2bc8825057209642d881290fd2206201ec0a703c616ac152801d031e03ec07e814f00860f441d38093034a03ec07e814f0b1a52641e8803d04a614bc1f8852900aa02b41db85990af216c486484c6876f12bc2538991162d015607d837b04a645540a8805521b1078e02182a5003a0dec95682a5003a0f440d3857926b6078c25383b7094627c21dbc2a5003a010c1e8803d014e52642bc818f26b6078c2538597034e16c440c8783098e02b483480fd12960fa4243869d076d131e408949313a90ede1db826d0d42193c4a684de83c7069c2bc808f1795053e29e90590a5e053c014418f9836010a02ac2c900a9023e26388168087197c152801d011e03e42d788e3008605c42bc8747153a165c12c8b130b6220643c1818d031e0504056812703c63a8c2fa80730b89078e2a18547089e0b3c6cd92290d9206e20b8c3830ce61ea436686c7058e19a413a86a10c5206da021c0f9074e1dd41de817102d611d42c181270eda01140218333116e078a2e2ca9d0b8a437a2facea3092a40ca2e2c497092a410431690328b07085c90d408f854a007424180a71296023c294852f034f25b42538956811f16bc152801d0b560e9c836894b26b6069c07d85830af21d1c417800109be088c0474583814e0a9400e85af070619cc3fb87a90d9a1b1c1638669036e160c2e2883107d24d3a2e2c5af014e19cc152801d0fee0e0c3d486cd0d8e0b1c33481b70b06184c38f801108da092c7a68f4f0b8a) (q (ReplayFast.packedGroup 6 0x29dca35891f0282204c49e4107873203a4076c0a705de26c2072c3670732205c40c881f0f061d7ca3583b101ca0eba073c89b147d031e1df899f134e226c4d6401d818e285406380e7003a03a407681071452056c26e812e82b7017c512412f943a128c510410781d215e41268a251442128c0f38a1c81db288c50b931d05a61e02063c0e701da04bc063888b020d04be07680c701ce03a45298579025e292c0db891f0ce602b46cd815b0bbd04be0638a4d263a06dc52540ed81ce03b4435801d14ba22cc083c05f04fd03b6073801d01da017c435857901d2085454e8a5d2932079c1b8894f150e14e41ea40ed81ce007443580e9042a2a6c52e9499263a0dc4097894e81cf039c50a80e7003a06cc07683a9133a0cf408388d3037613742578a1c83770f2c50b4107820e06ce073899d01da0cf4a4c8a2881db039c1cc899d094e0f1c2bc8acd164606ca073c0ed07c603b400e80e681db1b144d040e799f61e3c83480e710d6297499d821481cf039c0dd83bf044626840878a4481cf102407380ed03a2088e3a09499014e246a0e8c00b072e120c05381e710d6095c67d878f20c61e0c3e381d10546088a0e8d35503a1105e53b8539076d095e43583970b3615e4a3e937f1f9a095c24742ef85de26aa073c57901ce0efa204c40907c6129c4ab8579285510261cd857912da09bc9bf43e3894e292a1ebc4ad14910f2e9f78a22876f4d44518411984220df4861916702310eb60c58aa687270cc404a438d83721222021c04313450e163c1891e86df01bc0bc436987424a021b2d35923150cae0a58a9a8437032c33f83852145057e07c83aa80bf03a4005805f293215e410d8a6506f2002c2ca84f701d216bc0af421b8956086c074805f293215e42988581292e4d741cd8817065628a482e93c90e65086e25580e900be52642bc824d14a5057e44c94970436297a02fc00b02be017c52b41338266286a0afc15f188614c450d86e5073630f428d854d092a29ea195c4ab14e9057e07484f702be03e41d581ec82bf13dc0af817083bb0e649d8415189562a82074c0a70cae06ec074800b142e029c512836906ca49340748a1f0aea029c512825d0b0103a61b2815106ca4f5c07481dd06ca4f5c074832b0a62197a1b4c4ab14510d9600583650d96310c32f4323949e12ac5294171949e310c522415180160d9410c80a7179a03e40a88cdf01ad0546926821902a21ccc341836902e214c4193832282e30dbc0b8911286df127c550436991ea28d2156c0f5247601bc09541dd83ba197c1cc82ad27622a62156c49f146e0ab4550432b8cbe17c41be83a107760c54191849f26522a82191d329153103a600e801b142d0396154832280070394001408f86f2023a072c49901d203943f687550a021aac25f4323873213c218ec677013a0ae40659242816f161405b42e3814e29fa16ac58d06450b462c683ca84f30dc413c40dd8afa037214ec00d05390a9e1b382a6858316749a142b9855e4c8a15bc83122850076152801c853b00442a841bb8af206ea13fd2e90db109661b885730296063e2cd818f0b61093e1b781bf064e4cbc15b814105264cda118c327037e0a2c605422f8c8e1a3c3de883a84474f4458141d195ea21ac58741b78f0206d6831905d0bd506be31891aa8353243442e419f8b5a26c20cdc01b03174c743c182d082e31ecc42541258192022c092416786d21f3a09cc2ab0c9904d605581d081e71c4ca4a40ed8af2039e1cb85808183212c42a9063076a066405cd063033606c401a40b786f21e0c83492eb0319023e8c28c3d09a22fe2030cbf921c624bc36f86708093138c0cf403d81f204aa009c5ad0905002e00582a5003a010c2d7803d00261fac3a387eb2522327a01ec04300160a9400e803d04220e0496680a7011e018405b829d10f202e4047804300160a9400e821107024b34053803d016e21e4030829d045e01242cc8a71112a4e1413f40b987020c7407340b7814e287c5128a2909522862047c06100160a9400e8043042200f42d78155014e51ec2a18f7302e1018600582a5003a010c1c08211007a018496680fd014e28949dd8aaa80c343ec1cf838104221c640da404380160a9400e85af00864a440308789196a156c3a34061801603f41df404380160efc152801d0fd603f2005c0430a62002c0a8800b014e010ca138061007a0a9400e8c530182023c29880a7144a093c54a408f8016018462980a7018200f407e8a25152a28ec1d68a7080c3002c0538f730087002c01e80f28017002c02187f70582002c294804301721fdc03085790a7229dc1118a8e80c3010c3fb800b0a62096401e800b0a62023c29c82a5003a0e7c1bd80430fee163429484c101722a3c0308a69053216eca2387c080c315dc45284cd054a018400e408f85aa2892021c00b011e50a402185050a6a088c553408f8016010c01e9431054a00741cf837b0a0a166c29a88b9154e01843b0813880c30de43738d15230a30f43c08034808720c4152801d07061ea433980ed0d8e0b1c33493c5036d002e03085af00161fdc05b8747054a13342cd85790b62205c82e8f55003a023c1d1829926022edc18a80430a7a166c2d8881720c60e6c7e6851b21c6257434186df02ba036c85490e71e92126c550949b14f502de030800b016e15e419582a5003a) (ReplayFast.packedGroup 6 0x6d60018aa48367000c5c041b180062e920d5c00315c106a60018aca834f000c562419b80062a020c7c003160906360018b688317000c531418780062dba0b8c00316e1058600188c682bf000c554415b800629ca0acc003155905560018a8c82a3000c55b414780062c420a2c0030969050e0018b7e825f000c4d9411f80062cea08cc003153d043e0018ae6820f000c5cd40fd873616943ee885d0f1e2fe40cc86df11c903ee07d81fd04062f4a07dcbe503f6348a079c0fb0bf503b61c787728147000c05140e98a7e169c97f40e7855609da072c71b0e3a00b201dc0030075038e00182cc81bb32a411382291c9d027e2ce838f0b0a163c4b1906320ba438c4ae8bf920e61bac28087ed013e1264117406580ca425a060c0791d0902d630683d3000102be2c48876814f14cc8f8401b803606aa047c5a518dd018603085e118464064383904680c31adc4068c23207a1c3480d405f8afa03ca021c46307b210f42189026806f14b489880dc803b4e94391401b8f8e418c8f4400b9706000e005801b0006007402183d1006d010e2cc804306f215e40018891142e0e6c02f80c1011e0cdc1c5405f8006285c2cc8a5d008611a405785ea8087007407480432932000c53240438036000c00e805f0086295c530836b12a6056452a404380860de400e80e9000616642bc8a1714ba06dc0c68811028202b409480db12ba128c0da80af14b2212c2158a5e8087006c00e80e9000615e450b8a6514ae297410d867306d628b40db9231039d00de02f8a60803b007400185ec8057340c076401d8086000e001802b003a00dc07485290cca163400d8579014e1304071885d0f1e018405a84a307a2287205ac01b07a22882053c0e90a52235201bc02b003a4fbc00d80031ee622e402f83d104fe06ea00ec02b003a03a402f857915562a841d6803728d6050482c8154806f006c0db83d1145100ae00e80030056062c2988539077e1a1401b84df09ba1afca3e8e87146500de1d689af261228e2015c0a7030d0076073801d06ce00ac074803706362df43e387c920ba1e0c02f931d023e128c0ac8a6f14d2079c538401d803a00ae0018037016a0d9c2cc871f00360c6c1978b7d214a1f243c180fd090603943398f29034e079ca3e802b1296043a015c4cd08da00ac1f885ef1e4102d62cc80b5000500de09781190af2041c074801b000614a402f86730286254c0f38161070e06dc48f946b015a0504094829d006e1f920a1c5790a5230cc49b82e5080504be083800302ae03a400d85af1ee60adc01b81348233041c00ec003285214c4074801d14fd041e0018107023214c424180a726b6079ca3e810f821e0e1a08cc96d1ee6043c9ad9430820f166405ac53105c650a41df848303ce105c4d34003803602d408380030b3215e41b885b1102e2064834812f02860e5414a8fcd0f761a0c10685d70231050e50c805f07a229c2097c0b501d252642bc810726ba299c18d8358800702d4085859b0036092c2bc837104b2063c2d881470286205c40c80030709041e083801b049602d408585990af20dc42d8881710321e0c48f931d28d6051c0a1800320d203a40af8119a17e28a2083c0b501d2526400d824b016a042c2cc857906e216c440b88190f06247c98e946b028e050c001881f0ebe041c02f895314fe24dc1ac4107a7ea286a001d05d20c60e6c4ae90e320e62fe40d88002818f032c86140b5818e02d42cc85790b62206483490bf0b3215e42d8881720ba26d453a935117b20efc51f40b5818e041c2bc812f0af2006c1d185990b62205c40c905d0f06247c4da80ad016602d451f8a99077e04643e881d9116904be2cc8666820f20542bc85990b62206483480c7217e2a0a063c0c701cf493400d40c78b32039c2bc85b1103e1d7c08380c7076d041e2bc85990b6220643c1946b123e207c3af87c506e2267c4d3838f06b234dc154821f0685039e2cc80e7003503b60c083a304220df48618363019a031414f83e10a3e00a2073c5790b6220643c1891f015a2012072c3bf03c5031e1c783cf27ea28b200ec53903ce29da00dc01b018e293c0538a4b0946291c00e8a4d03ce1374529401d8336007200dc0c7003a006c27b805f01ca26841eb94990645039600e84f7018e05c400d40c7803a006c06380e5094e12b454894991542042c0a883bf0d7e3a1c51b40e5803a006c06380e701ca03b402f81a923922a749ad811e81db031c00e801b01ce039402f80e9054a4f5c1578aa1155628fc8e4935b10ba0f3453a40e5873215e44d6868d2392128c1b880e51f9a21744d4852920d21cc4a4c89b481cf007400d80e70aee0dcc38f82a502ae1afc36b87231d66212c82e91c90655039e00e801b018e4f5c55085e3263a2a9a072c39901d9031e1cc8599003a006c06384a714f60a1c2bc84ad164611f436d8a91146e14a42578141065619dc2018a86818f007400d812f0a0e007400d812f020e16640ad80c700be15e40728bcb028a06cc0738aa0836716641b381b302c32a740f38472828b05842118145154205562518a8e828b032c33b91090aca26948b58161079205546198357028906ce3468558818f007400d812f1886031a0adc01d003604bc2bc8599003a006c0728bcb09d647244ab412f87320a9453d89a70d1a472407485791f9a217425185290f06))))) (q (q (q (ReplayFast.packedGroup 6 0x130429d803f181e05cc56a40b986520ea41c7814b09062e9c1b683af0f8e41740a78ad906da0e3c1d787c70b4a1fd43e48783285a16149e980b8829f06c49508b3f23922e820a5c6e50b3a0ca439a40ab8316052c0da407b843a4dda017c2ff00f646d4017814f23460bfc03d90f90c6a18cc08980ab0b5614742aa85ab0b720552055c177027a14742d38154805f053c17f807b04761de4055802f0ac2158c2d385ab270e2f148c490eb21d2463458083310666000c00f85d1073e0dec841836325060994a1d943307ca035a055c2ff00f6053c11d813d02ee071c17f807b027a05dc0a784c10ef2174411d90cb2346070458082530dde02ac1fd41c787a2024a0a7d1ef2346053c22d81c705fe06265bd8762829f468c17f807b267a4c8411d817b211206242ec881b0bca4a8422a80030d42053c9c441c7a3460bfc20e85d9022506f60ad812f059a1b9c1ca81190b421ce442e9069212e063a0ddc6b7264d06de1cf87a283671b9c0db4193807604ba0c7c18d02b200ec05194990336056c0c58193051a0a1c10d81e3213a091c35b81bd031d064e05194990336056c0c583172121064637381b2831f0a9c3da8764831b05640c3c003025d03d62d580f5258104ee3a280f682270e5c09d83ad1c3903de1cf805b065502562ea94c080b702544278095073e1f8c94a8095033a016c18080a30b121d1407b931b022616fc4af820681ef016c1808095252a0e7c3f1874501ee06748bf81130b7e18ac10386f308a6175491e4095812a4a540c54095829a087c02d86df17f2217483490970129053602d839f04060d04091cbcd21de332a053c32703150256001815880b70254001805b02b102560539295073e4ccc04a80a314ca2aac0a687e30e8a0ae451f85bf0c962a840df855d031e127454783ff1f39029e2d383190145025694a8095014e093207bc39f05ca1d1435183490b7e1a942fe82730a8222bc32040a7814645fc2c2837925420c5407b8a1714c21b94980885d10be41a43ad87250c9e0c1c0538a5881ef161495083150d7e03dc84b884b20ba41cc34187450d461a942df864f0c7214a40dd40f7a2fe0264512405b812a080c2c292950746048c06d818d01ee0f0496f83470146062c10f821b030e0ae435f90bf037e016c18988511f4e057c0ec826d0f6e181412786a5026a19020c6c0db012a080c94a83a306ae09941898187830e062a07bc0950772048c177824d074603dc17f82f504e60d8c34c856b01a6399c05140f7812a0ee409182ef074603dc13981d905f2034c072863f0d4219bc05140f7849a048c07b83a304da1a64189829f02e30b440514123812a0e8c13c8171024606349f34123812a093413c82ed05e605c42c283790246028c094812b015a032423a8091098a03fc09f819302821adc767819082474a5404a8123049a09e417682f303b205c41d183b905220e441dc81230d321a6c094812b038e02b402081e1012203941f586110d6e4694410429185da16141bc83a3025204ac05680c908ea02440c184c507ca36ec09f814103221e2c42b894d10421cc432786b710fa064c308879f0d4109e694a83a305fe09c460082750692048c956869b2251080e07c827904320eac434411382264a3c101931f03ca0b1213cc3a301f248ec17f8cca849b093494a871f014609e42c4864b0b7e4c6c2ae818f0a8909e638f82e2849b4a5438f80950dae055c18a83a307721d14126882110a21edc0c581b504f2052c19c81bf18ce31a4149911f0435071e0c282ef01ad06760e39177008a04b20c7c0ff0a821b5c148418d89ea171a0b8c095252a4cac07b82ec812b45541bf809502e21d140ac4171812a1d141e391550692175c1d18347061a4aac06d8171030f057484b884b20c6067410f4171812a1d141e3915506924aac06d83a3068e0c340ae85d706fe42ac175929502e2069c0c7819d0f1e1e548348863104225348898bf926021c04126864f031a061c24583c90192264a1e3c3c701290f2606e8e54878f45541be929507460d1c185826d02461a6c1748eeb24723b8a176c3a305d9087610e80b30ef50efe238885b244a07421dbc62721790b2e1c78399023d080e1658fb683ef07dc6d98e9503d23a220fbc1f71b5a07ac6d541f7840607da1d6c397084e388a1cbc13b0872109470f413b887a10ec09d4393889248721c5c555242d0e1e33e889e870b0b6414c833286e745fc00283f8869f0d3c807437191ee517422d43678a6e488a1aec557247d0d662ab922681df162407792fe84ff30fc13f434382ba0ca43fa433d9096215483183b518de3e84a3a42c185824b9219bc3790b0a1afc00e432f8b162c52195c8bf07250c8e026812c85832024160431b8b4e0c663a2864a860f399c2af86dc85df060c07b803108ea028a172c74525590906018888f06ba0d2c04d864f0482277a0ddc7170e4103ae0d480eb03750b8e36b824d1ed10b4e0cd812f064a0b3601d818a839306e40e442ab8c02181c35342a9a866462a152c0cb0cee121a151c451008e0fe214ac431052902c61d186f1060d000e00180b0853b000c3ac42958006241212cc0031aed095e0018318849b000c5b6422f80064ee2111c00310e5087e0018a268437000c51e421580062bea0f1c00314a1074600184b8839f000c25b41bb80062cda0dbc00316ed) (ReplayFast.packedGroup 6 0x4742177cf1309f23c4208ec8eb021d00ce08e80328517186c0e7c493039d04561d18211278103ce17782e501460454147828b146219dc471843701e50bbe147819a85d70a2c1478a3085c70bac17184fd0a063a6a171c7711cc9045607b8333022a0b8a175ce9d1d4213ec73442e5851e0a1452242e3823a03dc6e04115822a4ff42908e70859f03dc79182391b810b360008bdb0e0e1c147a542c5821618da160c2211ce5033e10b8211019d0aee35986f284c7091c0e38dfc839f073c13142b98b4e2c820e7d141039d0ace00683f8855f3cd40e38f4a854f48744e8812a85233cf4126822105223d72151c5250546402c2819016854713ec1a74297855e028a0a1cc1900ce08f486940eb81d6050a14ac53f012636fa149c20b0e2900de01b92b68523497c7a4428d89aa0f72143c24d042a3cca13cc5870b9509c67f88fc703ca3e62136cfbf1fda07947ca41d1883a07420e7c41d039d099620e840684c71074202401b886a006a129c43300350216042801a849f10c400d424d885e006a123c43b003508ee299801a847310a400d4229884e006a112c4250035088620f801a843b10fc00d4219887a006a10ac4390035082e31d801a803b15f400e4207885e0efa019c033052905361c782c081e703cc4234003a5ce000a06bc0d70299080e30082a2829316740a4403586f200d20fac5850441078614482831455071e216801a83830a241418214807f00fc3a340b5816a307a0dec4a5003506ee2e0837280ff18d403f85a721bd01be037933d109205e20dbc7e504e906c60088019012102a605481288327115c273801a831318d431480b882df311400d4155803e006408440438086117400d414f9e4e3c8c73882231e19053600181928283181c897412387fe006a015c6770055041e083841482271b944d841079d0a4f1486f40fd982603f472882271cbd03f611282291f3503e601781bc81ef0ca41908a6681af0e0c39f83c4817f116c089801a812f0aac1fc403d80fa3a12017d2a101f20e9c5e683d102ba025c10c814d031e02fc07b803d0a86337c49c85d901ae00bc19585670d261a6c13181cb09b61dfc1bc8297036903de07c812b017e0c549508097029a063c1e880f9001608641d3906d0aba2f343a58cdf0bb2035c75483e50a5206ec64e40bf812e05341d383bb069206da04bc3d101f22f3405f8939012d02fe07c83ab0145025e0958bcd00de0f449508003012210743a3822f059e437c04b816f0666002c8b1409787a22f3407c810b074e092c04b8cdf042e09c409182ff20423a64808861f056502ee1f68d2f01731164011c4210035007635e801c8037008c00d8a76813f12547a2402382aa027c2c389150045027e0aa8023295a16a405180b925fd008e50e802314b2027c98e8a8902aa45fc54580a3293230fc5474023943a02ec0118a8f1512220495a92f714d102ee0aa8743188e1a040c44023943a008c6238881017e0552011c09f02aa02ec0a09081004602fe3a18a8e8047008c0aa40bb831228740aa906b0d9e03f454740b98a8a4d6c28c80bf14d1027e0aa80a302fa05543a28a1d0f02418c04f8a1d13520984543409f81ee2a1c88b8a4680f75264051403f800606f2011d29f0311006e05d801b01720e3c01f8023139e280c2d0866d0e71008e00d8023146500fe03d803f0176006c1c7858516462c5c559826120c61a2203dc03f0dbe02ec00d80b9071e05541d489cf140627042d0888313ba16142c7809f0442418c82e848314d22574871873b0b4e036c24c815d0d0642a43f690e7097500fe05c807b140602e400d89cf113600fc4ee407b8176006c0118b1704722bdc01fc3a702aa16a405c83a9034a1b9c3728a6902e6120a011c7f90175006e03d803f0036053c5b281b115b616941b58bd11682008c08341b18036053c0d88b9d041600fa0d8c07b0036053c5b2803f11c60dac5a0898b0f8e41748e48ba2829f053c534858506da02e41c7815507520c7c43a8801163a50b486a859d0d6e0504241906b173d053e05c838f02aa0ea40a78381053206c43e387c920ba1e0c83492e5102242044a68821090602b40a0864f0d6e1f7416c946f014506c61d9803e829f0db401f838f051e053c1d841778cee1a9a0a7c0b9071e05541d487c70f92417483492e51042120c3ee8b628177006c547407b80364f54547403f817226a200dc36b02aa1cfc96781770362162c05c838f075200fc1c1880b065e433c36381f500f6168400d8a0113822814230802310d615ec05d8a6913ba120c1a180b08037006c2508ad48037168405c838f00462f448f4801b20c62bdc3e3814e80f702e41c78a03162e2e5c1469092807f05549678177036202e41c7807b007e07045b0403f81720e3c19293f5124e1e5c01f87c683832b045af8cbd13cd05de0d881550b164b3c39f8281263602e41d4848302ee310c5608b610036279a01fc03f140106c615d8154817302e40d881550e7e028c5458281188629620d8c0b90d02055205cca8f06da06c405c83a9143a4d6c53494cf21aa2a1a0d8c0b9151e0554051838f01fa2a240138d29051228ca0bbcb0d15fe310c58c414f820e0ec41478289139d041e19483530f8e041c8798a68820f29a40698211100e287201fc107021641741d4854b0afe2e6498686df0dca1b9c2418a690b4e)) (q (ReplayFast.packedGroup 6 0x29e0068ec880f700ec0c6403fa53602ca00ac07b007604bc09280a7002a058415683a1117e038c34e836902d605c200ac03f014e005401d812f024a038c29e8369183605ac28b853702ca031a01fc125045e00fc0ac40ab82ca519a053c03b025e049407180f5015605841b48c1b02d603c412880a68157152400ac03b025e04940b082ad01c60da460d816b01e200a40b28169002a0a1c15b8f4b1e661e6c017c2211e7d00560178169007604bc0b0812501c6306c07882ad06d205ac014816504a2115c096841b002a00041468190805f05a4092803b025e058403d80e306d205ac1d088bf183602ac01782ad03b6061c16494332252462c34e8645014505a601d812f02c2049403d80e3183603c4156836902d600a429780a282cb011c1914161815604941994159807604bc01782cb024a063c35286a70d06193c4a68361109606cc9be40b3a1b6334405f40ab80f60b7c01d81870165029e0cb80a280f700ec0978297007604bc01780a700f6049412b832d037e0cea053c03b025e0674092802f055a076c053833117e500ee01d818b0156087c08c8125031e05265de815a815702ac0ac8161007609fc0c540ab8146042ca4c80d705a6066c05581490906079c19a827c82bf181c358415d848e071c6ec81e51bd5025e026809682af055c123821517c5055e1198bde817b054405e81aa829b0df410890fb073e0ac487b41499886062a092d35b024a08bc0cd893102bd04969ad800a81e716741c790552619025639f815700050196051853f0a820254967873f0502019451d8a6106be2a8a04ac0a301e614fc0f6810d0016150404a8aa314fe2894555857f0b4a0cf495a4095814614fc07981ed021a02540658677063a09c429540958a8214fc00584ef01464ea406d81250256114c3728001012a072c894806323ea0ba2086c3a509d20eac45680f102d209440cb40f38a7e14a42a0800b090601940f6810d0b520e940d2815d05ea052453e8aa70dca03cc99f4149829a0594541406581461cfc1408064821b002c24184ef0dca052453e8aa7021a26ba0a4c00b090613bc1cd92e510ba217c4329069218a1d7c0a48a83076626d20a4c6e5097a23ec2be814914f5019605185410a52019439f81578ce60d74033844d0d4d019627b800b02ae29f4553806514bd055e27b800b097a055c52b8a83127a0d6a0abc08705422992055c12f00760b4c0558157066a3ab2161c0c1076e46aa157c07901710a4e35e8a22850b161c2a084e509c2138ca2c41bf831606fc10d427d825e024c0428dc084e3162490042558c86095430e868e84d7144420942639b8608e47984261849e372a12fc26d044209c212ec6a5018202e212cc497092639d208fc5d1023e005c8784245870a0cd2119c2191af907760ee8e0d0472086480891b32039074e0e98dc3049a37220e9c21903a508c6118824f049a382a107c20f1b8108c67048219200d083e1278f2083bb3834127900883a7093c79a41c187ca150407741b5883647bc18541818dee08fc00041639c66411411c925f206d051e961920d251642a209bcecd1b7207a47694135826a088411c8e1a826b38841279024823f174c1f7846a822f086481f401b9e7a3d5400d8dd081f33cf41108f48816302c408440e18c4e252206fc2631fd6093c70040d1850e0aba063c0c71e6a08847a040c7849a08a479840b3845e4a6203dc1c1023e09f40a340379f1a0d4a015d1c910ca1d7c68f401d88ce14aa005c0a32932002c3a28117018e00741cd80370d0a1b9401589b504c21e3c3ca878310c61cf434194b3147e0dd45ea8aa7037a04dc2a086608057028ca4c80370d0a1b9400e80c700161d140be930110c61e5403d8c4702f60984015407b8146526401b8685003a4c044318795018e30fc13089a2806f007406380a3001604ec03d8037149e28ec107827d01a100de051807b02765264372803714a628fc107827d114d00de37287450b7e14a442783152602217442f90690eb61c5431c92e10d4d007606380a32932002c3a2817d144a28a4372801d133a04ec2df803704ba288c9d88541142e048c1538c470dee40e200ec0a32932002c0be8a2906f2289406387450166285c6238a19003a06f44708a22816716141bc86e501461afc9d89097067e212c428885310aa41743ad87a7076a1f4434186a30d4a52cc327863914261c440598232818f028ca4c800b0e8a05f454e8a211542213c2df83150a521b9485993011536217c2a0875b052501ee33b8745019645ac325402b8dee449476e400b8056056c005821b00f605641bb815f02322f6400e8861036a1eac06381e30d1a097a063c15b02be2f64431879510be43143dc80a301f2087c0bd825902c6482c0c580df1cc604bc09a812304761422015d2950316002c03d81590436046435f90af2392078c02d812f0166208442888530f6e1e9c118400b8146002c0ac859118c1002e08c815f001600ac0ad805b03c60e6494a93b1031500ae05180cb06fa0e545ec885d10c241a43d5894d0c9e031c12281e3041a1a340e9826a80170df408c815f014604bc17c8181074200ac1dd9295001619dc471876f03c608340708285058500ae0af818b02320be4015833702b500ae051802b03ba078a17cc12f118a087a01bc379003a241c01b42f5936a05944d742f3868a) (q (ReplayFast.packedGroup 6 0x912008c227014606340c58011069615b404d84d70c9e04b4576948b019602ec271809d00160912008c0110146062c113823301a20484036857105aa059434e80c681a3062c06980a3044a04b41a682270316065a008c2270316034c0518225002206c42b880d1032d089e0c5818d054d077e095812900e6077a0e8c1610465065e131822104a9037619980f701b9029e0538221049a3fc2055c1fd04bd027611280ab07e2139427084e30316034c2b883ed08fe032c16b809b125231646888d4b1982027415a822715f902ae1f8822509c2062c9cf813b01a611fc0c2852b025a0ab4048409d87520cd40c6818b013a02ac0b282a701bb0a44110824d201902ae0c6818b01560244153806d029d02ae119818f0316034c118812d09c2325423f401f801e005c00f8091032d027606983a9066a203c0e880ab02ca2d74764860109c208cc04e8641031e1a7434d86291e1a2d7440783a9066a098406e847f194e089c660426187520cd46168283036206dc51541d187520cd440781d1091a3c841108f2283a305bc0e8818d04c10a5624380a2852705941fc4291a00e08a4802428d829205ac2ff4285840a07e46ec426180ca04ac92d806501560984110826284c302ac1318255849e3712124c2490442093c6ff42499bfa08e47f44243848608e46e5424384923d0a07ec24301fa267a124c2610492095487382851fa607bc7fe4285850a497c3cd800d034e519a142d0e7049209548148fc12972180c0f48f9684ab092470a91b31c55092610c8e1504920854712424984aa0634937863921ce092212ac25509c638c40bf94d484ab105420985d1056508960c78232823b08541238e2c814340d410c8e20805f0284112921d005e04740508225243a00bc79f82291e9508ee19a867d066500be12a802f014230440f38047249608941428275047622f4527423b847602840178047249630441428275044a4454749865514950a1e0b0815a850b04840ad869d038d095634d815a844b02840178191034e076c0d640a1814204aa0a2c145048e089471041459c5208e481940d18306131423f40b794fe28945558aa318de02dc3c740a1805e056c0b2812d01424214068819d050a02fc764846d0d360a1c0a282391e7d05160858e011c4a389c70e86430c36124c0a287ef106609543478def0496133a143c02f025a03441428247044a3712068c171025e49d2017c0d101c200ba142c15503220a9a13fcf371e62126c739423382b606ac0c58157854e0a447a48239045237447ae91cd1e16304478f81e523963bd431194b3250904f64228a36823f19cc18483da815315bc287813d00de14dc1b740a79fda08a47f440a5814a02a47ba405180a2029c3cd405184fa182c06984c1032205c40ab856f023e0fdc028800d046509f688683f3035a0fd42e885c3017d09e60978487090a1a742af815083a3445430a812a827300b4163813882bb074491291c481bf037c0ae8ddc84e318040dd423382e208cc0ab800f0bb506160978185213d04967e281ef1c3503c64e480f0805f04940178f32802b09c400a4277a1a200520e0c1c100290436086801484cb0a1400a406580ca005204ac0950029050e0a1801484af0a5400a423384f20052117c2b9002901fe03f801481d303a400a422d86360052037c06f0029019e0338014826304c400a413b8276005210fd31b0029086e183801484270d9c00a40ef81de00520ddc1bb002908361c5801483eb0d6400a41e798620052057c0af002905f60be801483c717ec00a41dba5fe0052002c0050029071e62b8014837f192c00a41b387be00520d5d29f002906a69118014834f45fc00a419da2c200520cdd0d3002906462d38014831f16cc00a418d8a7600520c5c5410029061e29f801482e3161c00a416b8e7e00520b4c5a9002905863a2801482b716fc00a41598b7a00520aac5b9002905462db8014829b16d400a41498b160052097c5890029049611281c71e61047611282151e8104661c980c1818204aa079c6e501e5043e31390e705b609d2076cc25002903ae175899f0512269a05ec0150b4e18cc31a8526816701cc742408f890605ec37b82a280f724fc00a405b8f42099201dc071107d005602d80b3031e005403d81a9021e4a9442e878320d2425c0d38811015a023c8b3814d00b6063c03d80150352043c952803b10b9023e3c18811002a054407580bc807741a44a6864f002a20841498783102202b401d812f025204b40aa806d05a228340d5407b80b6063c03d818b0292046203dc05b0166063c1bc80a300f6086c075885d0f1e023c839895d125e0e7c34180db04ee0834076864f129a212c173815a81db00ec09783890d4103ae2c2878320d220444a680ad0c9e121c682822d18323b82047c5a510ba1e3c4ae92a3002a03aa03dc05b031e028c059837b007604bc00a93bb0425016e00a803b00f6087c097805b03c621ac08c407b83360ea4117807b06da00ec0c38747071e005407683af01b61f1c831808f023a1a0c351864f06c103b603d803b025e04a4056822f01d903c60218c191f05038e703821904723ffc92f8ff48167066c071803b025e046400a821f014602cc435809d2482032c45881e281c700ec097807b023200543278585129a168419e8875035102ce03d80150336087c0ad81f50435) (ReplayFast.packedGroup 6 0x1a6c0ac40298082024422981da803309d41d1827306ae085c84c85e68013002400c80290886111c13c40298012006401c83e7009618d4014404b825e00b4232838c805300e40c18029161500e600c80090052121c74b8b0b033611240fa4009805200642368053001201cc22284492722148408581db01d2018c03f815d04da07ac0fe8faa801300e400c800900a6012c0149179027a0cd406b80590a5200440c391ef09063e0c175899f0512017e4fe8a830d7a1b9402f405980720024029804b0032010c1f384810d420b1c47b80f08073014c00c812f0186032402c804307ca0f9c23c803901c5016600c800900a600a48bc8333066a0a640088441030e03ec8f785c90192030c097812b0232078c03c91ab035e097408486a10bce063c23d80588013014c00c811302c218b407f8008809f04bc02740538032110c313812f009e111c22185fd0119012e00c80530096189c33584470119012e065804b00e64e42046c6f503b5012e02980290032010c0c3804a80a7060c0148019088604bc06680c508820f9c23c8039009747bc5854039832243e420680e5099100a60148019023a060c01c88848053006408e80af00a61744205840f1b4a00a4327823d0136066c2b284670096010c022808d250609449e781e7053604fc17082fb02f5012e31a8449110900a66d2848700ce070c025811108ce07340e58029057a08d409f82fb01320cca029c019025e047405780f3005a182424386f502aa061c8d590df0892014c095948880a70714029833481e704bc079411d825e189c2218603005a03ce232904d047a066a06fc1f5028502be00c80af0892061c8f78eaa815f076c0fa807f1d56050c0398445015e459204bc02d0faa072a029c16102ed00668738053003253a4442401980a60064873809701e605fca64811d0162024c40e83330476037c1d2810504de07da058c50d299205fc0c890e710820ccc19a823b26b60d540c281df05b601e4058411d8032014c116809681e700bc049801900a6010a06fc3a30475025e873921d25864a2c005805d005e120c04b944301e613f4129821d1c31014e31386410c060064070879b0c4e0b6c931848d24be439c06f801124aa462c0bf8c3b006a0a340de9145045a0afc6168333077a075c1374019a366060c873812f003200bc4a0819908f204b200cc18321ce250400c864f08ee181c0d2809b034e014c5ae81cb24de1ebc3358011045e18c409b928b023a1a120d3d0e703063e0c089914b01d5006635090e703063aac4a0862d0032174c30785c91f060aac0b08333066a1a5403ac78901d500668a4800d003248340c890e7030625041fc807527462c820d2c60709a506660c180110a8a49bc2e4926c826f51a409b8ff6830701cc0c04031830600c423a824081f703ec0f98ee104121cda0c0c445062104f66ef8ee103fe08047014137842a0864700411f85de0002079d443026e13f47168fd503d23e8a01ac03502d203cc0ac812f014500d607980a3025e087c051812f027a03cc0c080351536047c0ac41819442028c09e852901e62a7485984bd1542219c1408a5c827b056c079c16b1542069c0b58035034e03cc41b800081e705a40d38181074a06940cc836d0606074498980f31886217482e8a5d22ba04f20e8ca9d034f069c0b58aa0834f06641c7836d034e50b495b81d1062a237c4258a4b26b624020d3c1a7153507461b6838f285a4adc46f8bfb26b628820ccc16114f500d654e8a21006a2a820c6c191093901460218051017d05c6671818b21090596051806503b5052e7218f27040e3c8203ec07f21be01f41894139837204e201ac58506f2167c372839b187e42cc9808c3d10ba218c3c189190f2a00d40cc4097a886025c10e8136823b091c08e821509fa36e2089c1610d4904061b280d70551038e096812b19c601e408340a1814208e410c8f4081ab386c10c902a81330e840bd40979b6e36d41298db880eb1194233802d082200a200ac01528320fd200ad41922b2040497c801480bb00442a2404d813247e4008812d009a0fe42ea84cb24ea04ac069807500ba11fc0c78096815702ac12f824d04523e4a04cd4c9018d008ea4c8c6101a90046008818d0316026401180010093021408940238092062c0088093031a473c0bf80228133062c00880930092370c0c6818b032e093492f8dc8809300440c68049118202640c580490022024c0c688c102c2038c8e792c30141038e042814b134d01260c6800b009102866e482291b890126008818b00920cd4494809303b901260c580110126012419980f703b90126051804909ca138c14c80a105b205dc60c40a18022062c049834501c60276050809d047238ba071c18d031610640bf928b0cf9027611480a08093063400884e509c6062c04986010c8248f4314804921ea3b2404e826501c502760b88333048a100441c816902b101260c586010c82188c00880932966027402480e39252077204ec18b0c02190431194b318320044271862909ca024c0c68335158e50ec13989c901c500460c5818d044e004405182250252032c069809d069a07440958041036201bc10980910466031c05d81ed0d36473c46681e10265034677d82211df902ee78882211e1d027600881290146032c119834b0ada026c0a1864f15da522c271809d02c2)))) (q (q (ReplayFast.packedGroup 6 0x4b401c807900ae37141458dcd0d2e003c0134039806204ac081812c80430024032815b02d6008400f8033001204ac0968dbf06e208f49d68dbc8043056c019869d007200842ee800501450086106802d0012527c66c912900ee008409840398066056c34e8009011600b401c949f19b244a40af944f0ed208dc9664039805a00242ee85d12866001435888dd0e05007e019803f010604b4019801f0072010a020c033007f002434e806502b500e624080a2806700fc00f80390066371c0fd8ee90066007c09681f50146032c0a1403f808200ce0048089003e07d401f8033001200d424b84950052007c0ad8f450d363d040228129007207d405180cb028607f40314033808a007c01880331ce90116022801f01b600c435080030d06394a022c00908a2048414a4039803e07d400480391e2a0114228803a808b007c78980418256036c00f815b03ea00c400480a302ca05ac0b0800301d2399c2c993a9016d00e600f80090c7200e409580bf00f2028c07481068073007c0fa8009011200e4788803f830200ee03380a28073007c018810b053a00ce01a8bc1000500c6051801f03cd00be0be80a2805b0024014c0e90145007e0328008801f05c405f40098052007c016802f00361a6c0188121006a003c00488ee806300a4017801b0d3a007c14a402f805a007c0cb402d81c200a600f802f00ba028c014801b02c2031ca7480b08053074c00fc0a300a60a4c2ea80048037056c00d844f08a6007c0908e4d1eba3cf40858206803f007c73f84950069007e00d84491e91006e00d801f00e6452424686a4803f03e400d801f02ae06440d581bf0359007e049801b8036007c0148219049a386c31c809d0062151428a8e3721e2466c01640318356104a014c01f0036086431c809d0c62034c5f88e37049a386c014802d8dfa38d2014c5d10bba138c9ac86d30a8a0fcc0a4827708ee49b200fc0290036028c0978031003e00b4710401f805238bc051803107fa007a018c5dd000900a60148031026a093c87381251fdd00c600d823900623fd40f784b11f9100c6051812f0c4e00b613581588053093c06a809d005210647eb89d125864834752904902c6125c12d823f028e054a014c09d035649bc7d290e70051006e0a2801b005a00c410a82471c5d00c60a2801b005a045c714402da4be06440d58151025e4432014c1e91fad009e03682ae803b046c103400f858239d2004c3fd018e1a6c01a822104fd000e0018287143628a40048a23010e00bc05180e914490026017866501450016007812f02aa002400e800f000a02fc013815b0c4a00bc01a81911182048c00080491b89009e05f91b10325001600e800f001202fc31e81930c02012c23c8139005a06e41f4807b004e04bc002815b0de61a6c0b5864d012e50fc1ab8351069200a4122803101b208ea018c0bf23e63352014cc2d1d0600fa013c287001f0194007801d00120282007c02700ba08b4013801d0012003c34d8623003f46c409a400f804e007c8d886250c520044a33800d001e467ca3b805d0322040401a8029003a00240188941185a0ccc19a8245037a50ec563840104e6132c0b9856905e2049c15f849501f9007e013805d032200d4014801d0012092401981890372090c0e1801f06660c048d18526806709240198239049e07bc7de40338066376c0f28dec8067124c1108e16803f05bc00f828503f208846ed4029803a0024008802724de065a013c44d004d007e0fd820500663e2a00ec12f003a007c0499089005247dc002806f0351007e097801d033a05a4014800902fa007c0d8805d26b603d40488475008e121c01c80dc803f05f4097819d021a114c2278cd106660a9442080f32506513c2e882fc803b007c02080450112013c014812f012a00ec2908109003a0704900844f07ce19dca2786d322521be4381403b803e0104022804f0052002409480cb00ca115406f84810d4200ec89440458052007c020804f23ee01c4844836f006a00240268047089e1bbc03091fb22963064022404d803e01040278009009901c624194990d09018613782e2809f0164013401d803a066a020c05d00c1007e0978191003e0552013c63d0c7e013a00fc07100b206440148009025e00442298093006a009c9428159003e1a6c29580410a42492c05d827f01a208840f28ee680e301fc00881870012031c937831100e244a203fc19103b501860178092808b34ec24a88ee8053011403f808d00c200a4227809880530184022808d063a306403f8029005e0f9c16383330d4206e40ec912880c30114046831d1832011c014884100e2024422783e507ce03fc163816b0d421b4c0dc863300c1026602381b1005e024492587e50022466c179819524de0912003c00716ba420c60c408d808a011c04986ef0f5a0f9c163827480ff04ec049816101fd01160228009005201360328454808b00a404981b1005e013402e804500e211d40cd8565017a0722022c093005e01740c88529001200a402680a7036202ac0228091036e1a0c03f81432646159429386df216a2f8401a831504161c542d092b080ff024c09d811501b900a6014805988a2080c0498053802200ba014c029058e014c13a87db0c520e8c0734053825e1484243819b0abe00e634e8158805304bc2fe86f5090e1484014807104ea) (ReplayFast.packedGroup 5 0xccc07b808e800f001c01780090146079c003400980120b94032800100ba021412b40098002269c4d0836b050600ac01a400780020414004801b000e052448b839d033e008c68c40078002002400d8007020a000402e8161002200746d48d1908a6196c0bb822a803b00040cf8c470a9d006e004822d014500260008009020a09bc7374009800250bc01a813304de394c346828f1341001e00381db0145001e05180010012056c0b08035020a001c34d800f285e1a740b586f522d6016405682c51302269c2c287e6801300040ad8035020a001c34d800f0d3a028c0ed86f500b246cc12c82051b99001e051800102b605840828035000e002433b89c9001f39bc24b8f1880131a84003c5130009000e0008a23138e021c4df40018006001c0208f570002011c7a040018012001c01680008013001c001802d003e04ac6e68dc917da011c6e240078006007c019869700723722001c0330c72000c0048039000d0026096800f0171001e012800300420024045801d0fca006c013804703fa3b9c003826903e23bf2013c009003a006c04580210fca00940fe8eef000e09a40f88f04803b0094001803504b23d141118e7a8037000c31c8025024201140238f37003a3922001c02d0036000a000c2670001006e05980c0800700b48f780250012000c222886c800700b48f7802510da0006010802d23de09d40d7800101b600c4004801b08920484077813b006a05ac00182c30b464ffc07b803703450096010802d003e00240858dbf0112009413391ef08963a147878f15004e09d2012c01f1b7e006c0198305003e36fc00d80330d323c4430b80251d7a01a4004810b039e3c62013c12100950096004801f1b7e022c044801b1926008401680330c9e026c018810b02f605e41d1829f004a3b84013818b031e05340a080a91e1e0294236815c804f00c4016817b05ba3c44010824b00123c4c0138f0d05fe0c0c77b811f00d6188402d81d4804f007c6df803300361c3c18240218066009c00d869d0012009c010802d0062042c01f8049088a010c1e1804d1e463afc034828a809b0024013803f0092113c222803509261942024c0270216010c02481211e1e3c54025c2071c81012601380090042022400d802d0062042c02181210786052c02491ef21c20c3c0b080f68093009c0218121007e0114023c493006901167228f41003a3cc2021c03f0086096401a40438012009c0108089005a112487082cc807f00cc0138039005a042c78c8f57007e3cdc1038e49024239ec11181f11e8a47bc782403f8012009c010803300723cac2278c3480731a6400d4027803e00cc004810b0256)) (q (ReplayFast.packedGroup 4 0xcd4004801d042219dc3b78209194500660008023001a028c0748483066a0ccc18a816b000e2f246df8bc70f1200644cf82890a52004402f40238002028c003833307460cd401182110cee1dbc1208c91278251fa011c00d00ca006200dd1ef0035006600080a3001a03a424180050bba0cd41998299000e0e8c00481f503b635040a1801900fa02d48df80be8033002419983012251002600680090886111c0ad81f50d3a00ea004c00d00ca000400b800d0c7e00d4003815b0d36006400d8b2d283244fc0c981bb019e23f41d180088037096404f8e7a8033056c34e81c70145005e006806503ce028a00ac15b00ca0036000800d0126001c00a80bf00a206340ed4015800200340ad820d0126001c34d810f032646c4312862901da00540b481b303b609f200ac001000e0064004400d8002024c003805d001a00540118197014250648d8869302e90056000800d00ba024c9ad8333059d003602e8191000e145c415800100ba145c0bf90e70022024c0038015002e003403c801b05da03dc75591b3041d0056000879b05ee00540e94023814209c40cb40218002001c1d191ef0042068401e827b036900868f7800707460e1c8b68631057500260008008803f00044cf8167134d007600080ea803701740038333066a264c04081d68013) (q (ReplayFast.packedGroup 3 0x526436b800502da002a004c39f0655000e00081610022056a000c015001a00a40008003002e002400681ed0042019405f40018002000c00b800921122cb4007836f0026008400c8929029d004e000800f0025006600080070746491c5f0938110461abc02a400f80520032001c001002e003401a8007014603a400c8b2d0006006c13a4003800200d400b800d014603a400c8b2d001e008c2418335066605ac34186990166086c00180050e36007424a8e52803b00040038c9b00e9003e737800f092a02cc78840198002008c00680a301d2120c19a8333062a001c00c8c9319221e2400f40198032028c00383330746) (ReplayFast.packedGroup 0 0x81610006002400340038002058462380030146)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31608 : (runProg 6 (evenMask 217) (s31608,get4 s31608 0) p31608).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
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
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h20 h40 h60 h63 h64 h76 h78 h80 h88 h103 h104 h120 h124 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s31608 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3715,(R (R Z7686 u64 64) u88 88),(R u1 Z3 1)⟩,⟨(R u20 Z1004 20),Z4859,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1786,Z6052,Z1786,Z1786⟩,⟨(R u113 Z2551 113),(R Z6822 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z139,(R (R Z4054 u12 12) u76 76),Z139,Z139⟩,⟨Z1204,(R (R Z5007 u12 12) u76 76),Z1204,Z1204⟩,⟨Z1969,Z6270,Z1969,Z1969⟩,⟨Z2785,Z7082,Z2785,Z2785⟩⟩,⟨⟨(R Z348 u103 103),Z4346,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1395,Z5434,Z1395,Z1395⟩,⟨Z2205,Z6432,Z2205,Z2205⟩,⟨(R u60 Z3056 60),(R (R Z7417 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4642 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1531 93),Z5688,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2337 45),Z6644,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3451,(R Z7505 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3765,(R Z7732 u64 64),(R u65 Z29 65)⟩,⟨Z1099,(R (R (R Z4929 u12 12) u76 76) u103 103),Z1099,Z1099⟩,⟨Z1821,(R Z6100 u64 64),Z1821,Z1821⟩,⟨(R u49 Z2591 49),(R Z6855 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4079 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1293 93),(R (R (R Z5034 u12 12) u76 76) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u40 Z2034 40),(R (R Z6324 u16 16) u80 80),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),Z7156,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z380,Z4422,Z380,Z380⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5476,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2238,(R Z6470 u88 88),Z2238,Z2238⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7434 u16 16) u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4737 u12 12) u76 76),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1582 93),(R Z5762 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6700 u64 64),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3505,Z7552,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R Z7829 u64 64),(R u65 Z62 65)⟩,⟨(R Z1143 u88 88),(R (R Z4966 u12 12) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1846,Z6154,Z1846,Z1846⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R (R Z6934 u16 16) u80 80) u88 88),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z276,(R (R Z4097 u12 12) u76 76),Z276,Z276⟩,⟨Z1342,Z5237,Z1342,Z1342⟩,⟨(R u109 Z2110 109),Z6358,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z2962 60),(R (R Z7298 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z459,(R Z4524 u103 103),Z459,Z459⟩,⟨(R u29 Z1477 29),Z5549,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2279,Z6510,Z2279,Z2279⟩,⟨(R u120 Z3305 120),(R (R Z7455 u16 16) u80 80),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z908,Z4774,Z908,Z908⟩,⟨(R (R Z1656 u80 80) u88 88),Z5956,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z6782 u16 16) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3595,Z7592,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3884,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1172,(R (R Z4985 u12 12) u76 76),Z1172,Z1172⟩,⟨(R u45 Z1873 45),Z6212,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2760 u56 56),Z7028,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z310,Z4219,Z310,Z310⟩,⟨Z1363,Z5280,Z1363,Z1363⟩,⟨Z2164,Z6396,Z2164,Z2164⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z530,Z4595,Z530,Z530⟩,⟨(R u93 Z1498 93),(R Z5609 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2320 109),Z6554,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3351,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R Z986 u84 84),(R Z4818 u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1736,Z6004,Z1736,Z1736⟩,⟨(R u113 Z2514 113),Z6801,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3644,(R Z7637 u88 88),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3722,(R Z7696 u64 64),(R u1 Z12 1)⟩,⟨(R u20 Z1008 20),Z4869,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1791,Z6060,Z1791,Z1791⟩,⟨(R u113 Z2555 113),Z6829,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z174,(R (R Z4062 u12 12) u76 76),Z174,Z174⟩,⟨(R u20 Z1212 20),(R (R Z5014 u12 12) u76 76),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R Z1974 u104 104),(R (R Z6294 u16 16) u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 Z2804 63),Z7089,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R Z352 u103 103),Z4364,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1407,Z5445,Z1407,Z1407⟩,⟨Z2214,Z6442,Z2214,Z2214⟩,⟨(R u60 Z3066 60),(R (R Z7421 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4651,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1554 29),(R Z5709 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2357 109),Z6660,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3456,(R (R Z7511 u64 64) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3810,Z7754,(R u65 Z34 65)⟩,⟨Z1111,(R (R Z4935 u12 12) u76 76),Z1111,Z1111⟩,⟨(R u40 Z1825 40),Z6114,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2605 113),(R Z6868 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4084 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1310,(R (R Z5042 u12 12) u76 76),Z1310,Z1310⟩,⟨(R u40 Z2041 40),(R (R Z6332 u16 16) u80 80),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u49 Z2895 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4446,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z5483 u103 103),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2242,(R Z6478 u88 88),Z2242,Z2242⟩,⟨Z3205,(R (R Z7439 u16 16) u80 80),Z3205,Z3205⟩⟩,⟨⟨Z776,(R (R Z4741 u12 12) u76 76),Z776,Z776⟩,⟨Z1606,(R Z5789 u103 103),Z1606,Z1606⟩,⟨(R u109 Z2412 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3536,(R Z7567 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R Z7842 u64 64),(R u65 Z66 65)⟩,⟨(R Z1147 u88 88),(R (R Z4970 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1853,(R Z6168 u64 64),Z1853,Z1853⟩,⟨(R u113 Z2708 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z286,(R (R Z4102 u12 12) u76 76),Z286,Z286⟩,⟨Z1348,(R Z5250 u103 103),Z1348,Z1348⟩,⟨(R u109 Z2122 109),Z6366,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2982,Z7310,Z2982,Z2982⟩⟩,⟨⟨(R u14 Z477 14),Z4547,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1486 93),(R Z5559 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6520,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3318,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z931 u84 84),Z4799,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5972 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2494 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3615,(R Z7604 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3975 u12 12) u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1191,(R (R Z4992 u12 12) u76 76),Z1191,Z1191⟩,⟨(R u109 Z1917 109),Z6224,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2768,Z7066,Z2768,Z2768⟩⟩,⟨⟨Z318,Z4227,Z318,Z318⟩,⟨Z1380,(R Z5290 u103 103),Z1380,Z1380⟩,⟨Z2182,(R Z6404 u88 88),Z2182,Z2182⟩,⟨(R u60 Z3009 60),(R (R Z7404 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z550,Z4604,Z550,Z550⟩,⟨(R u29 Z1502 29),Z5620,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2324 109),(R Z6568 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3373,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u20 Z992 20),(R Z4830 u103 103),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1751,Z6014,Z1751,Z1751⟩,⟨(R u113 Z2518 113),Z6807,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3651,(R Z7643 u88 88),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R Z7704 u64 64),(R u65 Z21 65)⟩,⟨(R u93 Z1070 93),Z4887,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1811,Z6078,Z1811,Z1811⟩,⟨Z2574,Z6841,Z2574,Z2574⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4069 u12 12) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1225 u56 56),(R (R (R Z5021 u12 12) u76 76) u103 103),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u40 Z1981 40),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u120 Z2817 120),(R Z7095 u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z359,Z4382,Z359,Z359⟩,⟨Z1411,Z5459,Z1411,Z1411⟩,⟨Z2220,(R Z6450 u88 88),Z2220,Z2220⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R (R Z7425 u16 16) u80 80) u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4668,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1564 29),(R Z5727 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2363 109),Z6668,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3463,(R Z7521 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3817,Z7778,(R u1 Z38 1)⟩,⟨Z1119,(R (R Z4955 u12 12) u76 76),Z1119,Z1119⟩,⟨(R u40 Z1831 40),(R Z6124 u88 88),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2615 113),Z6875,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u14 Z256 14),(R (R Z4088 u12 12) u76 76),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1322,Z5211,Z1322,Z1322⟩,⟨(R (R u40 Z2051 40) u56 56),(R (R Z6342 u16 16) u80 80),(R (R u40 Z2051 40) u56 56),(R (R u40 Z2051 40) u56 56)⟩,⟨(R u113 Z2933 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4490,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z5501,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u60 Z2248 60),(R Z6488 u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3209,(R (R Z7444 u16 16) u80 80),Z3209,Z3209⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4745 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5817 u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6741,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3553,(R Z7572 u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1152,(R (R Z4974 u12 12) u76 76),Z1152,Z1152⟩,⟨Z1860,Z6182,Z1860,Z1860⟩,⟨Z2742,Z6950,Z2742,Z2742⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4114 u12 12) u76 76),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1354,Z5262,Z1354,Z1354⟩,⟨Z2150,Z6378,Z2150,Z2150⟩,⟨Z2992,Z7318,Z2992,Z2992⟩⟩,⟨⟨Z505,Z4556,Z505,Z505⟩,⟨(R u93 Z1490 93),Z5567,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z6530 u64 64),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3323,(R (R Z7471 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z936,Z4804,Z936,Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5980,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2506 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3620,(R Z7617 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4006,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1195 u88 88),(R (R Z4996 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u40 Z1937 40),Z6244,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u120 Z2773 120),(R (R Z7071 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z328,Z4314,Z328,Z328⟩,⟨Z1385,Z5301,Z1385,Z1385⟩,⟨Z2186,Z6412,Z2186,Z2186⟩,⟨Z3045,(R (R Z7408 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z556,(R Z4621 u103 103),Z556,Z556⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5645,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2329,Z6584,Z2329,Z2329⟩,⟨Z3385,Z7494,Z3385,Z3385⟩⟩,⟨⟨(R u20 Z996 20),Z4839,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1756,(R Z6026 u64 64),Z1756,Z1756⟩,⟨(R u49 Z2525 49),Z6812,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3690,(R Z7654 u88 88),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,Z7720,(R u65 Z25 65)⟩,⟨(R u93 Z1083 93),(R (R Z4925 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1815,Z6086,Z1815,Z1815⟩,⟨(R u49 Z2586 49),Z6846,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4074 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1281 93),(R (R Z5027 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1993,(R (R Z6312 u16 16) u80 80),Z1993,Z1993⟩,⟨(R u120 Z2868 120),(R Z7127 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4392 u103 103),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u20 Z1415 20),Z5467,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2225,(R Z6458 u88 88),Z2225,Z2225⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4688,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5754,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6688 u64 64),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3495,Z7533,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R Z7796 u64 64),(R u1 Z42 1)⟩,⟨Z1138,(R (R Z4959 u12 12) u76 76),Z1138,Z1138⟩,⟨(R u40 Z1835 40),Z6132,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2628,(R (R Z6886 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u14 Z265 14),(R (R Z4093 u12 12) u76 76),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1330,Z5220,Z1330,Z1330⟩,⟨(R (R u40 Z2056 40) u56 56),Z6350,(R (R u40 Z2056 40) u56 56),(R (R u40 Z2056 40) u56 56)⟩,⟨(R u60 Z2947 60),(R (R Z7237 u64 64) u88 88),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4518,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1469 29),(R Z5534 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 Z2259 60),Z6496,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7450 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4770,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1645,Z5841,Z1645,Z1645⟩,⟨(R (R Z2483 u80 80) u104 104),Z6773,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3575,Z7582,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3880,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1164,(R (R Z4981 u12 12) u76 76),Z1164,Z1164⟩,⟨(R Z1867 u104 104),Z6190,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2755 u56 56),(R Z6980 u88 88),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z299 u78 78),Z4210,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1358,Z5271,Z1358,Z1358⟩,⟨Z2156,Z6386,Z2156,Z2156⟩,⟨(R Z2996 u124 124),Z7346,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z510 u78 78),Z4583,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1494 93),Z5596,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2316 109),Z6546,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3331,(R (R Z7476 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z980,Z4814,Z980,Z980⟩,⟨Z1723,Z5990,Z1723,Z1723⟩,⟨(R u113 Z2510 113),Z6796,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3637,(R Z7631 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4027,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1199 u88 88),(R (R Z5003 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1957,Z6254,Z1957,Z1957⟩,⟨Z2777,(R (R Z7076 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨Z334,Z4336,Z334,Z334⟩,⟨Z1391,(R Z5423 u103 103),Z1391,Z1391⟩,⟨Z2197,Z6424,Z2197,Z2197⟩,⟨(R Z3049 u124 124),(R (R Z7412 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4626 u103 103),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5664 u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6596,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3418,Z7498,Z3418,Z3418⟩⟩,⟨⟨(R u20 Z1000 20),Z4850,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1762,(R (R Z6042 u16 16) u80 80),Z1762,Z1762⟩,⟨(R u49 Z2530 49),(R Z6817 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3706,(R Z7669 u88 88),Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,(R (R Z7687 u64 64) u88 88),(R u1 Z4 1)⟩,⟨(R u20 Z1005 20),(R Z4860 u103 103),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1787,(R Z6054 u88 88),Z1787,Z1787⟩,⟨(R u113 Z2552 113),(R Z6823 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z141,(R (R Z4055 u12 12) u76 76),Z141,Z141⟩,⟨(R u20 Z1206 20),(R (R Z5010 u12 12) u76 76),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R Z1971 u104 104),Z6278,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2787,(R Z7083 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R Z349 u103 103),Z4350,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1396,(R Z5435 u103 103),Z1396,Z1396⟩,⟨Z2209,Z6434,Z2209,Z2209⟩,⟨(R u60 Z3060 60),(R (R Z7418 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4643 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1533 93),Z5693,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6648,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3452,(R Z7506 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3767,Z7739,(R u65 Z30 65)⟩,⟨Z1105,(R (R Z4930 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1822,Z6106,Z1822,Z1822⟩,⟨(R u113 Z2602 113),Z6863,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4080 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1299 93),(R (R Z5036 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u40 Z2035 40),(R (R Z6326 u16 16) u80 80),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R Z7157 u64 64),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4426,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u20 Z1424 20),Z5479,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2239,(R Z6472 u88 88),Z2239,Z2239⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7435 u16 16) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4738 u12 12) u76 76),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1590 93),(R Z5766 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2397 45),Z6704,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3506,Z7555,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,Z7830,(R u65 Z63 65)⟩,⟨(R Z1144 u88 88),(R (R Z4967 u12 12) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1847,Z6156,Z1847,Z1847⟩,⟨(R u49 Z2682 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z277,(R (R Z4099 u12 12) u76 76),Z277,Z277⟩,⟨Z1344,(R Z5239 u103 103),Z1344,Z1344⟩,⟨(R u109 Z2115 109),Z6360,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2965,(R (R Z7300 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨(R u14 Z465 14),Z4527,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5551 u103 103),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6512,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3306,(R (R Z7456 u16 16) u80 80),Z3306,Z3306⟩⟩,⟨⟨Z926,(R Z4776 u103 103),Z926,Z926⟩,⟨(R (R Z1657 u80 80) u88 88),Z5960,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2490 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3596,Z7595,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3885,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1174,(R (R Z4986 u12 12) u76 76),Z1174,Z1174⟩,⟨Z1894,Z6216,Z1894,Z1894⟩,⟨(R u120 Z2762 120),Z7054,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z314,Z4220,Z314,Z314⟩,⟨Z1370,(R Z5285 u103 103),Z1370,Z1370⟩,⟨Z2176,(R Z6398 u64 64),Z2176,Z2176⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7400 u16 16) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z531,Z4596,Z531,Z531⟩,⟨(R u93 Z1499 93),Z5610,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2321 109),Z6556,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3352,(R (R Z7484 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z988,Z4824,Z988,Z988⟩,⟨Z1737,Z6006,Z1737,Z1737⟩,⟨(R u113 Z2515 113),Z6803,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3645,(R Z7638 u88 88),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,Z7698,(R u1 Z18 1)⟩,⟨(R u20 Z1009 20),(R Z4876 u103 103),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1799,Z6062,Z1799,Z1799⟩,⟨(R u113 Z2556 113),Z6833,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z180,(R (R Z4065 u12 12) u76 76),Z180,Z180⟩,⟨(R u20 Z1213 20),(R (R Z5015 u12 12) u76 76),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1975,(R (R Z6296 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u63 Z2805 63),Z7091,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z353,Z4370,Z353,Z353⟩,⟨Z1408,Z5449,Z1408,Z1408⟩,⟨Z2215,Z6444,Z2215,Z2215⟩,⟨(R u60 Z3067 60),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4656,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1555 29),(R Z5717 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2358 109),Z6662,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3458,Z7512,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z35,Z3811,(R Z7758 u64 64),Z35⟩,⟨Z1113,(R (R Z4952 u12 12) u76 76),Z1113,Z1113⟩,⟨Z1828,Z6118,Z1828,Z1828⟩,⟨(R u113 Z2612 113),Z6869,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z244,(R (R Z4085 u12 12) u76 76),Z244,Z244⟩,⟨Z1311,(R (R Z5045 u12 12) u76 76),Z1311,Z1311⟩,⟨(R u40 Z2043 40),(R (R Z6334 u16 16) u80 80),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u49 Z2907 49),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4450,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1440,(R Z5486 u103 103),Z1440,Z1440⟩,⟨Z2243,(R Z6480 u88 88),Z2243,Z2243⟩,⟨Z3206,(R (R Z7440 u16 16) u80 80),Z3206,Z3206⟩⟩,⟨⟨Z830,(R (R Z4742 u12 12) u76 76),Z830,Z830⟩,⟨(R Z1627 u16 16),(R Z5790 u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2421 109),Z6734,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3540,(R Z7568 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R Z7851 u64 64),(R u65 Z67 65)⟩,⟨Z1148,(R (R (R Z4971 u12 12) u76 76) u103 103),Z1148,Z1148⟩,⟨Z1854,Z6170,Z1854,Z1854⟩,⟨(R u113 Z2713 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z289,(R (R Z4103 u12 12) u76 76),Z289,Z289⟩,⟨Z1349,Z5253,Z1349,Z1349⟩,⟨Z2133,Z6368,Z2133,Z2133⟩,⟨Z2989,Z7311,Z2989,Z2989⟩⟩,⟨⟨(R u14 Z478 14),Z4548,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1487 93),(R Z5560 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2297 45),Z6522,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3319,(R (R Z7468 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z932 u84 84),Z4800,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5974,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2495 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3616,Z7612,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3976 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1192,(R (R Z4993 u12 12) u76 76),Z1192,Z1192⟩,⟨(R Z1920 u103 103),(R (R Z6234 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2770,(R (R Z7068 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z320,Z4231,Z320,Z320⟩,⟨Z1382,Z5292,Z1382,Z1382⟩,⟨Z2183,Z6406,Z2183,Z2183⟩,⟨(R u63 Z3016 63),(R (R Z7405 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z551,Z4614,Z551,Z551⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5625 u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2325 109),Z6576,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3375,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u20 Z993 20),Z4831,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1752,Z6016,Z1752,Z1752⟩,⟨(R u113 Z2519 113),Z6808,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3665,(R Z7645 u88 88),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,Z7712,(R u65 Z22 65)⟩,⟨(R u93 Z1076 93),(R (R Z4922 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1812 u103 103),Z6080,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2575,Z6842,Z2575,Z2575⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4070 u12 12) u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1254,(R (R Z5022 u12 12) u76 76),Z1254,Z1254⟩,⟨(R u40 Z1983 40),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u120 Z2820 120),Z7100,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u40 Z360 40),Z4386,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1412,Z5462,Z1412,Z1412⟩,⟨Z2222,(R Z6452 u88 88),Z2222,Z2222⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R (R Z7427 u16 16) u80 80) u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z724,Z4676,Z724,Z724⟩,⟨(R u29 Z1565 29),(R Z5730 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2382,(R Z6672 u64 64),Z2382,Z2382⟩,⟨Z3464,Z7522,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3818,(R Z7781 u64 64),(R u1 Z39 1)⟩,⟨Z1120,(R (R Z4956 u12 12) u76 76),Z1120,Z1120⟩,⟨Z1832,Z6126,Z1832,Z1832⟩,⟨(R u113 Z2616 113),(R Z6880 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u14 Z261 14),(R (R (R Z4089 u12 12) u76 76) u103 103),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1323,Z5212,Z1323,Z1323⟩,⟨(R (R u40 Z2053 40) u56 56),(R (R Z6344 u16 16) u80 80),(R (R u40 Z2053 40) u56 56),(R (R u40 Z2053 40) u56 56)⟩,⟨(R u113 Z2934 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4492,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5524 u103 103),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u60 Z2250 60),(R (R Z6490 u64 64) u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u63 Z3229 63),(R (R Z7446 u16 16) u80 80),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4746 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5821 u103 103),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨Z2467,Z6742,Z2467,Z2467⟩,⟨Z3560,(R Z7575 u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1154,(R (R Z4977 u12 12) u76 76),Z1154,Z1154⟩,⟨Z1864,Z6184,Z1864,Z1864⟩,⟨Z2743,(R Z6959 u88 88),Z2743,Z2743⟩⟩,⟨⟨Z296,(R (R Z4115 u12 12) u76 76),Z296,Z296⟩,⟨Z1355,Z5263,Z1355,Z1355⟩,⟨Z2151,Z6380,Z2151,Z2151⟩,⟨(R Z2993 u124 124),Z7326,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4560 u103 103),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1491 93),Z5579,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2313 109),Z6534,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3326,(R (R Z7472 u16 16) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u20 Z941 20),Z4806,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5984 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2507 113),Z6793,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3632,Z7618,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4016,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1196 u88 88),(R (R Z4997 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u40 Z1940 40),(R Z6246 u88 88),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u120 Z2774 120),(R (R Z7072 u16 16) u80 80),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z329,Z4318,Z329,Z329⟩,⟨Z1388,Z5305,Z1388,Z1388⟩,⟨Z2187,Z6414,Z2187,Z2187⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7409 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z557,(R Z4622 u103 103),Z557,Z557⟩,⟨(R u29 Z1507 29),(R Z5655 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2330 45),Z6586,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3390,Z7495,Z3390,Z3390⟩⟩,⟨⟨(R u20 Z997 20),(R Z4841 u103 103),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1759,(R Z6028 u64 64),Z1759,Z1759⟩,⟨(R u49 Z2527 49),Z6813,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3691,(R Z7655 u88 88),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,Z7721,(R u65 Z26 65)⟩,⟨Z1091,(R (R Z4926 u12 12) u76 76),Z1091,Z1091⟩,⟨(R Z1817 u103 103),Z6088,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2587 49),(R Z6847 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4075 u12 12) u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1286 93),(R (R (R Z5029 u12 12) u76 76) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1996,(R (R Z6314 u16 16) u80 80),Z1996,Z1996⟩,⟨(R u120 Z2871 120),Z7138,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u40 Z369 40),Z4395,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨(R u60 Z1417 60),(R Z5473 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2235,(R Z6460 u88 88),Z2235,Z2235⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4702,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5756,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u45 Z2386 45),Z6690,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3496,Z7534,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3824,Z7820,(R u1 Z43 1)⟩,⟨Z1139,(R (R Z4960 u12 12) u76 76),Z1139,Z1139⟩,⟨(R u40 Z1836 40),Z6136,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u60 (R u20 Z2648 20) 60),(R Z6920 u88 88),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z266,(R (R Z4094 u12 12) u76 76),Z266,Z266⟩,⟨Z1333,Z5224,Z1333,Z1333⟩,⟨Z2083,Z6352,Z2083,Z2083⟩,⟨Z2952,(R (R Z7293 u16 16) u80 80),Z2952,Z2952⟩⟩,⟨⟨(R u65 Z446 65),Z4519,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1470 29),Z5537,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2269,Z6498,Z2269,Z2269⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7451 u16 16) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4771,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5845,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2484 u80 80),(R (R Z6779 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3589,(R Z7587 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3881,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1167,(R (R Z4982 u12 12) u76 76),Z1167,Z1167⟩,⟨(R Z1869 u104 104),Z6192,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2756 u56 56),(R (R Z6981 u64 64) u88 88),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z300,Z4211,Z300,Z300⟩,⟨Z1359,Z5275,Z1359,Z1359⟩,⟨Z2157,Z6388,Z2157,Z2157⟩,⟨Z2997,Z7351,Z2997,Z2997⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4584,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1495 93),(R Z5600 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2317 109),Z6548,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3333,(R (R Z7477 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R Z983 u84 84),Z4815,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1733,Z5992,Z1733,Z1733⟩,⟨(R u113 Z2511 113),Z6797,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3639,(R Z7632 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4028,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1200,(R (R (R Z5004 u12 12) u76 76) u103 103),Z1200,Z1200⟩,⟨Z1960,Z6256,Z1960,Z1960⟩,⟨Z2778,(R (R Z7078 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z340,(R Z4338 u103 103),Z340,Z340⟩,⟨Z1392,Z5426,Z1392,Z1392⟩,⟨Z2198,Z6426,Z2198,Z2198⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7413 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4627 u103 103),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1527 93),Z5666,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2334 45),(R Z6600 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3422,(R Z7500 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u20 Z1001 20),(R Z4851 u103 103),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1763,Z6046,Z1763,Z1763⟩,⟨(R u49 Z2532 49),(R Z6818 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3707,(R (R Z7672 u64 64) u88 88),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3718,Z7688,(R u1 Z6 1)⟩,⟨(R u20 Z1006 20),Z4861,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1788,(R Z6056 u88 88),Z1788,Z1788⟩,⟨(R u113 Z2553 113),(R Z6826 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u20 Z160 20),(R (R Z4056 u12 12) u76 76),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z1207 20),(R (R Z5012 u12 12) u76 76),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R Z1972 u104 104),Z6280,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z2801 63),Z7085,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R Z350 u103 103),Z4352,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1400,Z5438,Z1400,Z1400⟩,⟨Z2210,Z6436,Z2210,Z2210⟩,⟨(R u60 Z3061 60),(R (R Z7419 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4644 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1535 93),Z5696,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6656,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3454,(R Z7509 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3769,(R Z7740 u64 64),(R u65 Z31 65)⟩,⟨Z1107,(R (R Z4931 u12 12) u76 76),Z1107,Z1107⟩,⟨(R u40 Z1823 40),Z6108,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2603 113),Z6864,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4081 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1307,(R (R Z5037 u12 12) u76 76),Z1307,Z1307⟩,⟨(R u40 Z2037 40),(R (R Z6328 u16 16) u80 80),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R Z7162 u64 64),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4434,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u60 Z1426 60),(R Z5481 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2240,(R Z6474 u88 88),Z2240,Z2240⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7437 u16 16) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4739 u12 12) u76 76),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1591 93),Z5774,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6708 u64 64),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3527,(R Z7556 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R Z7839 u64 64),(R u65 Z64 65)⟩,⟨(R Z1145 u88 88),(R (R Z4968 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1848,Z6160,Z1848,Z1848⟩,⟨(R u49 Z2687 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z283,(R (R Z4100 u12 12) u76 76),Z283,Z283⟩,⟨Z1345,Z5242,Z1345,Z1345⟩,⟨(R u109 Z2116 109),Z6362,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2978,(R (R Z7305 u16 16) u80 80),Z2978,Z2978⟩⟩,⟨⟨(R u14 Z466 14),Z4531,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1484 93),Z5552,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6516,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R u120 Z3310 120),(R (R Z7457 u16 16) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z927,Z4777,Z927,Z927⟩,⟨(R (R Z1658 u80 80) u88 88),Z5962,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2491 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3613,(R Z7596 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3886,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1186,(R (R Z4989 u12 12) u76 76),Z1186,Z1186⟩,⟨(R u109 Z1905 109),Z6218,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2763 120),Z7059,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z315,(R Z4223 u103 103),Z315,Z315⟩,⟨Z1374,(R Z5286 u103 103),Z1374,Z1374⟩,⟨Z2177,(R Z6400 u64 64),Z2177,Z2177⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7401 u16 16) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R Z533 u12 12),Z4600,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1500,Z5615,Z1500,Z1500⟩,⟨(R u109 Z2322 109),Z6560,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3353,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u20 Z990 20),Z4827,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1749,Z6008,Z1749,Z1749⟩,⟨(R u113 Z2516 113),(R Z6805 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3647,(R Z7639 u88 88),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,Z7699,(R u65 Z19 65)⟩,⟨Z1042,(R Z4877 u103 103),Z1042,Z1042⟩,⟨Z1800,Z6064,Z1800,Z1800⟩,⟨(R u113 Z2557 113),(R Z6838 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4066 u12 12) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1215,(R (R Z5016 u12 12) u76 76),Z1215,Z1215⟩,⟨(R Z1976 u104 104),(R (R Z6298 u16 16) u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 Z2807 63),Z7092,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z356,Z4374,Z356,Z356⟩,⟨Z1409,Z5454,Z1409,Z1409⟩,⟨Z2217,(R Z6446 u64 64),Z2217,Z2217⟩,⟨(R u60 Z3068 60),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4666,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1556 29),(R Z5725 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2360 109),Z6664,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3460,Z7516,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3813,Z7760,(R u1 Z36 1)⟩,⟨Z1114,(R (R Z4953 u12 12) u76 76),Z1114,Z1114⟩,⟨(R u40 Z1829 40),Z6120,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2613 113),Z6872,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z247,(R (R Z4086 u12 12) u76 76),Z247,Z247⟩,⟨Z1316,(R (R Z5049 u12 12) u76 76),Z1316,Z1316⟩,⟨(R u40 Z2045 40),(R (R Z6336 u16 16) u80 80),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u49 Z2908 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4462,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5494,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u60 Z2245 60),(R Z6484 u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3207,(R (R Z7442 u16 16) u80 80),Z3207,Z3207⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4743 u12 12) u76 76) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1628 u64 64),(R Z5794 u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6735,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3542,(R Z7569 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1149,(R (R Z4972 u12 12) u76 76),Z1149,Z1149⟩,⟨Z1858,(R (R Z6174 u16 16) u80 80),Z1858,Z1858⟩,⟨Z2731,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z292,(R (R Z4104 u12 12) u76 76),Z292,Z292⟩,⟨Z1352,(R Z5260 u103 103),Z1352,Z1352⟩,⟨Z2136,Z6374,Z2136,Z2136⟩,⟨Z2990,Z7314,Z2990,Z2990⟩⟩,⟨⟨(R Z483 u12 12),Z4553,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1488 93),(R Z5561 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2298 45),Z6524,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3320,(R (R Z7469 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R Z933 u84 84),Z4802,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5976,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2498 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3618,Z7614,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3992,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1193,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1193,Z1193⟩,⟨Z1924,Z6238,Z1924,Z1924⟩,⟨(R u120 Z2771 120),(R (R Z7069 u16 16) u80 80),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z323,Z4247,Z323,Z323⟩,⟨Z1383,Z5293,Z1383,Z1383⟩,⟨Z2184,Z6408,Z2184,Z2184⟩,⟨(R u63 Z3018 63),(R (R Z7406 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z554,Z4615,Z554,Z554⟩,⟨(R u29 Z1504 29),Z5633,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2326 109),Z6578,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3382,(R Z7489 u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u20 Z994 20),Z4836,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1753,Z6020,Z1753,Z1753⟩,⟨(R u113 Z2521 113),Z6809,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3668,(R Z7646 u88 88),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,Z7715,(R u65 Z23 65)⟩,⟨(R u93 Z1077 93),(R (R Z4923 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1813 u103 103),Z6082,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2576 49),Z6843,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4072 u12 12) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u29 Z1255 29),(R (R Z5023 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u40 Z1984 40),(R (R Z6306 u16 16) u80 80),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7101,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u40 Z363 40),Z4388,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1413,Z5464,Z1413,Z1413⟩,⟨Z2223,(R Z6454 u88 88),Z2223,Z2223⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R (R Z7428 u16 16) u80 80) u88 88),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4686,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5745,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u45 Z2383 45),Z6676,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3465,Z7525,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3820,(R Z7786 u64 64),(R u1 Z40 1)⟩,⟨Z1127,(R (R Z4957 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1833,Z6128,Z1833,Z1833⟩,⟨(R u113 Z2617 113),(R Z6882 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u14 Z262 14),(R (R (R Z4091 u12 12) u76 76) u103 103),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1327,(R Z5214 u103 103),Z1327,Z1327⟩,⟨(R (R u40 Z2054 40) u56 56),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R u40 Z2054 40) u56 56),(R (R u40 Z2054 40) u56 56)⟩,⟨Z2942,(R (R Z7200 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u1 Z421 1),Z4506,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z5526,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u60 Z2254 60),(R (R Z6492 u64 64) u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7447 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4749 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5826 u103 103),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨Z2473,Z6769,Z2473,Z2473⟩,⟨Z3564,(R Z7576 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z87,Z3878,Z87,Z87⟩,⟨Z1155,(R (R Z4979 u12 12) u76 76),Z1155,Z1155⟩,⟨(R Z1865 u104 104),(R Z6186 u88 88),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2752,(R Z6971 u88 88),Z2752,Z2752⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4116 u12 12) u76 76),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1356,Z5268,Z1356,Z1356⟩,⟨Z2152,Z6382,Z2152,Z2152⟩,⟨(R Z2994 u124 124),(R (R Z7342 u64 64) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4563,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1492 93),(R Z5590 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2314 109),Z6536,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3327,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z962,Z4811,Z962,Z962⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5986,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2508 113),(R Z6794 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3633,Z7621,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4023,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1197 u88 88),(R (R Z5000 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1943,(R Z6248 u88 88),Z1943,Z1943⟩,⟨(R u120 Z2775 120),(R (R Z7073 u16 16) u80 80),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z331,Z4322,Z331,Z331⟩,⟨Z1389,Z5420,Z1389,Z1389⟩,⟨Z2188,Z6416,Z2188,Z2188⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z558,(R Z4623 u103 103),Z558,Z558⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5657,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2331 45),Z6588,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3395,Z7496,Z3395,Z3395⟩⟩,⟨⟨(R u20 Z998 20),Z4847,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1760,Z6030,Z1760,Z1760⟩,⟨(R u49 Z2528 49),Z6815,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3694,(R (R Z7659 u64 64) u88 88),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R Z7722 u64 64),(R u65 Z27 65)⟩,⟨Z1095,(R (R Z4927 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1818,Z6092,Z1818,Z1818⟩,⟨(R u49 Z2588 49),Z6849,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4077 u12 12) u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u93 Z1287 93),(R (R (R Z5030 u12 12) u76 76) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u40 Z2031 40),(R (R Z6316 u16 16) u80 80),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u120 Z2877 120),Z7143,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u40 Z372 40),Z4414,(R u40 Z372 40),(R u40 Z372 40)⟩,⟨(R u20 Z1418 20),Z5474,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2236,(R Z6466 u88 88),Z2236,Z2236⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z750 u13 13),(R (R Z4734 u12 12) u76 76),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1580 93),Z5759,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6692,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3498,Z7537,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3825,Z7821,(R u1 Z44 1)⟩,⟨Z1140,(R (R Z4961 u12 12) u76 76),Z1140,Z1140⟩,⟨(R u40 Z1837 40),Z6146,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u120 Z2660 120),(R (R Z6932 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4095 u12 12) u76 76),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1335,(R Z5227 u103 103),Z1335,Z1335⟩,⟨(R u45 Z2084 45),(R Z6354 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z2958 60),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4520,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1473 29),(R Z5543 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2270,Z6500,Z2270,Z2270⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z883,Z4772,Z883,Z883⟩,⟨(R Z1654 u88 88),Z5855,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6780 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3591,Z7588,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3882,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1169,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1169,Z1169⟩,⟨(R Z1870 u104 104),Z6198,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2757 u56 56),Z6987,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z308,Z4215,Z308,Z308⟩,⟨Z1360,(R Z5277 u103 103),Z1360,Z1360⟩,⟨Z2159,Z6392,Z2159,Z2159⟩,⟨(R Z2998 u124 124),(R Z7397 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z512,(R Z4590 u103 103),Z512,Z512⟩,⟨(R u93 Z1496 93),Z5603,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2318 109),Z6550,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3337,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R Z984 u84 84),Z4816,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1734,Z5996,Z1734,Z1734⟩,⟨(R u113 Z2512 113),Z6799,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3641,(R Z7633 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4042,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z1202 20),(R (R Z5005 u12 12) u76 76),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1967,Z6258,Z1967,Z1967⟩,⟨Z2779,(R (R Z7080 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z343,(R Z4340 u103 103),Z343,Z343⟩,⟨Z1393,Z5432,Z1393,Z1393⟩,⟨Z2199,Z6428,Z2199,Z2199⟩,⟨(R u60 Z3054 60),(R (R Z7414 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4628 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1528 93),(R Z5681 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2335 45),Z6630,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3424,(R Z7501 u88 88),Z3424,Z3424⟩⟩,⟨⟨(R u20 Z1002 20),Z4852,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1765,Z6048,Z1765,Z1765⟩,⟨(R u113 Z2549 113),(R Z6819 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3708,(R Z7673 u88 88),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3719,Z7691,(R u1 Z8 1)⟩,⟨(R u20 Z1007 20),(R Z4868 u103 103),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1789,Z6058,Z1789,Z1789⟩,⟨(R u113 Z2554 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z163 u12 12),(R (R Z4061 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1209,(R (R (R Z5013 u12 12) u76 76) u103 103),Z1209,Z1209⟩,⟨(R Z1973 u104 104),Z6282,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u63 Z2802 63),Z7086,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z351 u103 103),Z4362,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1406,Z5441,Z1406,Z1406⟩,⟨Z2212,Z6440,Z2212,Z2212⟩,⟨(R u60 Z3062 60),(R (R Z7420 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u14 Z688 14),Z4650,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1553,Z5700,Z1553,Z1553⟩,⟨(R u109 Z2356 109),Z6658,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3455,(R Z7510 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3773,Z7748,(R u65 Z32 65)⟩,⟨Z1108,(R (R Z4932 u12 12) u76 76),Z1108,Z1108⟩,⟨(R u40 Z1824 40),(R (R Z6110 u16 16) u80 80),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2604 113),Z6865,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4083 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1309,(R (R Z5040 u12 12) u76 76),Z1309,Z1309⟩,⟨(R u40 Z2039 40),(R (R Z6330 u16 16) u80 80),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),(R Z7172 u64 64),(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4442,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z5482 u103 103),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2241,(R Z6476 u88 88),Z2241,Z2241⟩,⟨(R Z3183 u61 61),(R (R Z7438 u16 16) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4740 u12 12) u76 76),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1593 93),Z5777,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2409 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3531,(R Z7565 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,Z7840,(R u65 Z65 65)⟩,⟨Z1146,(R (R Z4969 u12 12) u76 76),Z1146,Z1146⟩,⟨Z1852,Z6164,Z1852,Z1852⟩,⟨(R u49 Z2693 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z285,(R (R Z4101 u12 12) u76 76),Z285,Z285⟩,⟨Z1347,Z5247,Z1347,Z1347⟩,⟨(R u109 Z2121 109),Z6364,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2979,Z7307,Z2979,Z2979⟩⟩,⟨⟨(R u14 Z476 14),Z4546,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1485 93),Z5554,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6518,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7459 u16 16) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z930 u84 84),Z4782,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5970 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2492 49),(R (R Z6786 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3614,Z7599,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3923,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1187,(R (R Z4991 u12 12) u76 76),Z1187,Z1187⟩,⟨(R u109 Z1906 109),Z6222,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2764 120),Z7061,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z317,(R Z4224 u103 103),Z317,Z317⟩,⟨Z1376,(R Z5287 u103 103),Z1376,Z1376⟩,⟨Z2178,(R Z6402 u88 88),Z2178,Z2178⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7402 u16 16) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z536 u12 12),Z4602,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1501 29),(R Z5617 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2323 109),Z6564,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3359,(R (R Z7486 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u20 Z991 20),Z4828,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1750,Z6012,Z1750,Z1750⟩,⟨(R u113 Z2517 113),(R Z6806 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3649,(R (R Z7642 u64 64) u88 88),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,Z7703,(R u65 Z20 65)⟩,⟨(R u29 Z1044 29),(R Z4881 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1801,Z6066,Z1801,Z1801⟩,⟨(R u113 Z2558 113),Z6839,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4068 u12 12) u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u20 Z1218 20),(R (R Z5019 u12 12) u76 76),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u40 Z1978 40),(R (R Z6300 u16 16) u80 80),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z2810 u56 56),Z7093,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u40 Z357 40),Z4378,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1410,(R Z5456 u103 103),Z1410,Z1410⟩,⟨Z2219,(R Z6448 u64 64),Z2219,Z2219⟩,⟨(R u60 Z3072 60),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4667,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5726 u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2361 109),Z6666,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3462,Z7517,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3816,Z7776,(R u1 Z37 1)⟩,⟨Z1116,(R (R Z4954 u12 12) u76 76),Z1116,Z1116⟩,⟨(R u40 Z1830 40),(R Z6122 u88 88),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2614 113),(R Z6873 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u14 Z255 14),(R (R Z4087 u12 12) u76 76),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1321,Z5208,Z1321,Z1321⟩,⟨(R u40 Z2048 40),(R (R Z6340 u16 16) u80 80),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u113 Z2921 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4482 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5497,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2247,(R Z6486 u88 88),Z2247,Z2247⟩,⟨Z3208,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3208,Z3208⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4744 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5797,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2435,(R Z6736 u88 88),Z2435,Z2435⟩,⟨Z3547,(R Z7571 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1151,(R (R Z4973 u12 12) u76 76),Z1151,Z1151⟩,⟨Z1859,Z6180,Z1859,Z1859⟩,⟨Z2734,Z6948,Z2734,Z2734⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4113 u12 12) u76 76),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1353,Z5261,Z1353,Z1353⟩,⟨Z2145,Z6376,Z2145,Z2145⟩,⟨Z2991,Z7316,Z2991,Z2991⟩⟩,⟨⟨Z495,Z4555,Z495,Z495⟩,⟨(R u93 Z1489 93),(R Z5564 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2302 45),Z6528,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3321,(R (R Z7470 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z934,Z4803,Z934,Z934⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5978,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3619,Z7616,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4000,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1194,(R (R Z4995 u12 12) u76 76),Z1194,Z1194⟩,⟨(R u40 Z1936 40),Z6242,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u120 Z2772 120),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z325,Z4248,Z325,Z325⟩,⟨Z1384,Z5296,Z1384,Z1384⟩,⟨Z2185,Z6410,Z2185,Z2185⟩,⟨Z3041,(R (R Z7407 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨Z555,Z4616,Z555,Z555⟩,⟨(R u29 Z1505 29),Z5638,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2328 109),Z6580,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3384,Z7490,Z3384,Z3384⟩⟩,⟨⟨(R u20 Z995 20),Z4838,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1755,Z6024,Z1755,Z1755⟩,⟨Z2522,Z6811,Z2522,Z2522⟩,⟨Z3689,(R (R Z7651 u64 64) u88 88),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,Z7716,(R u65 Z24 65)⟩,⟨(R u93 Z1082 93),(R (R Z4924 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1814 u103 103),Z6084,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2578 49),Z6844,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z194,(R (R Z4073 u12 12) u76 76),Z194,Z194⟩,⟨Z1278,(R (R Z5024 u12 12) u76 76),Z1278,Z1278⟩,⟨(R u40 Z1987 40),(R (R Z6310 u16 16) u80 80),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨(R u120 Z2867 120),(R Z7111 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z365,(R Z4390 u103 103),Z365,Z365⟩,⟨Z1414,(R Z5465 u103 103),Z1414,Z1414⟩,⟨Z2224,(R Z6456 u88 88),Z2224,Z2224⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R (R Z7429 u16 16) u80 80) u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4687,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1567 29),(R Z5753 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2384 45),Z6680,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3491,Z7526,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3821,(R Z7793 u64 64),(R u1 Z41 1)⟩,⟨Z1128,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1128,Z1128⟩,⟨Z1834,Z6130,Z1834,Z1834⟩,⟨Z2626,(R Z6883 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z263,(R (R (R Z4092 u12 12) u76 76) u103 103),Z263,Z263⟩,⟨Z1329,Z5217,Z1329,Z1329⟩,⟨(R (R u40 Z2055 40) u56 56),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R u40 Z2055 40) u56 56),(R (R u40 Z2055 40) u56 56)⟩,⟨Z2946,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z434 65),Z4515,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1468 29),Z5527,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2256 60),Z6494,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7449 u16 16) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4769,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1639,(R Z5830 u103 103),Z1639,Z1639⟩,⟨(R Z2482 u104 104),Z6772,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3566,(R (R Z7577 u64 64) u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z88,Z3879,Z88,Z88⟩,⟨Z1158,(R (R Z4980 u12 12) u76 76),Z1158,Z1158⟩,⟨(R Z1866 u104 104),(R Z6188 u88 88),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2754,(R Z6973 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R Z298 u78 78),Z4202,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1357,(R Z5269 u103 103),Z1357,Z1357⟩,⟨Z2154,Z6384,Z2154,Z2154⟩,⟨(R Z2995 u124 124),Z7344,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4567,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1493 93),Z5593,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),Z6544,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3328,(R (R Z7475 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z979,Z4813,Z979,Z979⟩,⟨Z1712,Z5988,Z1712,Z1712⟩,⟨(R u113 Z2509 113),Z6795,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3635,(R Z7622 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4024,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1198 u88 88),(R (R Z5002 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1956,Z6252,Z1956,Z1956⟩,⟨(R u120 Z2776 120),(R (R Z7075 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z332,Z4334,Z332,Z332⟩,⟨Z1390,Z5421,Z1390,Z1390⟩,⟨Z2189,Z6422,Z2189,Z2189⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R (R Z7411 u16 16) u80 80) u88 88),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4624 u103 103),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1509 29),Z5658,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2332 45),Z6590,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3417,Z7497,Z3417,Z3417⟩⟩,⟨⟨(R u20 Z999 20),Z4849,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1761,Z6036,Z1761,Z1761⟩,⟨(R u49 Z2529 49),Z6816,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3704,(R Z7667 u88 88),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3764,Z7730,(R u65 Z28 65)⟩,⟨Z1098,(R (R Z4928 u12 12) u76 76),Z1098,Z1098⟩,⟨(R u40 Z1819 40),Z6096,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2589 49),Z6850,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4078 u12 12) u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1292 93),(R (R (R Z5031 u12 12) u76 76) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u40 Z2032 40),(R (R Z6322 u16 16) u80 80),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u120 (R Z2887 u104 104) 120),Z7154,(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨(R Z374 u16 16),Z4416,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u60 Z1420 60),Z5475,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2237,(R Z6468 u88 88),Z2237,Z2237⟩,⟨Z3158,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z3158,Z3158⟩⟩,⟨⟨Z768,(R (R Z4736 u12 12) u76 76),Z768,Z768⟩,⟨(R u93 Z1581 93),(R Z5761 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2395 45),Z6696,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3501,Z7546,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R Z7822 u64 64),(R u1 Z45 1)⟩,⟨(R Z1142 u88 88),(R (R Z4964 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1838,Z6148,Z1838,Z1838⟩,⟨(R u120 Z2666 120),(R (R Z6933 u16 16) u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z270,(R (R Z4096 u12 12) u76 76),Z270,Z270⟩,⟨Z1336,Z5230,Z1336,Z1336⟩,⟨Z2107,(R Z6356 u88 88),Z2107,Z2107⟩,⟨(R u60 Z2959 60),(R (R Z7296 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z455,(R Z4523 u103 103),Z455,Z455⟩,⟨(R u29 Z1474 29),Z5545,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2273,Z6508,Z2273,Z2273⟩,⟨(R u120 Z3304 120),(R (R Z7454 u16 16) u80 80),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u20 Z894 20),Z4773,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1655 u80 80),Z5954,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R (R Z6781 u16 16) u80 80) u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3594,Z7591,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3883,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1170,(R (R Z4984 u12 12) u76 76),Z1170,Z1170⟩,⟨Z1871,Z6210,Z1871,Z1871⟩,⟨(R Z2758 u56 56),Z7004,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z309,Z4216,Z309,Z309⟩,⟨Z1362,Z5278,Z1362,Z1362⟩,⟨Z2162,Z6394,Z2162,Z2162⟩,⟨Z2999,(R (R Z7398 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z524,(R Z4592 u103 103),Z524,Z524⟩,⟨(R u93 Z1497 93),Z5608,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2319 109),Z6552,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3339,(R (R Z7481 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z985 u84 84),Z4817,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1735,Z6002,Z1735,Z1735⟩,⟨(R u113 Z2513 113),Z6800,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3642,(R Z7634 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4044,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1203,(R (R Z5006 u12 12) u76 76),Z1203,Z1203⟩,⟨Z1968,Z6260,Z1968,Z1968⟩,⟨Z2780,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2780,Z2780⟩⟩,⟨⟨Z347,Z4343,Z347,Z347⟩,⟨Z1394,Z5433,Z1394,Z1394⟩,⟨Z2203,Z6430,Z2203,Z2203⟩,⟨(R u60 Z3055 60),(R (R Z7416 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4632 u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1530 93),(R Z5682 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6636,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3427,(R Z7503 u88 88),Z3427,Z3427⟩⟩,⟨⟨(R u20 Z1003 20),Z4857,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1770,Z6050,Z1770,Z1770⟩,⟨(R u113 Z2550 113),(R Z6820 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3710,(R (R Z7677 u64 64) u88 88),Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31608 ok31608)
