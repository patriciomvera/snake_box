import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s40272 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228009) (lf 747678907372978196) (lf 57349)) (node (lf 125905692598437) (lf 783709907710230552) (lf 125905692598437) (lf 125905692598437)) (node (lf 40136939708425) (lf 8265042159511796252716) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992019110461608) (lf 1130511269615927332) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1122313) (lf 131951059927075) (lf 16375513136) (lf 1122313)) (node (lf 1062952877763674276) (lf 109960827469896) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1728595) (lf 963875879145537600) (lf 1728595) (lf 1728595)) (node (lf 141303419347177) (lf 138001057972280) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1215997189164187654) (lf 94569275613228) (lf 1044925280483147812) (lf 1215997189164187654)) (node (lf 134702322458773) (lf 8265042148516679974936) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564384969) (lf 698139315498287116) (lf 14564384969) (lf 14564384969)) (node (lf 3162371) (lf 1130537661385048152) (lf 3162371) (lf 3162371))) (node (node (lf 963853893275631750) (lf 1008905283517022260) (lf 140753461166128) (lf 963853893275631750)) (node (lf 4094074925) (lf 1008892086760243228) (lf 4094074925) (lf 4094074925)) (node (lf 1925351) (lf 1130504671472320532) (lf 1925351) (lf 1925351)) (node (lf 3457327) (lf 1062924286098538504) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335435) (lf 3375481) (lf 135249997512726) (lf 1335435)) (node (lf 11745435815) (lf 963856091828633628) (lf 11745435815) (lf 11745435815)) (node (lf 57730333745161) (lf 7896017207143898185774) (lf 57730333745161) (lf 57730333745161)) (node (lf 68726792478797) (lf 91269867372582) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 110510650499205) (lf 810737553325326360) (lf 129755526299716) (lf 110510650499205)) (node (lf 131403384971431) (lf 7379400274593406222360) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443449541) (lf 1080973870054113352) (lf 16443449541) (lf 16443449541)) (node (lf 7852679221) (lf 1130522266879852612) (lf 7852679221) (lf 7852679221))) (node (node (lf 1543675923) (lf 123156577386563) (lf 9002902910864219226148) (lf 1543675923)) (node (lf 16577454231) (lf 900812294920405020) (lf 16577454231) (lf 16577454231)) (node (lf 1810587) (lf 1130512367516958732) (lf 1810587) (lf 1810587)) (node (lf 3211529) (lf 1130537662861443182) (lf 3211529) (lf 3211529))) (node (node (lf 119309428007063) (lf 1080969471201902627) (lf 1153052358839484472) (lf 119309428007063)) (node (lf 1441187618913452080) (lf 900818892795478068) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7315693637) (lf 16845553686) (lf 7315693637) (lf 7315693637)) (node (lf 3375425) (lf 135249326424076) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9463472261) (lf 3441023) (lf 1062931982679932950) (lf 9463472261)) (node (lf 828755251310133384) (lf 864785696119324716) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1663051) (lf 95665833738286) (lf 1663051) (lf 1663051)) (node (lf 130307833233580) (lf 1130534359494672422) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 5033287691) (lf 1008913529116033048) (lf 15972810832) (lf 5033287691)) (node (lf 11216124835161333678124) (lf 6420241640352802766872) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 65426780905495) (lf 698140414741495816) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805928259798) (lf 1130522267014070342) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10182836929063844724740) (lf 94568939356204) (lf 972868784883367974) (lf 10182836929063844724740)) (node (lf 12953526441) (lf 7084333436405832597532) (lf 12953526441) (lf 12953526441)) (node (lf 6241755165) (lf 10403037198) (lf 6241755165) (lf 6241755165)) (node (lf 3211543) (lf 9127198728) (lf 3211543) (lf 3211543))) (node (node (lf 1279072875734867988) (lf 1080973872671359048) (lf 8560262135479863541828) (lf 1279072875734867988)) (node (lf 1614019) (lf 117659019165772) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 16845668388) (lf 1892455) (lf 1892455)) (node (lf 3342663) (lf 129751902421006) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617368583) (lf 95668451541038) (lf 101166210285606) (lf 2617368583)) (node (lf 26941055131661) (lf 900818891184865332) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040648847) (lf 900818889842688052) (lf 16040648847) (lf 16040648847)) (node (lf 62129856946281) (lf 127553751547952) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 86321394720907) (lf 900809546141335580) (lf 134156391448686) (lf 86321394720907)) (node (lf 29140480991253) (lf 783709906368053272) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061571222) (lf 137997836746760) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1711436585663037500) (lf 138004279394384) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 12147925125) (lf 1008901980485607470) (lf 140750776483888) (lf 12147925125)) (node (lf 1564851) (lf 8265006121918684200988) (lf 1564851) (lf 1564851)) (node (lf 1153045214564942040) (lf 1071941932995690510) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195173) (lf 74772159791112) (lf 3195173) (lf 3195173))) (node (node (lf 352291) (lf 1080981565829988387) (lf 1071986461069115472) (lf 352291)) (node (lf 12027664485213765386246) (lf 8855220876281263800364) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040911047) (lf 15838961772) (lf 16040911047) (lf 16040911047)) (node (lf 3490139) (lf 1153022669206519822) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548871) (lf 3244397) (lf 882786896194338836) (lf 548871)) (node (lf 125906229502117) (lf 83572548010008) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745223) (lf 1008900880974053420) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080992018976014504) (lf 1130522264732368932) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1188989884648439812) (lf 13087408252) (lf 108863999754296) (lf 1188989884648439812)) (node (lf 1062952877763625100) (lf 9664692300) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1990867) (lf 8265105220901695832128) (lf 1990867) (lf 1990867)) (node (lf 140753663525096) (lf 1071957876786708536) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 9731956871) (lf 98967322124340) (lf 1107975676205858852) (lf 9731956871)) (node (lf 9002839869819446395028) (lf 1008889885857775640) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441666201) (lf 16845471756) (lf 119311441666201) (lf 119311441666201)) (node (lf 3227907) (lf 1062977065811017832) (lf 3227907) (lf 3227907))) (node (node (lf 48929945346069) (lf 98966986260532) (lf 8707746009480191049784) (lf 48929945346069)) (node (lf 8389107757) (lf 900814494748966956) (lf 8389107757) (lf 8389107757)) (node (lf 1990891) (lf 1130512368053829652) (lf 1990891) (lf 1990891)) (node (lf 3309873) (lf 8707836055084459556872) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 6789140491931134230550) (lf 7158066364012550996100)) (node (lf 15503515783) (lf 94569275457580) (lf 15503515783) (lf 15503515783)) (node (lf 128107668906183) (lf 7379562416274619760686) (lf 128107668906183) (lf 128107668906183)) (node (lf 68726792429645) (lf 1130511269750145062) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 92919001391241) (lf 878307490654584856) (lf 17181474884) (lf 92919001391241)) (node (lf 1071961176664260774) (lf 8855139800492854706200) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443285653) (lf 1080987063388209228) (lf 16443285653) (lf 16443285653)) (node (lf 7852564533) (lf 1130533261996294212) (lf 7852564533) (lf 7852564533))) (node (node (lf 10134659219) (lf 783720896249823267) (lf 8707908128071660404772) (lf 10134659219)) (node (lf 1107989974287270038) (lf 1080956280015552540) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1826971) (lf 1044920335097200652) (lf 1826971) (lf 1826971)) (node (lf 3178765) (lf 1130538762775740532) (lf 3178765) (lf 3178765))) (node (node (lf 119309428007049) (lf 105561438314560) (lf 7969885260326791331908) (lf 119309428007049)) (node (lf 141300197744825) (lf 98967321804852) (lf 141300197744825) (lf 141300197744825)) (node (lf 6778560549) (lf 137998776008726) (lf 6778560549) (lf 6778560549)) (node (lf 3522881) (lf 76971183046668) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000375941) (lf 98966985793588) (lf 101166076067876) (lf 10000375941)) (node (lf 1044936279962452104) (lf 1008900884195442732) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59928551710733) (lf 8855446057362144362542) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449960495) (lf 1130538757541249062) (lf 7449960495) (lf 7449960495))) (node (node (lf 11476787339) (lf 83571205496856) (lf 127557845188696) (lf 11476787339)) (node (lf 3557187603) (lf 774702703892070424) (lf 3557187603) (lf 3557187603)) (node (lf 12618104419007622332438) (lf 738675560167014408) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7986815065) (lf 1130533262130511942) (lf 7986815065) (lf 7986815065))) (node (node (lf 99516339626131) (lf 1080958476085649452) (lf 1153051258119880742) (lf 99516339626131)) (node (lf 106115288703129) (lf 8264925057125391384604) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810589) (lf 747682759824424974) (lf 1810589) (lf 1810589)) (node (lf 3375389) (lf 9127460872) (lf 3375389) (lf 3375389))) (node (node (lf 846763051944411276) (lf 117660831105100) (lf 972886377069412422) (lf 846763051944411276)) (node (lf 1613893) (lf 1008923975550238806) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 2056240) (lf 7047274535) (lf 7047274535)) (node (lf 3211601) (lf 738668407435853838) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4765048839) (lf 107215269789760) (lf 127554489745446) (lf 4765048839)) (node (lf 59926672416781) (lf 1080962876280012852) (lf 59926672416781) (lf 59926672416781)) (node (lf 130856783528078) (lf 98964368621620) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129856913457) (lf 130852286480432) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 95117487743109) (lf 85767007789084) (lf 17181868148) (lf 95117487743109)) (node (lf 64325255864357) (lf 7896017195049270280216) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777753) (lf 1130531058946473992) (lf 1777753) (lf 1777753)) (node (lf 25636552814) (lf 138004682096720) (lf 25636552814) (lf 25636552814))) (node (node (lf 1677910023) (lf 864790095440904244) (lf 130849266335792) (lf 1677910023)) (node (lf 1466539) (lf 7896107269240841109532) (lf 1466539) (lf 1466539)) (node (lf 140752589668568) (lf 1107970730014720014) (lf 140752589668568) (lf 140752589668568)) (node (lf 3326245) (lf 140746615554056) (lf 3326245) (lf 3326245))) (node (node (lf 1400995) (lf 117656066375747) (lf 1108016358136594512) (lf 1400995)) (node (lf 14430052551) (lf 810742496027377708) (lf 14430052551) (lf 14430052551)) (node (lf 15503777959) (lf 16846323828) (lf 15503777959) (lf 15503777959)) (node (lf 3408225) (lf 8707908115977032499214) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3244399) (lf 140747421122580) (lf 1204357)) (node (lf 8412526037914533249156) (lf 83572548403224) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729796874309) (lf 8855401020266358947884) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960235) (lf 1130533259848810532) (lf 16040960235) (lf 16040960235))) (node (node (lf 84122371432583) (lf 92369916723224) (lf 129754720993336) (lf 84122371432583)) (node (lf 61026184060971) (lf 1080987065535823968) (lf 61026184060971) (lf 61026184060971)) (node (lf 16309182611) (lf 1008911877969543232) (lf 16309182611) (lf 16309182611)) (node (lf 7852679219) (lf 1130538758749208632) (lf 7852679219) (lf 7852679219))) (node (node (lf 783705509597364358) (lf 11274911779) (lf 7969822192339821985828) (lf 783705509597364358)) (node (lf 12819308711) (lf 8855401009271242670104) (lf 12819308711) (lf 12819308711)) (node (lf 123709622395033) (lf 1130494775330652172) (lf 123709622395033) (lf 123709622395033)) (node (lf 3326211) (lf 1099005862830047336) (lf 3326211) (lf 3326211))) (node (node (lf 31337759285257) (lf 900827140743299136) (lf 9002902921859335503928) (lf 31337759285257)) (node (lf 12953559197) (lf 1080958479844114476) (lf 12953559197) (lf 12953559197)) (node (lf 1990819) (lf 1044920335634071572) (lf 1990819) (lf 1990819)) (node (lf 3309875) (lf 1153051256106614792) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 8560027923010472411158) (lf 2483101701)) (node (lf 128104447402149) (lf 109962438246472) (lf 128104447402149) (lf 128104447402149)) (node (lf 119310502109321) (lf 864786794288775214) (lf 119310502109321) (lf 119310502109321)) (node (lf 110016824881924623630630988) (lf 137999850012710) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 6198790635083801870468) (lf 89620398833688) (lf 129755660517446) (lf 6198790635083801870468)) (node (lf 8781505959233624260750) (lf 810740302104395800) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098997070428668052) (lf 1008923972597448790) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 134706416615604) (lf 1130537660042870852) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 14161207443) (lf 810742501865848876) (lf 1044926379994775590) (lf 14161207443)) (node (lf 1515577) (lf 7084324429206577840156) (lf 1515577) (lf 1515577)) (node (lf 2056395) (lf 1071941932861472780) (lf 2056395) (lf 2056395)) (node (lf 3211535) (lf 8707502788712033533960) (lf 3211535) (lf 3211535))) (node (node (lf 7969822186296669536392) (lf 109956263641155) (lf 1153030369411907652) (lf 7969822186296669536392)) (node (lf 140750441922748) (lf 1008911880922333248) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638241445) (lf 85222218137622) (lf 15638241445) (lf 15638241445)) (node (lf 3227973) (lf 666610815545278478) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221666949) (lf 107212585435160) (lf 118758262374436) (lf 13221666949)) (node (lf 11745468587) (lf 864786795630952494) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162573) (lf 7896071253637961613364) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192090799) (lf 107762541953072) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 42333143932939) (lf 92369916755996) (lf 17181638744) (lf 42333143932939)) (node (lf 12148170899) (lf 774702707113295896) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 85221278351368) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852597305) (lf 1130537660177088582) (lf 7852597305) (lf 7852597305))) (node (node (lf 99516339658901) (lf 107213927448620) (lf 140749836845104) (lf 99516339658901)) (node (lf 499755) (lf 810733699934355484) (lf 499755) (lf 499755)) (node (lf 1843297) (lf 1130511268139532302) (lf 1843297) (lf 1843297)) (node (lf 3490077) (lf 134149546344456) (lf 3490077) (lf 3490077))) (node (node (lf 8117414155484147122316) (lf 131948912148515) (lf 140750776565830) (lf 8117414155484147122316)) (node (lf 97926681079912863791333380) (lf 123156577615968) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798663) (lf 13288824902) (lf 7986798663) (lf 7986798663)) (node (lf 3162451) (lf 8560027918612425900046) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13355786375) (lf 10939924556) (lf 17181229094) (lf 13355786375)) (node (lf 90673421238059478307651596) (lf 963875883037933632) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62127843418185) (lf 8855446060660679245876) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722499121) (lf 138005219033136) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 702640716170477700) (lf 963877533110681628) (lf 7231871364596804927524) (lf 702640716170477700)) (node (lf 93091568025198314593337380) (lf 7379562404179991855128) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5973401673) (lf 1130534357481406472) (lf 5973401673) (lf 5973401673)) (node (lf 25636552814) (lf 138005219033168) (lf 25636552814) (lf 25636552814))) (node (node (lf 10256777027746147745798) (lf 900827139937992756) (lf 140751984590896) (lf 10256777027746147745798)) (node (lf 2056363) (lf 963856087936237596) (lf 2056363) (lf 2056363)) (node (lf 827459) (lf 10403086356) (lf 827459) (lf 827459)) (node (lf 3260711) (lf 7969876220142187741192) (lf 3260711) (lf 3260711))) (node (node (lf 55528894341157) (lf 123156242071648) (lf 8781713156148537688168) (lf 55528894341157)) (node (lf 15503909063) (lf 810742499248603180) (lf 15503909063) (lf 15503909063)) (node (lf 13282160193960349040712) (lf 2097403) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3539297) (lf 9932767252) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 90170020102166) (lf 1204359)) (node (lf 1324114368627269666) (lf 810733704497758236) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 57729259970569) (lf 1080958476891324460) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224444023324234301610) (lf 1130537657895387172) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110511187370119) (lf 774702703288090648) (lf 108864805060676) (lf 110511187370119)) (node (lf 61026049810447) (lf 6346382606463792283672) (lf 61026049810447) (lf 61026049810447)) (node (lf 14161584277) (lf 1080973869248512072) (lf 14161584277) (lf 14161584277)) (node (lf 16577880275) (lf 1130512371275055172) (lf 16577880275) (lf 16577880275))) (node (node (lf 79724123619464) (lf 117659019165763) (lf 7969876235535350530084) (lf 79724123619464)) (node (lf 16577405079) (lf 1080947481775046680) (lf 16577405079) (lf 16577405079)) (node (lf 1827037) (lf 1130504670935449612) (lf 1827037) (lf 1827037)) (node (lf 3482023) (lf 1071986464089030764) (lf 3482023) (lf 3482023))) (node (node (lf 10330573028832560971784) (lf 963875879145463872) (lf 1098979471933440056) (lf 10330573028832560971784)) (node (lf 1581247) (lf 95668786528302) (lf 1581247) (lf 1581247)) (node (lf 7852597349) (lf 1130537656821645332) (lf 7852597349) (lf 7852597349)) (node (lf 3359035) (lf 107761535320076) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 140747555078166) (lf 4630618117)) (node (lf 101716168319113) (lf 131952670802032) (lf 101716168319113) (lf 101716168319113)) (node (lf 972888033719779464) (lf 900815591307804718) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 131957302051044) (lf 1130531060959739942) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 7379454317793767399558) (lf 963853888912908312) (lf 17181491270) (lf 7379454317793767399558)) (node (lf 62126769446957) (lf 963862689435271192) (lf 62126769446957) (lf 62126769446957)) (node (lf 65426915254343) (lf 1130480481410842632) (lf 65426915254343) (lf 65426915254343)) (node (lf 974935) (lf 140754334285892) (lf 974935) (lf 974935))) (node (node (lf 29139004465171) (lf 900814488306286627) (lf 1153022670817132582) (lf 29139004465171)) (node (lf 4362543129) (lf 8264916049926136627228) (lf 4362543129) (lf 4362543129)) (node (lf 6510321741) (lf 1107970729880502284) (lf 6510321741) (lf 6510321741)) (node (lf 3227925) (lf 6124994647185017716744) (lf 3227925) (lf 3227925))) (node (node (lf 1269907) (lf 1008916274136809507) (lf 1071964470836330564) (lf 1269907)) (node (lf 565315) (lf 963880282695057480) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 1071941933532561430) (lf 16443547845) (lf 16443547845)) (node (lf 3211591) (lf 101164599672846) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1543577607) (lf 13087604880) (lf 134151425392676) (lf 1543577607)) (node (lf 15772016811) (lf 1008901983707070510) (lf 15772016811) (lf 15772016811)) (node (lf 16040681671) (lf 900818886621462580) (lf 16040681671) (lf 16040681671)) (node (lf 16040943791) (lf 10402529328) (lf 16040943791) (lf 16040943791))) (node (node (lf 42334217805837) (lf 810737553593761820) (lf 17181769832) (lf 42334217805837)) (node (lf 16308920467) (lf 783709903146827800) (lf 16308920467) (lf 16308920467)) (node (lf 135804653068487) (lf 882790748243132424) (lf 135804653068487) (lf 135804653068487)) (node (lf 1693418338057388088) (lf 140754334302278) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 12147957909) (lf 900827139535339566) (lf 1071964470836232240) (lf 12147957909)) (node (lf 1548467) (lf 810733703155580956) (lf 1548467) (lf 1548467)) (node (lf 193520556802128) (lf 972862741193359374) (lf 193520556802128) (lf 193520556802128)) (node (lf 3440927) (lf 7305658325498614562824) (lf 3440927) (lf 3440927))) (node (node (lf 19193315342) (lf 8322121795) (lf 1071975465952673872) (lf 19193315342)) (node (lf 13490495621) (lf 7379481350381815316524) (lf 13490495621) (lf 13490495621)) (node (lf 16577798375) (lf 14496784472) (lf 16577798375) (lf 16577798375)) (node (lf 3490135) (lf 1153012773601722382) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11208417415) (lf 123154966773795) (lf 655408) (lf 11208417415)) (node (lf 130304812884133) (lf 109960827076680) (lf 130304812884133) (lf 130304812884133)) (node (lf 1513271052884082760) (lf 7896107289032050409536) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 13577312605488510795824) (lf 1130511270958104632) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 774704907479523460) (lf 1080953531236483100) (lf 1153012775078117412) (lf 774704907479523460)) (node (lf 134702859493557) (lf 8855301930079440338968) (lf 134702859493557) (lf 134702859493557)) (node (lf 53332287234073) (lf 1130538755527983112) (lf 53332287234073) (lf 53332287234073)) (node (lf 17248813248) (lf 1130531064315183192) (lf 17248813248) (lf 17248813248))) (node (node (lf 118207768879239) (lf 963869282075574307) (lf 140753058463792) (lf 118207768879239)) (node (lf 4362575925) (lf 8265105201110486532124) (lf 4362575925) (lf 4362575925)) (node (lf 1925349) (lf 747682760227078164) (lf 1925349) (lf 1925349)) (node (lf 3375405) (lf 7969885227341442498568) (lf 3375405) (lf 3375405))) (node (node (lf 10773348927598900822020) (lf 131954482577520) (lf 1153056760107286632) (lf 10773348927598900822020)) (node (lf 1646665) (lf 8265006130714777223212) (lf 1646665) (lf 1646665)) (node (lf 132506789388457) (lf 137999715532836) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309923) (lf 134150351650836) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 90117) (lf 3309929) (lf 81369229557780) (lf 90117)) (node (lf 99517145063557) (lf 810731505474502680) (lf 99517145063557) (lf 99517145063557)) (node (lf 48933703852103) (lf 8855337969871575646252) (lf 48933703852103) (lf 48933703852103)) (node (lf 8855486620552901755048) (lf 891802896575283236) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 40133852209159) (lf 131952335257712) (lf 16509747248) (lf 40133852209159)) (node (lf 1062944631225090188) (lf 117657408553036) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5839151123) (lf 1008911876090331200) (lf 5839151123) (lf 5839151123)) (node (lf 132507124990184) (lf 972878684984377400) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 96216999387275) (lf 107213927809068) (lf 1062939679261065252) (lf 96216999387275)) (node (lf 6936804533563976614036) (lf 8855337958876459368472) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564384921) (lf 1130484879725854732) (lf 14564384921) (lf 14564384921)) (node (lf 3187075) (lf 1108004265991782488) (lf 3187075) (lf 3187075))) (node (node (lf 1253401) (lf 1008905279020490804) (lf 140753863868464) (lf 1253401)) (node (lf 4094074909) (lf 1080949680798302236) (lf 4094074909) (lf 4094074909)) (node (lf 1990887) (lf 882790749048438804) (lf 1990887) (lf 1990887)) (node (lf 3178801) (lf 1071931485487497224) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597579) (lf 3408249) (lf 17181098006) (lf 1597579)) (node (lf 11342766215) (lf 1008892088102420508) (lf 11342766215) (lf 11342766215)) (node (lf 119310502125765) (lf 8264952088618760306734) (lf 119310502125765) (lf 119310502125765)) (node (lf 68727060930637) (lf 137999849750566) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 92919001325701) (lf 878300893584719896) (lf 130855037943876) (lf 92919001325701)) (node (lf 131404458746023) (lf 702645109854011416) (lf 131404458746023) (lf 131404458746023)) (node (lf 14564237461) (lf 1008923970718318668) (lf 14564237461) (lf 14564237461)) (node (lf 68727329415221) (lf 1044942876092203076) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3422724115) (lf 123158389915744) (lf 9076689887159191650340) (lf 3422724115)) (node (lf 16577257623) (lf 92369446338588) (lf 16577257623) (lf 16577257623)) (node (lf 1827027) (lf 85221547048972) (lf 1827027) (lf 1827027)) (node (lf 3227913) (lf 1108016360619688046) (lf 3227913) (lf 3227913))) (node (node (lf 101715094446217) (lf 1080971125838446656) (lf 1153055657374416952) (lf 101715094446217)) (node (lf 175926223011896) (lf 98967321411636) (lf 175926223011896) (lf 175926223011896)) (node (lf 7315693605) (lf 738675561106538518) (lf 7315693605) (lf 7315693605)) (node (lf 3408193) (lf 17181016076) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000343173) (lf 3473791) (lf 140747555340310) (lf 10000343173)) (node (lf 1044936279962468516) (lf 900814493138354220) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12175328511995280900106) (lf 8265105211006091182126) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 131957302001836) (lf 1098969578946330662) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 9597722763) (lf 1080947480969109528) (lf 16375513168) (lf 9597722763)) (node (lf 1369155863667154990) (lf 6641602569237720039448) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 12618104419557713788998) (lf 1130485978969063432) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7986913385) (lf 1044943975603830854) (lf 7986913385) (lf 7986913385))) (node (node (lf 86321931657363) (lf 107213927055404) (lf 1062940778772955174) (lf 86321931657363)) (node (lf 12953526425) (lf 7379481341585722294300) (lf 12953526425) (lf 12953526425)) (node (lf 8389369885) (lf 16845488142) (lf 8389369885) (lf 8389369885)) (node (lf 3277079) (lf 101164197019656) (lf 3277079) (lf 3277079))) (node (node (lf 1279072875734867980) (lf 1080973874818842696) (lf 8707836088069808390212) (lf 1279072875734867980)) (node (lf 1630403) (lf 123156577386572) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 11141341222) (lf 7449944167) (lf 7449944167)) (node (lf 3293515) (lf 130851414065166) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4764852231) (lf 98966986424372) (lf 107763280150566) (lf 4764852231)) (node (lf 59926403964941) (lf 98965710798900) (lf 59926403964941) (lf 59926403964941)) (node (lf 130856783528134) (lf 963869282075770932) (lf 130856783528134) (lf 130856783528134)) (node (lf 62129856946257) (lf 138004279394352) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 95117487743115) (lf 900805692213452828) (lf 135255903092846) (lf 95117487743115)) (node (lf 64324987412517) (lf 7084360455804573614104) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076770979996205891734) (lf 972862740790706184) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711436585662906428) (lf 129752774836304) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 6641530511650192507012) (lf 1080959579020197934) (lf 118753162035248) (lf 6641530511650192507012)) (node (lf 1564843) (lf 8855301932278463594524) (lf 1564843) (lf 1564843)) (node (lf 123709958095064) (lf 1130534357884059662) (lf 123709958095064) (lf 123709958095064)) (node (lf 3227941) (lf 972852292208689160) (lf 3227941) (lf 3227941))) (node (node (lf 417827) (lf 1080981571400237142) (lf 1099008059235991632) (lf 417827)) (node (lf 12027736542807803314182) (lf 783720901484331052) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040911015) (lf 16846258284) (lf 16040911015) (lf 16040911015)) (node (lf 3539291) (lf 882783597659455502) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309933) (lf 891794095449096212) (lf 77978150488493595035746308)) (node (lf 6641602578041397330052) (lf 963853892805378072) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 48933166964745) (lf 1080958476085723180) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449976939) (lf 1044925283906158628) (lf 7449976939) (lf 7449976939))) (node (node (lf 9740205143286557491204) (lf 734172511369134104) (lf 12348686392) (lf 9740205143286557491204)) (node (lf 1433647) (lf 1008923973939626070) (lf 1433647) (lf 1433647)) (node (lf 1728659) (lf 8855401031261475225664) (lf 1728659) (lf 1728659)) (node (lf 1990771) (lf 1130534360702631992) (lf 1990771) (lf 1990771))) (node (node (lf 11745239183) (lf 98967321337908) (lf 140748494602276) (lf 11745239183)) (node (lf 9002857884217955877012) (lf 1080947480969445400) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272265) (lf 738675560435449868) (lf 15101272265) (lf 15101272265)) (node (lf 3260675) (lf 1130533264412213352) (lf 3260675) (lf 3260675))) (node (node (lf 31337759301641) (lf 98964368547892) (lf 8781532985775163473976) (lf 31337759301641)) (node (lf 8389107741) (lf 94569274900524) (lf 8389107741) (lf 8389107741)) (node (lf 1925315) (lf 85222083919892) (lf 1925315) (lf 1925315)) (node (lf 3162419) (lf 8707908112678497615880) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1089541) (lf 3219847) (lf 7231862349700968775702) (lf 1089541)) (node (lf 8486285992611741450374) (lf 95668787085358) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 119310502125705) (lf 864786791067549742) (lf 119310502125705) (lf 119310502125705)) (node (lf 68726792429613) (lf 891803996086911014) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 110511187435657) (lf 900803493190197272) (lf 13288210502) (lf 110511187435657)) (node (lf 1071952929991475342) (lf 702645113075236888) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1098999269854691524) (lf 123153624596556) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 68727329300533) (lf 1071964473856475204) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12013707411) (lf 783720904101576748) (lf 8781695104366632828964) (lf 12013707411)) (node (lf 1107986675349635222) (lf 92369446731804) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1728715) (lf 1130531059214909452) (lf 1728715) (lf 1728715)) (node (lf 3195149) (lf 140754334679156) (lf 3195149) (lf 3195149))) (node (node (lf 828746454143238280) (lf 107215269625920) (lf 8560181070686570725444) (lf 828746454143238280)) (node (lf 141300197728441) (lf 900825489865244736) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906709733) (lf 882790749182656534) (lf 15906709733) (lf 15906709733)) (node (lf 3547567) (lf 1098955282677366796) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 109964249595939) (lf 107763145932836) (lf 11074117765)) (node (lf 1400875) (lf 1080958478233501740) (lf 1400875) (lf 1400875)) (node (lf 51132727140421) (lf 1008901982364893230) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449927727) (lf 140748629696550) (lf 7449927727) (lf 7449927727))) (node (node (lf 7453250302387237781643) (lf 89620399226904) (lf 129756868477016) (lf 7453250302387237781643)) (node (lf 7717953587) (lf 7895981166252251250712) (lf 7717953587) (lf 7717953587)) (node (lf 119311441748167) (lf 1130493675550572552) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986815033) (lf 1071965573368102982) (lf 7986815033) (lf 7986815033))) (node (node (lf 10537312403) (lf 1080971124496269356) (lf 882806686598234160) (lf 10537312403)) (node (lf 101716973658265) (lf 8855220867485170778140) (lf 101716973658265) (lf 101716973658265)) (node (lf 15101321431) (lf 85221681004558) (lf 15101321431) (lf 15101321431)) (node (lf 3391773) (lf 127552476479496) (lf 3391773) (lf 3391773))) (node (node (lf 990878240020267148) (lf 123156241842252) (lf 1062958370958999622) (lf 990878240020267148)) (node (lf 42336097181701) (lf 1080981569588297814) (lf 42336097181701) (lf 42336097181701)) (node (lf 7986864231) (lf 16845832248) (lf 7986864231) (lf 7986864231)) (node (lf 3244369) (lf 6789140487533087719438) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9597689991) (lf 109960827043875) (lf 129753513033766) (lf 9597689991)) (node (lf 59926403915789) (lf 98965711192116) (lf 59926403915789) (lf 59926403915789)) (node (lf 130856783495310) (lf 8265105214304626065460) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129856716849) (lf 138004682096688) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 95118293082253) (lf 107212853313564) (lf 17181884534) (lf 95118293082253)) (node (lf 64325255864341) (lf 8264952076524132401176) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287348809) (lf 1062934733338279944) (lf 53332287348809) (lf 53332287348809)) (node (lf 25636552814) (lf 134150821412944) (lf 25636552814) (lf 25636552814))) (node (node (lf 5838675991) (lf 878307492533633076) (lf 134148203872304) (lf 5838675991)) (node (lf 1466523) (lf 8265042150715703230492) (lf 1466523) (lf 1466523)) (node (lf 140752589652184) (lf 1130538755930636302) (lf 140752589652184) (lf 140752589652184)) (node (lf 3162407) (lf 828737103596027912) (lf 3162407) (lf 3162407))) (node (node (lf 1466531) (lf 117660831416406) (lf 140753863868496) (lf 1466531)) (node (lf 15503794375) (lf 7896017206044386557996) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 16510050422) (lf 1908841) (lf 1908841)) (node (lf 3440993) (lf 90169885884436) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 8707908119275567382548) (lf 1335429)) (node (lf 8412526040113556504708) (lf 92369446895644) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120437257) (lf 963864886579478572) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726091) (lf 1071946881670430756) (lf 15906726091) (lf 15906726091))) (node (node (lf 92918464454791) (lf 107213659242520) (lf 130854232637496) (lf 92918464454791)) (node (lf 26941189316623) (lf 123154967003232) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564352197) (lf 1080969472007602240) (lf 14564352197) (lf 14564352197)) (node (lf 7986896947) (lf 140749837656120) (lf 7986896947) (lf 7986896947))) (node (node (lf 79724190736521) (lf 11275624524) (lf 8560118002699601379364) (lf 79724190736521)) (node (lf 12819308695) (lf 963853891463200792) (lf 12819308695) (lf 12819308695)) (node (lf 1008925627905540248) (lf 85221546786828) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3350935) (lf 1130537662458789992) (lf 3350935) (lf 3350935))) (node (node (lf 48929945329673) (lf 105558217064483) (lf 1044936275599687736) (lf 48929945329673)) (node (lf 12685058221) (lf 94569275293740) (lf 12685058221) (lf 12685058221)) (node (lf 8929278100447367282850) (lf 1130531059751780372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326259) (lf 6051207673089068548108) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4630585349) (lf 3441021) (lf 8781388851895389683734) (lf 4630585349)) (node (lf 101716168335497) (lf 11275468876) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595131529) (lf 900815588086579246) (lf 128106595131529) (lf 128106595131529)) (node (lf 110016382146554406048989228) (lf 972868789379727398) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7379382255801213173892) (lf 83567984533528) (lf 130855172161606) (lf 7379382255801213173892)) (node (lf 35737416622125) (lf 864783497632940056) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098999269451923604) (lf 1080981566635507798) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2023543) (lf 1107993270875504708) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 810742495423397932) (lf 140748628820006) (lf 7748434236364146507923)) (node (lf 35737953542169) (lf 7379472334386467536924) (lf 35737953542169) (lf 35737953542169)) (node (lf 1663131) (lf 1130534357749841932) (lf 1663131) (lf 1663131)) (node (lf 3244303) (lf 81372987424776) (lf 3244303) (lf 3244303))) (node (node (lf 972878684850667656) (lf 109964249628744) (lf 972885277557784644) (lf 972878684850667656)) (node (lf 140750441922744) (lf 1080969474960392256) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443613413) (lf 137998776270870) (lf 16443613413) (lf 16443613413)) (node (lf 3293509) (lf 90169483231246) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221798021) (lf 89620667826204) (lf 127554355527716) (lf 13221798021)) (node (lf 11611234443) (lf 900815592649981998) (lf 11611234443) (lf 11611234443)) (node (lf 59929625468997) (lf 8265006135112823734324) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194343) (lf 138001863180336) (lf 16175194343) (lf 16175194343))) (node (node (lf 24740957888517) (lf 774708756574732316) (lf 129757942218856) (lf 24740957888517)) (node (lf 16308936883) (lf 6641611576436974796824) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415255) (lf 137997836484616) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852466233) (lf 1107994370387132486) (lf 7852466233) (lf 7852466233))) (node (node (lf 10537345173) (lf 810743601377476654) (lf 107757508788272) (lf 10537345173)) (node (lf 417835) (lf 7896017197248293535772) (lf 417835) (lf 417835)) (node (lf 1585320401323098192) (lf 891797947900542990) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3522845) (lf 135249057988616) (lf 3522845) (lf 3522845))) (node (node (lf 19193315342) (lf 131954482479180) (lf 1153040265150922822) (lf 19193315342)) (node (lf 11953940559313576148996) (lf 131952670638192) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986798631) (lf 16845946950) (lf 7986798631) (lf 7986798631)) (node (lf 3342675) (lf 9002749776382260445198) (lf 3342675) (lf 3342675)))) (node (node (node (lf 10134610055) (lf 13087408204) (lf 12348489776) (lf 10134610055)) (node (lf 90673421238057828838834188) (lf 1008911879311720512) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62128917192781) (lf 1008905280899776564) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129454063665) (lf 17181138992) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 774698310208405636) (lf 1008895937198424092) (lf 7305658340891777351716) (lf 774698310208405636)) (node (lf 101716973740197) (lf 864774696439644184) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106505241) (lf 1098963530357309448) (lf 48934106505241) (lf 48934106505241)) (node (lf 141303419248833) (lf 17181139024) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 10268893331) (lf 98961147199523) (lf 1062977062656868400) (lf 10268893331)) (node (lf 2056347) (lf 1008892084881031196) (lf 2056347) (lf 2056347)) (node (lf 827427) (lf 16845537300) (lf 827427) (lf 827427)) (node (lf 3309863) (lf 8707745983091911983112) (lf 3309863) (lf 3309863))) (node (node (lf 10773132750418740527108) (lf 123153624596547) (lf 9003074085033454960744) (lf 10773132750418740527108)) (node (lf 14430036103) (lf 7379562415175108132908) (lf 14430036103) (lf 14430036103)) (node (lf 132506789404873) (lf 747687708499165220) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162467) (lf 127553281785876) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 108861718052886) (lf 1335431)) (node (lf 10847144907794593103878) (lf 864776900026302492) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333810761) (lf 7084360467899201519662) (lf 57730333810761) (lf 57730333810761)) (node (lf 1941613) (lf 1107975678689460260) (lf 1941613) (lf 1941613))) (node (node (lf 110512261111943) (lf 783709901133471768) (lf 13153992772) (lf 110512261111943)) (node (lf 61026049777679) (lf 6420169582758764707864) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832836805) (lf 109959484899400) (lf 14832836805) (lf 14832836805)) (node (lf 9224480056519836713138) (lf 107762542051396) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731948684) (lf 117660831776854) (lf 9076680879959936892964) (lf 9731948684)) (node (lf 12013854871) (lf 774711505353801756) (lf 12013854871) (lf 12013854871)) (node (lf 1810643) (lf 882790748511567884) (lf 1810643) (lf 1810643)) (node (lf 3514795) (lf 1130534364192292972) (lf 3514795) (lf 3514795))) (node (node (lf 84122774184073) (lf 1008911880586788928) (lf 140749837041720) (lf 84122774184073)) (node (lf 12953575599) (lf 1008901985317683246) (lf 12953575599) (lf 12953575599)) (node (lf 7047258181) (lf 1130538756333289492) (lf 7047258181) (lf 7047258181)) (node (lf 3391803) (lf 9395896332) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483200005) (lf 3359103) (lf 7231952421693516349462) (lf 2483200005)) (node (lf 128105521160357) (lf 11275468924) (lf 128105521160357) (lf 128105521160357)) (node (lf 1044945627757707400) (lf 963865983540887598) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1080994218402152620) (lf 1062940781927301158) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7379454317793767399556) (lf 963877532842246168) (lf 14496235600) (lf 7379454317793767399556)) (node (lf 1369129474381430828) (lf 1008898685709058072) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 48934106488855) (lf 698136016694919176) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 108862053679174) (lf 7986798679) (lf 7986798679))) (node (node (lf 15944596496389) (lf 900814494413422636) (lf 882796791798988838) (lf 15944596496389)) (node (lf 12953526453) (lf 8855211860285916020764) (lf 12953526453) (lf 12953526453)) (node (lf 8389402717) (lf 1130538755796418572) (lf 8389402717) (lf 8389402717)) (node (lf 3277077) (lf 7305586267904576503816) (lf 3277077) (lf 3277077))) (node (node (lf 1269899) (lf 1008916274136809539) (lf 1098986069003206724) (lf 1269899)) (node (lf 581699) (lf 1008916278968844360) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 1130537656955863062) (lf 16443547813) (lf 16443547813)) (node (lf 3227975) (lf 107761669537806) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2617319431) (lf 94568939913260) (lf 135250937036836) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 1080959577745129518) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13624729743) (lf 7896107282434980642868) (lf 13624729743) (lf 13624729743)) (node (lf 16040911023) (lf 16844980272) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887652997285959254020) (lf 864776894657355804) (lf 134156257230956) (lf 9887652997285959254020)) (node (lf 1482805) (lf 7895990173451506008088) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 1130511267736879112) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693417238545760312) (lf 118757658394704) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 99516339626117) (lf 95668450983982) (lf 140750642249776) (lf 99516339626117)) (node (lf 1548459) (lf 7379562406379015110684) (lf 1548459) (lf 1548459)) (node (lf 193520556769360) (lf 1130522263255973902) (lf 193520556769360) (lf 193520556769360)) (node (lf 3490079) (lf 747672310303211528) (lf 3490079) (lf 3490079))) (node (node (lf 1335331) (lf 13087244364) (lf 140751984590928) (lf 1335331)) (node (lf 1026930679425286276) (lf 783720898263105580) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257863) (lf 16846094424) (lf 15638257863) (lf 15638257863)) (node (lf 3359067) (lf 78070694674446) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13355901063) (lf 123156242235488) (lf 15570108464) (lf 13355901063)) (node (lf 130303739076749) (lf 963880281084444744) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513271053890756684) (lf 8265042170506912530496) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 132507192107241) (lf 891813891691561016) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1171471) (lf 1080971123422527516) (lf 828752495148138532) (lf 1171471)) (node (lf 101716973625493) (lf 864774699660869656) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288921) (lf 140747891343368) (lf 6510288921) (lf 6510288921)) (node (lf 141303352131776) (lf 1130533263338471512) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 14429659287) (lf 963869287243235380) (lf 1071986461069115440) (lf 14429659287)) (node (lf 4362575917) (lf 8855401011470265925660) (lf 4362575917) (lf 4362575917)) (node (lf 1990885) (lf 1130494775867523092) (lf 1990885) (lf 1990885)) (node (lf 3391789) (lf 8707754990291166740488) (lf 3391789) (lf 3391789))) (node (node (lf 88255274414894044026257412) (lf 702645114417414168) (lf 1153056760509939822) (lf 88255274414894044026257412)) (node (lf 44535120453701) (lf 8855301941074556616748) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108474212521) (lf 828752501791981604) (lf 128108474212521) (lf 128108474212521)) (node (lf 3342691) (lf 135249863294996) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 90119) (lf 3342697) (lf 1044916484390125588) (lf 90119)) (node (lf 125905424130181) (lf 864774701003046936) (lf 125905424130181) (lf 125905424130181)) (node (lf 57729796874311) (lf 900814491796176940) (lf 57729796874311) (lf 57729796874311)) (node (lf 1049465172316979368) (lf 1130512369127571492) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1188963496369373188) (lf 131954482741360) (lf 2097200) (lf 1188963496369373188)) (node (lf 1062952877763674252) (lf 123154966773836) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12470512451469747699730) (lf 1080969471202000960) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 140753663541484) (lf 1130522266074546232) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731956875) (lf 95668787241006) (lf 1071946878650023972) (lf 9731956875)) (node (lf 9002857885867424759972) (lf 900803496679899160) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622509769) (lf 698140415009931276) (lf 123709622509769) (lf 123709622509769)) (node (lf 3195139) (lf 1130538760896692312) (lf 3195139) (lf 3195139))) (node (node (lf 13745439023113) (lf 1008913530995081268) (lf 140753998102576) (lf 13745439023113)) (node (lf 8389107765) (lf 783720904437121068) (lf 8389107765) (lf 8389107765)) (node (lf 1892547) (lf 1130511268542185492) (lf 1892547) (lf 1892547)) (node (lf 3211569) (lf 1098953083654373384) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335443) (lf 3424633) (lf 6125057705276382412822) (lf 1335443)) (node (lf 11745419399) (lf 1080949682140479516) (lf 11745419399) (lf 11745419399)) (node (lf 128106595147973) (lf 8855247898978539700270) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930605) (lf 1130504672680280102) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 110511187370117) (lf 864774695634100248) (lf 134153572876356) (lf 110511187370117)) (node (lf 131403384938639) (lf 7895909108658213191704) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443449493) (lf 1080981565829988428) (lf 16443449493) (lf 16443449493)) (node (lf 8389566565) (lf 1130531062973005892) (lf 8389566565) (lf 8389566565))) (node (node (lf 5570207763) (lf 131952670957680) (lf 1153030367264423972) (lf 5570207763)) (node (lf 855785096216887446) (lf 963862689703706652) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1827019) (lf 137998105182220) (lf 1827019) (lf 1827019)) (node (lf 3293449) (lf 1130538762373087342) (lf 3293449) (lf 3293449))) (node (node (lf 119307280490633) (lf 105561438289955) (lf 1153056756886061112) (lf 119307280490633)) (node (lf 175926223011888) (lf 1008905283852566580) (lf 175926223011888) (lf 175926223011888)) (node (lf 7852564549) (lf 747682760361295894) (lf 7852564549) (lf 7852564549)) (node (lf 3473729) (lf 738667310071709708) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074084997) (lf 3506559) (lf 91270471270436) (lf 11074084997)) (node (lf 1044928033423917192) (lf 94567664287788) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1925323) (lf 8855401021365870575662) (lf 1925323) (lf 1925323)) (node (lf 1957999) (lf 1130537658029604902) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 1080953530968047640) (lf 16509747280) (lf 11476770955)) (node (lf 1369155863667154988) (lf 7084324427007554584600) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 12617969311018801217558) (lf 10402988040) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 7986913369) (lf 1130531063107223622) (lf 7986913369) (lf 7986913369))) (node (node (lf 99516071190675) (lf 963864884029186092) (lf 1098969576328790054) (lf 99516071190675)) (node (lf 12416524441) (lf 783712102170083356) (lf 12416524441) (lf 12416524441)) (node (lf 1843421) (lf 738675560569667598) (lf 1843421) (lf 1843421)) (node (lf 3424537) (lf 107761266884616) (lf 3424537) (lf 3424537))) (node (node (lf 10478164998020038557708) (lf 109964250021960) (lf 8781623064364780814404) (lf 10478164998020038557708)) (node (lf 1663171) (lf 131952670539852) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 16845684774) (lf 7986815079) (lf 7986815079)) (node (lf 3457357) (lf 135249460641806) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2617434119) (lf 107214464483380) (lf 108862791794726) (lf 2617434119)) (node (lf 26941055082509) (lf 963869285968166964) (lf 26941055082509) (lf 26941055082509)) (node (lf 122059348295822) (lf 1008905279020564532) (lf 122059348295822) (lf 122059348295822)) (node (lf 62129856946225) (lf 129752774836272) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 95118293049483) (lf 900827138327379996) (lf 17181818990) (lf 95118293049483)) (node (lf 64324987412501) (lf 7379508360984463310872) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798002144061472918) (lf 1130522262853320712) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1711436585126035516) (lf 138004547862608) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1237015) (lf 1080971124630487086) (lf 127550328799280) (lf 1237015)) (node (lf 1564827) (lf 864776898684125212) (lf 1564827) (lf 1564827)) (node (lf 1153045214564942040) (lf 1098963530759962638) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260709) (lf 1062924286098276360) (lf 3260709) (lf 3260709))) (node (node (lf 1351843) (lf 117656066375715) (lf 140753326932048) (lf 1351843)) (node (lf 98531217821732469624815622) (lf 7084360466799689891884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 15973179502) (lf 16577781959) (lf 16577781959)) (node (lf 3318163) (lf 972855590743834638) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3162479) (lf 1044916484390387732) (lf 1106053)) (node (lf 8412526040113757855906) (lf 1008889889079164952) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729259986953) (lf 94566322110508) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960523) (lf 1130531060825522212) (lf 7449960523) (lf 7449960523))) (node (node (lf 1188989885655097350) (lf 702645109250031640) (lf 118759604551736) (lf 1188989885655097350)) (node (lf 26941189349415) (lf 1080981567977685078) (lf 26941189349415) (lf 26941189349415)) (node (lf 16309215443) (lf 963875881695756352) (lf 16309215443) (lf 16309215443)) (node (lf 7986913395) (lf 1098979474550980664) (lf 7986913395) (lf 7986913395))) (node (node (lf 11745222795) (lf 105564391891008) (lf 7231952429390097743908) (lf 11745222795)) (node (lf 9002857885867424645268) (lf 83571205832728) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101272217) (lf 1130493675819008012) (lf 15101272217) (lf 15101272217)) (node (lf 3293443) (lf 1071984265065775208) (lf 3293443) (lf 3293443))) (node (node (lf 48929945346057) (lf 900825483422728227) (lf 1153029269094957112) (lf 48929945346057)) (node (lf 12953559221) (lf 963864889532268588) (lf 12953559221) (lf 12953559221)) (node (lf 1925283) (lf 137998642053140) (lf 1925283) (lf 1925283)) (node (lf 3195187) (lf 8781713103371979554824) (lf 3195187) (lf 3195187)))) (node (node (node (lf 872488965) (lf 3375485) (lf 7305649325995941199894) (lf 872488965)) (node (lf 101716168335525) (lf 98967321968692) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595147913) (lf 7896071250339426730030) (lf 128106595147913) (lf 128106595147913)) (node (lf 59930162339885) (lf 1130512369261789222) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 110512261177481) (lf 900827138058944536) (lf 118760544075846) (lf 110512261177481)) (node (lf 1071961176664260750) (lf 774711505085366296) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 990910679371776148) (lf 131949717749836) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16443662517) (lf 1130534361507938372) (lf 16443662517) (lf 16443662517))) (node (node (lf 14161191059) (lf 878297596391964716) (lf 1153055656032239652) (lf 14161191059)) (node (lf 1107989974287171734) (lf 6420241642551826022428) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 2056403) (lf 1062934733606715404) (lf 2056403) (lf 2056403)) (node (lf 3244301) (lf 140754334695542) (lf 3244301) (lf 3244301))) (node (node (lf 972861642219094152) (lf 109956263641123) (lf 8707755023276515573828) (lf 972861642219094152)) (node (lf 106115624304824) (lf 105564391178304) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443580645) (lf 891797948437413910) (lf 16443580645) (lf 16443580645)) (node (lf 3178821) (lf 891789697402585100) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221601413) (lf 89620399390744) (lf 108862657576996) (lf 13221601413)) (node (lf 3154485291) (lf 94567664681004) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162629) (lf 7379562419573154644020) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503521126143666995246) (lf 140754334040102) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1155085) (lf 83571205759000) (lf 134154915053656) (lf 1155085)) (node (lf 11289920812058490978322) (lf 8264916047727113371672) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 122610110881991) (lf 747682759421771784) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986683961) (lf 1130534361642156102) (lf 7986683961) (lf 7986683961))) (node (node (lf 12147925139) (lf 94566321848355) (lf 101160438923312) (lf 12147925139)) (node (lf 106115288604825) (lf 783712105391308828) (lf 106115288604825) (lf 106115288604825)) (node (lf 1843423) (lf 828747553117241358) (lf 1843423) (lf 1843423)) (node (lf 3440925) (lf 129751499767816) (lf 3440925) (lf 3440925))) (node (node (lf 990895282651873428) (lf 123151745384515) (lf 1071965570347958342) (lf 990895282651873428)) (node (lf 11953940561512800755778) (lf 117659019477078) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7449927751) (lf 13154607172) (lf 7449927751) (lf 7449927751)) (node (lf 3293521) (lf 7231862345302922264590) (lf 3293521) (lf 3293521)))) (node (node (node (lf 10134560903) (lf 109962102702152) (lf 130853024677926) (lf 10134560903)) (node (lf 90671650296583557193433100) (lf 900825488254632000) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1071978770662473870) (lf 8855401024664405458996) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129722695761) (lf 134150821412912) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 95118293049477) (lf 963859940924637212) (lf 747687701318516772) (lf 95118293049477)) (node (lf 64325524299813) (lf 8855247886883911794712) (lf 64325524299813) (lf 64325524299813)) (node (lf 6510288983) (lf 1130533257969762312) (lf 6510288983) (lf 6510288983)) (node (lf 3129462) (lf 138005084799056) (lf 3129462) (lf 3129462))) (node (node (lf 5838659603) (lf 900818886352863267) (lf 135247849717808) (lf 5838659603)) (node (lf 2056371) (lf 8855337961075482624028) (lf 2056371) (lf 2056371)) (node (lf 843877) (lf 698140415546802196) (lf 843877) (lf 843877)) (node (lf 3211559) (lf 7305793433487435923464) (lf 3211559) (lf 3211559))) (node (node (lf 1351717) (lf 1080987063388209187) (lf 140753998102608) (lf 1351717)) (node (lf 13490512007) (lf 8264952087519248678956) (lf 13490512007) (lf 13490512007)) (node (lf 7584161895) (lf 16846340214) (lf 7584161895) (lf 7584161895)) (node (lf 3490145) (lf 91269397528596) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597573) (lf 3309935) (lf 1153051256911921172) (lf 1597573)) (node (lf 1368103) (lf 774704907478728732) (lf 1368103) (lf 1368103)) (node (lf 57730333745221) (lf 8855446056262632734764) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726059) (lf 1130534359360454692) (lf 15906726059) (lf 15906726059))) (node (node (lf 110510650499207) (lf 774702701744513048) (lf 135252279214136) (lf 110510650499207)) (node (lf 61026184060967) (lf 131951060025456) (lf 61026184060967) (lf 61026184060967)) (node (lf 16443449555) (lf 963880277192048712) (lf 16443449555) (lf 16443449555)) (node (lf 16577896691) (lf 140754334187576) (lf 16577896691) (lf 16577896691))) (node (node (lf 79724123619464) (lf 13087604812) (lf 9076626836764408348708) (lf 79724123619464)) (node (lf 12416508055) (lf 8855446045267516456984) (lf 12416508055) (lf 12416508055)) (node (lf 761939) (lf 137998104920076) (lf 761939) (lf 761939)) (node (lf 3416479) (lf 1130538761970434152) (lf 3416479) (lf 3416479))) (node (node (lf 48932092846089) (lf 963875879145439267) (lf 1062950674377605176) (lf 48932092846089)) (node (lf 12685058205) (lf 810743601713020974) (lf 12685058205) (lf 12685058205)) (node (lf 1876069) (lf 1130533258775068692) (lf 1876069) (lf 1876069)) (node (lf 3391797) (lf 90169349013516) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409392645) (lf 3473789) (lf 7305658333195195957270) (lf 1409392645)) (node (lf 128105521160359) (lf 117659019640918) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906121) (lf 7896107279136445759534) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057873069) (lf 1130522264866586662) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7379454313395251101828) (lf 107212584878104) (lf 134153707094086) (lf 7379454313395251101828)) (node (lf 62125695688749) (lf 900812294651969560) (lf 62125695688749) (lf 62125695688749)) (node (lf 1098999269854576788) (lf 1080987064193646688) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 974963) (lf 1130538759554515012) (lf 974963) (lf 974963))) (node (node (lf 1220629) (lf 878300894926897196) (lf 7231952430489609371686) (lf 1220629)) (node (lf 4362543157) (lf 774704902915325980) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956932425629850) (lf 1098963530625744908) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178773) (lf 666607517010395144) (lf 3178773) (lf 3178773))) (node (node (lf 972878684850651272) (lf 963880277192015939) (lf 1044942872669454404) (lf 972878684850651272)) (node (lf 140750441906360) (lf 105564391571520) (lf 140750441906360) (lf 140750441906360)) (node (lf 15906676933) (lf 972862741730230294) (lf 15906676933) (lf 15906676933)) (node (lf 3342661) (lf 91268994875406) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 107212853870620) (lf 129753378816036) (lf 1105927)) (node (lf 15772000427) (lf 95667175915566) (lf 15772000427) (lf 15772000427)) (node (lf 59928551661581) (lf 8855301945472603127860) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192058031) (lf 108862053597232) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 42333143932933) (lf 783715955829489692) (lf 134155988795496) (lf 42333143932933)) (node (lf 1466515) (lf 7084333434206809341976) (lf 1466515) (lf 1466515)) (node (lf 135804116164807) (lf 828747552714588168) (lf 135804116164807) (lf 135804116164807)) (node (lf 7047159865) (lf 1130538759688732742) (lf 7047159865) (lf 7047159865))) (node (node (lf 99516071190661) (lf 864786790262095907) (lf 972885277557686320) (lf 99516071190661)) (node (lf 172627352502314) (lf 8264952078723155656732) (lf 172627352502314) (lf 172627352502314)) (node (lf 1585320401323098192) (lf 85221681266702) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3359007) (lf 17180983304) (lf 3359007) (lf 3359007))) (node (node (lf 2342934) (lf 8322121763) (lf 1044953867785797712) (lf 2342934)) (node (lf 11953940561512599404548) (lf 6641611587432091074604) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6912794663) (lf 1269840) (lf 6912794663) (lf 6912794663)) (node (lf 3359063) (lf 9076536752677232869390) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11208351879) (lf 117657408552995) (lf 13153894448) (lf 11208351879)) (node (lf 130303739125925) (lf 1080969473349779520) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192777) (lf 1080962874937835572) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992464) (lf 17181925424) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 774704907479523466) (lf 1008892084880957468) (lf 8560036937906308562980) (lf 774704907479523466)) (node (lf 103916265447589) (lf 7896071238244798824472) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973401625) (lf 1130537656016338952) (lf 5973401625) (lf 5973401625)) (node (lf 17248944352) (lf 17181925456) (lf 17248944352) (lf 17248944352))) (node (node (lf 118207768879251) (lf 98966985867316) (lf 1071984262045827120) (lf 118207768879251)) (node (lf 9224227824150015983770) (lf 1080949679992700956) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 106994141370981130044981282) (lf 738675560972320788) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326247) (lf 9002893888271801679880) (lf 3326247) (lf 3326247))) (node (node (lf 10773348927599370608674) (lf 123158389555296) (lf 1153052362060709992) (lf 10773348927599370608674)) (node (lf 15503777927) (lf 864785691555921964) (lf 15503777927) (lf 15503777927)) (node (lf 132506789404841) (lf 1130494776941264932) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195235) (lf 129752305074196) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 10066984982) (lf 1597575)) (node (lf 1324114368157466630) (lf 900805697045331996) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 48933703852041) (lf 7379508373079091216430) (lf 48933703852041) (lf 48933703852041)) (node (lf 68727060930667) (lf 1130538757407031332) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 84122371432581) (lf 783715955561054232) (lf 118760409858116) (lf 84122371432581)) (node (lf 11142328842871013457958) (lf 6641530511643681980440) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 16443482329) (lf 963880279742267464) (lf 16443482329) (lf 16443482329)) (node (lf 2007157) (lf 138001863278660) (lf 2007157) (lf 2007157))) (node (node (lf 9731948680) (lf 123156577386531) (lf 7969885242734605287460) (lf 9731948680)) (node (lf 16577355943) (lf 810740302372831260) (lf 16577355943) (lf 16577355943)) (node (lf 1810635) (lf 1130511268005314572) (lf 1810635) (lf 1810635)) (node (lf 3547567) (lf 1130537662727225452) (lf 3547567) (lf 3547567))) (node (node (lf 101715094462601) (lf 1008911876090257472) (lf 1153049060304551992) (lf 101715094462601)) (node (lf 1564847) (lf 1080959579355742254) (lf 1564847) (lf 1564847)) (node (lf 7047258149) (lf 140747891441684) (lf 7047258149) (lf 7047258149)) (node (lf 3506491) (lf 129751768203276) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 882787995705966614) (lf 4630683653)) (node (lf 128104447385737) (lf 783720902826508332) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044953874296258696) (lf 1008901980485681198) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1080994218402152620) (lf 1130533259983028262) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1138699) (lf 1008889885857439768) (lf 15570108496) (lf 1138699)) (node (lf 11216124835161333678124) (lf 1080956279747117080) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 65426915254295) (lf 698139315229851656) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880279) (lf 138001997496390) (lf 16577880279) (lf 16577880279))) (node (node (lf 29139004497941) (lf 900814488306475052) (lf 7969876236634862157862) (lf 29139004497941)) (node (lf 12416622761) (lf 774704906136551452) (lf 12416622761) (lf 12416622761)) (node (lf 6510321693) (lf 140747891376140) (lf 6510321693) (lf 6510321693)) (node (lf 3293461) (lf 90169080578056) (lf 3293461) (lf 3293461))) (node (node (lf 1286173) (lf 1008916280780783688) (lf 1107993268392165444) (lf 1286173)) (node (lf 614467) (lf 1080973873006903368) (lf 614467) (lf 614467)) (node (lf 15369543845) (lf 1107970730551590934) (lf 15369543845) (lf 15369543845)) (node (lf 3260743) (lf 9530114062) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4764803079) (lf 94567664214060) (lf 17181212708) (lf 4764803079)) (node (lf 1417261) (lf 95667176308782) (lf 1417261) (lf 1417261)) (node (lf 16040681615) (lf 8265042163909842763828) (lf 16040681615) (lf 16040681615)) (node (lf 1080995317913796782) (lf 118757658394672) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9887797112474035109892) (lf 864780749122306076) (lf 135255768875116) (lf 9887797112474035109892)) (node (lf 31339638579221) (lf 8264925054926368129048) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002144061571270) (lf 1130512367248523272) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056435) (lf 138003205521488) (lf 2056435) (lf 2056435))) (node (node (lf 10537312389) (lf 107214061273134) (lf 108857020432432) (lf 10537312389)) (node (lf 1548443) (lf 864776895462899740) (lf 1548443) (lf 1548443)) (node (lf 141302345490649) (lf 1044920335231418382) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522847) (lf 8707610875103090622472) (lf 3522847) (lf 3522847))) (node (node (lf 303139) (lf 1008923970718318659) (lf 1062977062656868432) (lf 303139)) (node (lf 1630279) (lf 7895990184446622285868) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 15570526312) (lf 15638257831) (lf 15638257831)) (node (lf 3391835) (lf 140747018207246) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13356032135) (lf 123154966773827) (lf 15838576688) (lf 13356032135)) (node (lf 130304812884109) (lf 1008916277358231624) (lf 130304812884109) (lf 130304812884109)) (node (lf 1513271053890756680) (lf 8855337980866691924032) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 141303419363565) (lf 1130512370469748792) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3154239499) (lf 89620667662364) (lf 882795691481890852) (lf 3154239499)) (node (lf 134702591025317) (lf 900803493458673688) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973286937) (lf 140754333794312) (lf 5973286937) (lf 5973286937)) (node (lf 141303352131776) (lf 1071975468972752984) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 14429642899) (lf 963869282075697204) (lf 140753326932016) (lf 14429642899)) (node (lf 4362575901) (lf 963856090486456348) (lf 4362575901) (lf 4362575901)) (node (lf 1876163) (lf 137998641790996) (lf 1876163) (lf 1876163)) (node (lf 3457325) (lf 9002902895471056437256) (lf 3457325) (lf 3457325))) (node (node (lf 99517413531813) (lf 92369178460184) (lf 1153056760912593012) (lf 99517413531813)) (node (lf 48933166964805) (lf 864785694777147436) (lf 48933166964805) (lf 48933166964805)) (node (lf 132506789159081) (lf 1130504672546062372) (lf 132506789159081) (lf 132506789159081)) (node (lf 3178857) (lf 17181081620) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 155655) (lf 3195245) (lf 140747420860436) (lf 155655)) (node (lf 99517413499013) (lf 900803498022076440) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453641) (lf 963864884029259820) (lf 44535120453641) (lf 44535120453641)) (node (lf 1080992019110232232) (lf 972867689868099620) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9740205143286557491204) (lf 10939924604) (lf 107764488110136) (lf 9740205143286557491204)) (node (lf 8707709974640019669132) (lf 131951059927116) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1761491) (lf 105561438388288) (lf 1761491) (lf 1761491)) (node (lf 140753663541480) (lf 1130533261190987832) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 96216999387271) (lf 98967321215011) (lf 1098968476816900132) (lf 96216999387271)) (node (lf 9002857885867424759956) (lf 963853888912982040) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622509721) (lf 10403020812) (lf 123709622509721) (lf 123709622509721)) (node (lf 3219847) (lf 140751985139800) (lf 3219847) (lf 3219847))) (node (node (lf 31337759301653) (lf 1080962877555081268) (lf 882806687403638840) (lf 31337759301653)) (node (lf 4094009373) (lf 810742502201393196) (lf 4094009373) (lf 4094009373)) (node (lf 1892515) (lf 891797948303196180) (lf 1892515) (lf 1892515)) (node (lf 3244337) (lf 140746615816200) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3449251) (lf 738672805482364950) (lf 1597587)) (node (lf 15503581351) (lf 85771571658780) (lf 15503581351) (lf 15503581351)) (node (lf 110514274869385) (lf 810743598760230958) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722466349) (lf 882796796832153638) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 110512261111941) (lf 864780748853870616) (lf 135253084520516) (lf 110512261111941)) (node (lf 855780147877691534) (lf 8264843990133075312664) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14832672917) (lf 117656066375756) (lf 14832672917) (lf 14832672917)) (node (lf 8389566517) (lf 1062957274601717828) (lf 8389566517) (lf 8389566517))) (node (node (lf 3422740499) (lf 11275624572) (lf 8560262117887677497380) (lf 3422740499)) (node (lf 1107989974287270054) (lf 1008898685977493532) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 2056415) (lf 972862741059141644) (lf 2056415) (lf 2056415)) (node (lf 3326217) (lf 140753461534830) (lf 3326217) (lf 3326217))) (node (node (lf 119309428007061) (lf 105564056027200) (lf 891820483728162884) (lf 119309428007061)) (node (lf 175926222979120) (lf 1080962877890625588) (lf 175926222979120) (lf 175926222979120)) (node (lf 7852564517) (lf 85222217875478) (lf 7852564517) (lf 7852564517)) (node (lf 3506497) (lf 9002749775282748817420) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221568645) (lf 3539327) (lf 11006246948) (lf 13221568645)) (node (lf 1044936279962468488) (lf 963864887921655852) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1663115) (lf 963865986091106350) (lf 1663115) (lf 1663115)) (node (lf 7584210991) (lf 1107976778201088038) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624254603) (lf 1080971123154092056) (lf 2097232) (lf 13624254603)) (node (lf 1466419) (lf 7379472332187444281368) (lf 1466419) (lf 1466419)) (node (lf 12618104419557713788950) (lf 16845438984) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7986913337) (lf 1062958374113345606) (lf 7986913337) (lf 7986913337))) (node (node (lf 10268876947) (lf 1080958479508570156) (lf 8707908129171172032550) (lf 10268876947)) (node (lf 106115288703145) (lf 7895990175650529263644) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101304989) (lf 1130493675953225742) (lf 15101304989) (lf 15101304989)) (node (lf 3490073) (lf 108860778528776) (lf 3490073) (lf 3490073))) (node (node (lf 103914386137229) (lf 117653516156995) (lf 1153040265016705092) (lf 103914386137229)) (node (lf 1728707) (lf 11275305036) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 1269808) (lf 7047274567) (lf 7047274567)) (node (lf 3178833) (lf 6125057700878335901710) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4764917767) (lf 105564056191040) (lf 11140726822) (lf 4764917767)) (node (lf 59926672416805) (lf 1008905282241953844) (lf 59926672416805) (lf 59926672416805)) (node (lf 130855441318030) (lf 1080962874132234292) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129856913489) (lf 138004547862576) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 86321394720901) (lf 89620667269148) (lf 135256305746036) (lf 86321394720901)) (node (lf 31339638464533) (lf 810731500911099928) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798001593970114710) (lf 1044920334828765192) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020088509751603462204) (lf 130852286480464) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1677910035) (lf 95668451377198) (lf 129749620490288) (lf 1677910035)) (node (lf 2056383) (lf 900805692481929244) (lf 2056383) (lf 2056383)) (node (lf 140752589668572) (lf 1130537656418992142) (lf 140752589668572) (lf 140752589668572)) (node (lf 3309861) (lf 1071931485487235080) (lf 3309861) (lf 3309861))) (node (node (lf 1368227) (lf 117658683932758) (lf 1099009158747635792) (lf 1368227)) (node (lf 12027736550504384708614) (lf 7379508371979579588652) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781927) (lf 16846274670) (lf 16577781927) (lf 16577781927)) (node (lf 3375457) (lf 1062927584633421838) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138821) (lf 3211631) (lf 1062930883168305172) (lf 1138821)) (node (lf 8412490009117514285188) (lf 1080947483117223960) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933703852101) (lf 8265105209906579554348) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449960491) (lf 1062939682415673380) (lf 7449960491) (lf 7449960491))) (node (node (lf 1188989885655097348) (lf 878287699444989976) (lf 127555697705016) (lf 1188989885655097348)) (node (lf 26941189349391) (lf 117657408864342) (lf 26941189349391) (lf 26941189349391)) (node (lf 14430134419) (lf 8855446067257749012544) (lf 14430134419) (lf 14430134419)) (node (lf 7852679251) (lf 1130537659237564472) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222791) (lf 109964250382408) (lf 7305739405685070168100) (lf 11745222791)) (node (lf 12416606375) (lf 8265105198911463276568) (lf 12416606375) (lf 12416606375)) (node (lf 14564270233) (lf 747682759690207244) (lf 14564270233) (lf 14564270233)) (node (lf 3318163) (lf 1130534363923857512) (lf 3318163) (lf 3318163))) (node (node (lf 48932092846103) (lf 900825483422752832) (lf 891813886658396216) (lf 48932092846103)) (node (lf 12953559213) (lf 1008900885806055468) (lf 12953559213) (lf 12953559213)) (node (lf 1990851) (lf 972862741596012564) (lf 1990851) (lf 1990851)) (node (lf 3277107) (lf 9003074032256896827400) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1409359877) (lf 3391869) (lf 7969732112650693017622) (lf 1409359877)) (node (lf 92919941079177) (lf 105564391735360) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668906181) (lf 8265006131814288850990) (lf 128107668906181) (lf 128107668906181)) (node (lf 68726792233005) (lf 91269867634726) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 110512261243017) (lf 83567984271384) (lf 127556637229126) (lf 110512261243017)) (node (lf 1071961176664227982) (lf 783718704340123672) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098999269854691476) (lf 8855446079352376918102) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16443547829) (lf 1098986071620747332) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013723795) (lf 810742494416699427) (lf 91264834207782) (lf 12013723795)) (node (lf 1107989973884518550) (lf 6641602571436743295004) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1728667) (lf 1130533258238197772) (lf 1728667) (lf 1728667)) (node (lf 3162383) (lf 630578719991365640) (lf 3162383) (lf 3162383))) (node (node (lf 972878684850667668) (lf 109962102145096) (lf 9002902928456405270596) (lf 972878684850667668)) (node (lf 1153027620231151800) (lf 963875884648546368) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241477) (lf 1130512368188047382) (lf 15638241477) (lf 15638241477)) (node (lf 3195205) (lf 1062926485121794060) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074183301) (lf 83572547936280) (lf 11006509092) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 810743600102408238) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 864790089602433076) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194347) (lf 138001057775664) (lf 16175194347) (lf 16175194347))) (node (node (lf 24740957888523) (lf 107212585271320) (lf 135254426697816) (lf 24740957888523)) (node (lf 1482931) (lf 8855211858086892765208) (lf 1482931) (lf 1482931)) (node (lf 135804250415303) (lf 1130494775062216712) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852597337) (lf 1098987171132375110) (lf 7852597337) (lf 7852597337))) (node (node (lf 86321931657349) (lf 94568939749420) (lf 1062950674377408560) (lf 86321931657349)) (node (lf 864792845361676440) (lf 7379508363183486566428) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1827031) (lf 882790748645785614) (lf 1827031) (lf 1827031)) (node (lf 3473693) (lf 130851011411976) (lf 3473693) (lf 3473693))) (node (node (lf 990895282651873420) (lf 123158389325900) (lf 1098987168514834502) (lf 990895282651873420)) (node (lf 11953832472922519257092) (lf 1080987067146436704) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7449927719) (lf 16845930564) (lf 7449927719) (lf 7449927719)) (node (lf 3342673) (lf 7305649321597894688782) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11208302727) (lf 109964250185800) (lf 135251071254566) (lf 11208302727)) (node (lf 90673421238059478307651620) (lf 105562780565568) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 53331750395977) (lf 963869284625989684) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722695729) (lf 138005084799024) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 6346382602072256233604) (lf 963856087936163868) (lf 6789149506826970382372) (lf 6346382602072256233604)) (node (lf 64324987297813) (lf 810731504132325400) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287348761) (lf 1071941932593037320) (lf 53332287348761) (lf 53332287348761)) (node (lf 3129454) (lf 135250333057104) (lf 3129454) (lf 3129454))) (node (node (lf 5838659591) (lf 900818892459933748) (lf 17180524592) (lf 5838659591)) (node (lf 1400987) (lf 900805695703154716) (lf 1400987) (lf 1400987)) (node (lf 876645) (lf 1130485979774369812) (lf 876645) (lf 876645)) (node (lf 3227943) (lf 882780299124572168) (lf 3227943) (lf 3227943))) (node (node (lf 29140078338053) (lf 123153624596515) (lf 8707908156658962727000) (lf 29140078338053)) (node (lf 118210990497927) (lf 8855247897879028072492) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584161865) (lf 2097307) (lf 7584161865) (lf 7584161865)) (node (lf 3514795) (lf 9932505108) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3342703) (lf 1153055654958497812) (lf 1138823)) (node (lf 1324083581831888902) (lf 783712106733486108) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 48933166948361) (lf 1008900882853265452) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943819) (lf 1098968479434702884) (lf 16040943819) (lf 16040943819))) (node (node (lf 92919001325703) (lf 774708756306296856) (lf 17181376568) (lf 92919001325703)) (node (lf 61026184060943) (lf 756690509505986584) (lf 61026184060943) (lf 61026184060943)) (node (lf 14564352149) (lf 1008916274136842312) (lf 14564352149) (lf 14564352149)) (node (lf 16443662515) (lf 891820488761327684) (lf 16443662515) (lf 16443662515))) (node (node (lf 79724123619464) (lf 117659019796566) (lf 7305793448880598712356) (lf 79724123619464)) (node (lf 16577405095) (lf 1008889887736987672) (lf 16577405095) (lf 16577405095)) (node (lf 190221686292554) (lf 828747552983023628) (lf 190221686292554) (lf 190221686292554)) (node (lf 3449251) (lf 140754334580840) (lf 3449251) (lf 3449251))) (node (node (lf 10330573028832560988180) (lf 963875884313002048) (lf 1071957873766563896) (lf 10330573028832560988180)) (node (lf 12684992669) (lf 900815594260594734) (lf 12684992669) (lf 12684992669)) (node (lf 7315726437) (lf 1071941933398343700) (lf 7315726437) (lf 7315726437)) (node (lf 3424565) (lf 9395634188) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483134469) (lf 3506557) (lf 82468741185558) (lf 2483134469)) (node (lf 128104447402121) (lf 123156577779808) (lf 128104447402121) (lf 128104447402121)) (node (lf 1044953874296258756) (lf 8265042160611307880494) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132507057823917) (lf 1044926383417786406) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7379454317793297612932) (lf 963853888912646168) (lf 135253218738246) (lf 7379454317793297612932)) (node (lf 62126769446959) (lf 92369177903128) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 698134917183275016) (lf 1761367) (lf 1761367)) (node (lf 974951) (lf 140750642962500) (lf 974951) (lf 974951))) (node (node (lf 15944596496403) (lf 864785697394393132) (lf 828753596270444582) (lf 15944596496403)) (node (lf 3825639449) (lf 7895981168451274506268) (lf 3825639449) (lf 3825639449)) (node (lf 1810525) (lf 1130537656284774412) (lf 1810525) (lf 1810525)) (node (lf 3195157) (lf 8707529810309797806088) (lf 3195157) (lf 3195157))) (node (node (lf 1286299) (lf 963880284506996808) (lf 1062957271447371844) (lf 1286299)) (node (lf 1597507) (lf 109962437689416) (lf 1597507) (lf 1597507)) (node (lf 15906676901) (lf 1044920335768289302) (lf 15906676901) (lf 15906676901)) (node (lf 3162439) (lf 9529851918) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1006706695) (lf 11275624592) (lf 130852890460196) (lf 1006706695)) (node (lf 11745452171) (lf 963865987433283630) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939107644646129676) (lf 864790092823658548) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175194287) (lf 138001997414448) (lf 16175194287) (lf 16175194287))) (node (node (lf 42334217674757) (lf 878297595318222876) (lf 135255500439656) (lf 42334217674757)) (node (lf 1990835) (lf 7379481339386699038744) (lf 1990835) (lf 1990835)) (node (lf 118211661586583) (lf 1130504670667014152) (lf 118211661586583) (lf 118211661586583)) (node (lf 1693418338862694456) (lf 140750777180230) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 10268876933) (lf 900815593925050414) (lf 1062957271447273520) (lf 10268876933)) (node (lf 1564861) (lf 8855247889082935050268) (lf 1564861) (lf 1564861)) (node (lf 193520556802136) (lf 137998239399950) (lf 193520556802136) (lf 193520556802136)) (node (lf 3408159) (lf 8707601867903835865096) (lf 3408159) (lf 3408159))) (node (node (lf 2342926) (lf 10939760716) (lf 1062968266563715152) (lf 2342926)) (node (lf 15369576645) (lf 7084333445201925619756) (lf 15369576645) (lf 15369576645)) (node (lf 16040927463) (lf 2056272) (lf 16040927463) (lf 16040927463)) (node (lf 3424599) (lf 747675608838094862) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13355835527) (lf 117660831580246) (lf 13288128560) (lf 13355835527)) (node (lf 103915460010125) (lf 105562780958784) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396716473473078755400) (lf 900825483691229248) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 13577312605488510992432) (lf 882806692436803640) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 774704907278172292) (lf 1008913529384468508) (lf 8781397866791225835556) (lf 774704907278172292)) (node (lf 103916265447573) (lf 8265006119719660945432) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510288969) (lf 1107970729612066824) (lf 6510288969) (lf 6510288969)) (node (lf 17248944320) (lf 1044953871208480856) (lf 17248944320) (lf 17248944320))) (node (node (lf 10268893319) (lf 107214463926324) (lf 1099005860212703280) (lf 10268893319)) (node (lf 1548349) (lf 85770229088284) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 1130493676355878932) (lf 1892581) (lf 1892581)) (node (lf 3244331) (lf 891787498379329544) (lf 3244331) (lf 3244331))) (node (node (lf 10773348923200854310916) (lf 131952335093872) (lf 1153055660595642472) (lf 10773348923200854310916)) (node (lf 8486466154191170060422) (lf 7896071249239915102252) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789388489) (lf 90170355744804) (lf 132506789388489) (lf 132506789388489)) (node (lf 3260771) (lf 130851816718356) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 129752439291926) (lf 1204363)) (node (lf 10847144907794593103878) (lf 85771571265564) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874249) (lf 810743595539005486) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129722712141) (lf 140748495478820) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 92918464454789) (lf 810731499300347928) (lf 127556503011396) (lf 92918464454789)) (node (lf 96218744414351) (lf 7084252369413516525592) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832836757) (lf 1008916276016054344) (lf 14832836757) (lf 14832836757)) (node (lf 8389566579) (lf 972885282054144068) (lf 8389566579) (lf 8389566579))) (node (node (lf 9731932296) (lf 123156577935456) (lf 8560181053094384680996) (lf 9731932296)) (node (lf 16577454247) (lf 864783497901375516) (lf 16577454247) (lf 16577454247)) (node (lf 2056413) (lf 891797947766325260) (lf 2056413) (lf 2056413)) (node (lf 3178761) (lf 140754334613612) (lf 3178761) (lf 3178761))) (node (node (lf 119307280507017) (lf 1008913531800387648) (lf 1153051259327840312) (lf 119307280507017)) (node (lf 1581121) (lf 864790095776448564) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 10403102742) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 134149814779916) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3408255) (lf 1044917583902015510) (lf 4630814725)) (node (lf 128105521160329) (lf 810742500590780460) (lf 128105521160329) (lf 128105521160329)) (node (lf 1044953874296242312) (lf 1080959575597350958) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 131957302050988) (lf 1071947981182058534) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 1006739467) (lf 1008889885857701912) (lf 15838576720) (lf 1006739467)) (node (lf 1369155862660497452) (lf 92369178296344) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 65426781003799) (lf 1130484879457419272) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577781975) (lf 972886381565771846) (lf 16577781975) (lf 16577781975))) (node (node (lf 29139004465157) (lf 900827139401121836) (lf 891803991053746214) (lf 29139004465157)) (node (lf 12416622745) (lf 6641611578635998052380) (lf 12416622745) (lf 12416622745)) (node (lf 8389369933) (lf 698140415144149006) (lf 8389369933) (lf 8389369933)) (node (lf 3162391) (lf 91268592222216) (lf 3162391) (lf 3162391))) (node (node (lf 1279055281468375052) (lf 1080973869248479267) (lf 140750642348100) (lf 1279055281468375052)) (node (lf 680003) (lf 109962438082632) (lf 680003) (lf 680003)) (node (lf 9003074085041038983332) (lf 11007123492) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293511) (lf 127552879132686) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1543626759) (lf 107213927612460) (lf 11140464678) (lf 1543626759)) (node (lf 26941055131685) (lf 864790094165835828) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966907023) (lf 8855337974269622157364) (lf 14966907023) (lf 14966907023)) (node (lf 1974385) (lf 138003205521456) (lf 1974385) (lf 1974385))) (node (node (lf 9887797121270128132100) (lf 878307490923020316) (lf 17181802604) (lf 9887797121270128132100)) (node (lf 64325255864371) (lf 8855220865286147522584) (lf 64325255864371) (lf 64325255864371)) (node (lf 8191327264458147414166) (lf 85221278613512) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056427) (lf 127553751547984) (lf 2056427) (lf 2056427))) (node (node (lf 12147990677) (lf 1008901984982138926) (lf 1071965570347876400) (lf 12147990677)) (node (lf 2056381) (lf 7896071240443822080028) (lf 2056381) (lf 2056381)) (node (lf 141302345474265) (lf 1130531059349127182) (lf 141302345474265) (lf 141302345474265)) (node (lf 3178789) (lf 882780298319101960) (lf 3178789) (lf 3178789))) (node (node (lf 319523) (lf 1008923977362178134) (lf 1071984262045827152) (lf 319523)) (node (lf 12027736550504451858498) (lf 8264925065921484406828) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577847527) (lf 16846225512) (lf 16577847527) (lf 16577847527)) (node (lf 3440987) (lf 828740402130911246) (lf 3440987) (lf 3440987)))) (node (node (node (lf 7305658333200028598407) (lf 123158389719136) (lf 15972810800) (lf 7305658333200028598407)) (node (lf 846771849111306380) (lf 1080973871396290632) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12396716473473078755400) (lf 900825486912454720) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 141303419363561) (lf 101165472284728) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3154239495) (lf 107212853706780) (lf 891802890870849572) (lf 3154239495)) (node (lf 134702591025301) (lf 7896107267041817853976) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101272279) (lf 698136016963354636) (lf 15101272279) (lf 15101272279)) (node (lf 141303352131776) (lf 1130534362850115672) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 14429642887) (lf 1008905279020367907) (lf 1108016358136594480) (lf 14429642887)) (node (lf 8389140541) (lf 8855446047466539712540) (lf 8389140541) (lf 8389140541)) (node (lf 1876131) (lf 828747553519894548) (lf 1876131) (lf 1876131)) (node (lf 3506477) (lf 972852292208951304) (lf 3506477) (lf 3506477))) (node (node (lf 95119098552453) (lf 774702708455473176) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259987013) (lf 900814488574951468) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080992019110461640) (lf 882795697320525860) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3211625) (lf 738671705970737172) (lf 3211625) (lf 3211625)))))))
set_option maxRecDepth 524288 in
private def p40272 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf0c2149330a6fb16142c38028a6974d2c3df537b878616ac026842507b54dae2d7936aa6f3135429a5285878617642149284a6ef182c33285cd0c994dd62e683e2a6e701749a8431d863a0c7c1ba53718ada4b129b7c5db084a4db62d78604a6b7000c080408f83be016c9ad408d811a0004047536b884a17fa9b4c0cd023d4d9e2ea92c4a6cb0ee49af5363821604729b0c74b0ead4b36230811c8f5f4b343d7535f80660f4a9aec1df26b7174c10e535983be175410e52d783be062c96b808ca6af0a4c10d53558e4e4d4e3cf87c125c94d461dd85d109720f929a7c48709cd4d3693487b889cb13943ba534b8fca1dca9a4c7030f594d1e95487fca68b0a5410d5343877216941e944e58f3e1f041f144e389c6148c27252878a064a1a7d2c031005a3e929a0c5d109820f9299fc80301161c963f28724a67b067c99dc06d016d0cb62f2807107ed0cae195836106594ce6020811322d14cde2d6860481eb077407a474383be1d0a99ac76f0e67207c39953338b1e160c998c4d107ed4cbe00681808e871724032821c861b204c3a14309861a0d64184532d8dda4cae90881d4a653153c1f484dca64f15142a58562a64b054c2a484ae8acf15342b353239ffa315c1c48be49ffb0dfc1bc837b17e13d46874905d05de3ff279ecf331ea20bbc79e532183ca012c10546438a8a142c2b1463f8c8615e431f531f906a1df640e877ca63b15240e54499893214d298dc0c301dd4c6634a86b0a62f1a542dc86b0a62b15142b15313873a0c92988c59100514c3e0948180a61b15dc2bc865ca617149c23241cf836e073a402c79f10094c2638187fc83ef077401b826b03ed073e2a481cea60f057c183530581860442981c54f0a6945a606180f2a2cb459c8b4866122c94c060a592faa5ff0e6c93852fd8a321474231456b8a8a03e22b4c56b0a3215a297dc54924094be6140828904a603c297bc6c10646137a97ac1b7039d4bce1cd865ca5e3030c07852ef837606dc07852ed83d2094c01452c580ba4b12975d20d069a058a974c39b07594b9e084811c8f6f1c7c381c7030f6e0f8a244c4890d354b962ea83e387760f8a971c051095d4b862948464a5bf0eec03483e4a5bb0b3c1ba52db86ba0dbc13f52d983ce178c2c952d7843a4b56910871ea567101c95952d38a9a1192968c2330bc601bc11552cf81121d863b092cd90561c823c3c81f0f0d4b2e2f8821b259348843fe47cd8fca1f3295fc8290f054ace95992bf01114b1e95487c6a58b0eec1f192c381124b063db92bf90521c7a95eceed25771b0c77852b9883e101466e52b784a20a9a6ccce8f05ce366295ac06b08c91a662c986dd0d3214d2959c1df0ed60872958c5b30cfa18e2957c42f0bfd20be2eb860083f7077492f81fa8e2b20bc38a92ad8fd2155a955c37d0745209641986d70e2f1c5c41243d187720f421efc3bb07bd4aa641487b6a54f07740fb52a580da02ca951c4950a694a86035807108c94a7e1c286e0a53b175c2ff529b8772166c20883d0a5331cb43b140f98a9a158a07ac2e70b3a00ec0fc400f81ea003c07c5293a526155a374c6b90dd14a5e1c4862f0dc94a562ac9293874a4a463f687ef0f4d1c1e26383b5a4c61d621d9c1e5008a16ec17e8239042102ee1da8357076502e605d800d01711c1600587070e094a3e06380f2a51b1564945c6ef2513483c3f347eb83321fac3a2c8270e891cf62ce81f68e1f1c3c39e5287890e1382942c4cf07ed4a0e16b8374a5030b3c193527f86fe0e926b1c3c103ca014c014473790561cda406c829101935866b18d610a6949f63b487fea4eb16f402983da8f671f943d9476990561d82389c7130ed1032e0dd80ca8e3b1d742ac871d0fe11d5693a8754a4f7191415652798fce156293bc397039949d641e87e6a4e705740a5802882af051c0ab8028a4e3094415641cd8a920732937d2650ab149b61c883b0a4d71ec4396c81f0e5949860db92608e77204c39d4809903e2022934c82b0f5d002600480010b4218cc1e88809103e1ec23eac83d0fa9499e3a587e88ef720c43bd5265a42e1fa23ecc7ef0fb1498e38b87d6a4c30e440e7525f8f661f943b3525d8f5e20ac3ff525b8d4e0e1437148198c2218ea33cc8190cf1496612882a8a4af17642ff46098b5a1ac42c185fe8c0f181c2bb860890771c6c41b481b819a186c9244819907620f440c47198e32206a91cc38724714956907882ca4a720fc928d217248d493e1c783aca48f0e0c923524d8692482a158c32f06d20ac2925c1e903d60dd2924c2510509491e2a186a70dc5491691683a2a4871e8c3a5c8310e9549060fe839304fd1e564188794a47f0f141e38534a47b04d434e84aea477189413852398a8618943725237859e48ca91ac37f06fa2dba919c25107260dd2918c543038148be19a86a707421b84916d2170f4548ae19c833515c948a61ca81512409489e2a186e2a44b05640da52238ebe4886414876aa43f1d441d3521d908e0e843d4c71d0f511fce38187f30ae91e0640e8780a43704a40145219890e12ba90bc831105d48563d09213907a1d52908c8450eb71fbc3ad520f907a20ea906c34724170e341d6520987260a02903c3a50ea320ec41e87a08e371c6c3a841cd836e054c0e65205836e0732901c53d06fa0702900c0af036947fe30c836f0a69) (ReplayFast.packedGroup 6 0x412c82987cf8b3617c23bad10121da44140308667053611f410d87750f9d50662f083f6a82b01b4a0a93ef209d505e7e884051f9d505682783f70aee0f6ca09d0530822412aa06cfd108223f32414d23b00da5034414940ea823171c33983e3258f4b1c23e4829a09e20a482482332805503e05b819d2091503626d940ba0a64144364905aa257414c20d9050a22b19cc335912aa223444488a86c9222550269a59358a7f3113c94d523b80da48ec05b933d03364fac40f846727aa4fd42eb93f90c0619fc82e53f98b5e12b291dc06d24764fe411b881f2805501e01a9405889e0f3aa01cfb3209a4114a00d04727ff018c9d85385a70a4b929fcd23b209e4fac0cf93f927f54ff62da83daa7f73ecc829904d208e4ace03185c70ce64aca9fcc4db27ef414c365905aa7e719cc3389128a7d7414436a9052a47701b49f5819f261e01b49f993eb033e48ea9fac5230a56119291dc81f08ce175c8ff8181026248ea9f9d04f00da0cc412193f1904e4fbe829840520994fae198806d209e4fac40f93eda0a2100c82653eb8486209c41453df81c200a29eec6f301754ede41f921724714cd60809335043520a6414911d080a449a9d8d2e50baa0a4c9c2c7c10eea086a9a0c67f0c0d4bde2f1822aa5974b2c88e83fb22314b2e2078403222d4ace1f187bb0f96440e23e85510a253ffe7ff8fc92202018c33685c707c6440c3dc923724d24f7487e52b1a1fe19cc88f52af8ce20bac576523b8bfe144c3e985ad0a8a12ca8ffc67f0a2620f62a2856690631cec005482ba7721932414c41b0806447a413c5e907ed207e2ed83f6831306249c2481d8ba64aca409c5e725ed1fee21393de843f018410f47f98b924b2a3fbc59727611fbe30892b08fdb1b7c8ff47e5871248ea3f1c057277d1f8633293b68fbb016c9ab47db87764d0239ec1dd0e791f4e2d792ae83eb07740fa41f383ba07ca0fcc1dd03f10f361dc83cc879f0ee41e743d587720f5210bc1df042d0f961dd83e48437077c10d421983be08621f3c3bb07cd1eae20a93dc8ebb1eac3ae47538f561d4a3cdc7ef0f351e7e3f787ec8e8f1fbc3a347778f3e1dda388c79f0e211c9e3cf872688871f94221470d8fca1c323dfc7e50f7d1f1640e87c48f2f209c3cb479390621e4a3c7c8310f1d1e7641e879c8e17204c385424f903e093a3e5c81f0f951e36415878c8e5720ac395479190521e423c5c8290f151c0641487008aeb1fec2ba47d18ff215d23e1c7f70ae9145e3f185168f3b1f6c28b479b8fc2145a3c9c7dd0a2d12163e984848f231f4424244438f86110a1aac79d06a91e3e3cd8354859b1e44166478d8f1a0b323c5c78b05991dde3c982cc8e171e3c166424f8eee093a005c70b00151c26384800a8e031c04005470d8e1a002a388c71100154c760db931ca6eb018c9ba53e989fe4c9a999c07b26654d660349358865b0f0c196537388164dca968c1e725a1122636e848883ef168c0fb52e580d24b929f3c39b249d04ce0dc81328d371b7434d425b83d2096a115c1e7045507260db81c8839706dc0e541d1836e0742109c1e5042508460f28210841b0794106420f83ca083a30cc6df0c310fde1e183f68417079410552278716489a1edc3c107b5136e2f284daa4eb0f0493a53e580c601a47e353e386d20d8c19353e18052161411542898ade1932141c28306b60a229efc047078616e41ed53dd807a4f029edc10b02354f6621583c3099e0cb29ebc6110c714f5628c851d08c948de2da938285470e7491b42a183ce4b4415082a3061d0bde1d582f68eeb1e7c3ba430f861e0dd29e9c5df0d814b2e0ef82950cd24b2a9e8d2c90be14f3e0238431267913962e384e4a79b4d1c2f853c3a62e0b6c0a044a787764f0a24cc4a709314f2e0ef829b04350f4e1dc83d2a6bf0ee42cd935e843b077c10e47b78b8e1eda9e4c5c707c54f1e2b785f0a78b00bc0c9808aa78712ec1f2534583be4d129e0c3b90b360f4a3efc4c30faf145c3eb88270fbd4efe2e49356a77b166c2e186690be11dae414876b0e85201639388050be14eee4028726a76319bc2f85379824206240b8533183464ec2408d2d50109136626c9378901f01ec9984807892e14d222fc45f0a69136e1e1807b09b60fda3fac5cb0c1619342ba880f10561fd210fc2930baa077c4038811103e1dbc10f48078c161994326446b9056201a233c4670a4a11aa397c8290e5d4ee640f8810a76f09a42d0845527014ed695f82bea75f175403481df052a4eba9c6c1df27194ece0d293b1808602da9d7c60b0436205e32687750f3e205a9d6c0bd02014eae134845501bd4ea608580b88f3320f43cc8354a6d7176c9b553a783be0a4c04692d5042d4d5e0ef9356a74b1a5436053a38b56184433d863ca74315b41f1539f8e4e1e7c3e083e187760f829a9c06926a64d6225ac19b016d12c6258851b09694e761758a02a6a301a49a85353a6a61dd29cdc38f04fd4e662d693978cfe20ba9cac3e32727040439987baa72314ac29284dca71f0da415342598c02164c12c865105594e3610d82c3257f4afc3b5538b8baa01a4272538987320c941ac83aca70f177411b936d88664db29c2c03d02420f4c0b887ad0e7f20a439f5383878201341ed42f785ee0d3a9a8d35126964d729aad35501154e063058632a6ff04840b853318bb6)) (q (ReplayFast.packedGroup 6 0x17441f187bb0f7a4ee41869053086a177418a90510456503c80c86c505164de482c905d1fd616b40d182f70c020a84823868120ae4ddc82a505380c60fe418b905b0ba20f8c3dc926920a6446c361905120b210c4825859b094a0f4c01e8feaa0930be41ee9029043e412488f843520a21b4c3669108a23f412482986cb0da2416c8939058a23b14a42998464a21f4d349ba510387ba119a815c5810c710be6814821f223e440c88e83c90bd640ac7018e05086e443c0d48233062e448c3619121224a119c15082f907560d3a887d10f0d961b448919121224f179c9d2511fa3fe49ac826511da24e447c21a911ca24f10ac2169126a05740ac10f511ba236414a957d027089e445a935c21f085a414a8ffd0290bd6446e9f586c9062e416a87ec9b50f9d40a67d990452052087c1fc9400a1eb168405f803904d2037c93583d0a053411410f91ff043e40a488d502b88564142814d04f043e0fe49f590fd20a6172436486cf205240ac87a90ed24421ff43e7904aa477175c2d5867b0c0147fe216904ca257113494d511ba0a210ac8265119a536445ea0f8478a207445c2159102a22f44742139118a213442423350fd843e109c88f86c90d9e43f489151138b561802884d05b204a4162882c54d0c85440e2189116a1fb44848128466a1eb172487e87cf0ed61ff2819c4fb09da282a818d0ed0ce643d2814c5c900c21b2436790290b3640ac2f887fd205f488410e502b8cce19cc8829109204a441a814d02b0632446a7c9c3e30cce4f324dac7fd0eeb4aa4972421f9f6626d4037923b258e26d4037923b255e413c3ba923b043e26d47c9806f104e08cc814904ca05b05340995029a09e40a49fd9049031e4142814caff09764fec828502780724fe2812c69527a53e4e0378827204a02dc02380411f254096818806f104e40b42e3806307c61eec3e582332052409c3399102936b3ecc82289b5043e50024dac9b525924132415d25d079915be3fc876f0ade20aa4dacfb3136a087ca014fd1a05e17c24dac21f24761dd4827807128323f4405b802b008e01040219019204a017c829904502ce05ac7ca904b03be26d405f9112a04b017c45590451f2a415ca0d80bf05361cc40804fd5956a05ac5dc4fd1a09e1dd410f807128320fdc2e08fd11faa411402f904720a6415c825859b0ff13f5682787752476087c038941907ee17047e88fd3013e4efa7e9ca0702d629ea7e8d031204a40cc030829b0cce086c3b7922127721ff49e3864c9f9b08dc05b421f843e44ac8278fd125924acc7e64fd1a82e3f44a06832d09423f543618fd2843f48ec10f91ff00de4b1e11b92af816e010408d80b8a3ff087c03793f1209d43c6a108100843f48ec8ff93ed27ca413c95783fb043e4b1c878421f8172046c8279425208e4db491b85d720aa087c82b52afa7ca41328ffd3ed047e4124827877527ca4fb411f923b22564e7408d9019284a411c25084a3246e119c8ff905906123fac82a8187255d4e7680c823f284a1284251830920923fac82c818727394fb682793e527dd4cd61499334a7cb01c440f83f70aee413ca09804707b54e862ec8604a257413c9f68071103e44aa91dcfb3274248ec9f28041286e502c054809127ee500aa05d42f281550de020904d00c6413c82990470b8e19cc1f192a90ffa1f3c2f8902f209550d61c89204a86700f49a153f78bba08aca118466a05f16541ed5029a05e40a436a9030a74301c4196881f274206a49fb9048a74301c440f93a0a847195c303523ba09e48eca1154318cfe17faa17c23700de02d2a16c5d9274950ae0f38028a853079c014942785aa04ca9f2cf95209e4f94a11904b089e509a889d11327f1509e08d8a78a847508ca12d04d07f6412aa11c071103e504aa10c7330e114d269a683e49f273e4c818902d2056171c031803926924fe2a0fc7cb0f614f9691d93e5034a06a4250811b061229848248feb05d64162a0ec3db0b7212baa0dc06103be3fac7ca9019024200d4a0ac0bf0e094f969f2923b02361dd453d940fa09a414425d9018a81741149a9904ca7d7414c36a9048a7cb011c03883f7277f15dc1ed53a1865a502a964c071103d4b1e23385d726d948ee91d92b3808e3f2291dd04f247601c49f7523ba09e48ec9f752b19c06381429a523b8eea413c1968827065606a489542b1873a0ac2880d269079d43fe22783d09f9f4e841e847758eea01b487f881f22013f367e783fb1f99444e38087aca1ff43fc3bac06d0eea44460088180a1ff43fc880c775008e010c0cf93d527ea12b287fc775002201b40c084db033a067c9f59110a1f749743e750f5a5921f3a879c7cf0b3600f4877c7ff1f9749a41e94775a47601b4a07806d0eea207c91d904f046e08fc8778fcb21f6443c03093b107f644347e4c5af07b53f1e2a68512905313b427d8afe8f9b111c2344775a47601b48278829033e4cf405981810252505408d87750f9a08cc7e5911321f64acc88747cda09e144c2a887cd1f923f447e78fc70ce64b1c9724fc99f9211f43e39221255243cc88f92e521e943ce87690f327ca4f22876c061277d3ffe2e4821a9f934ac4339935321e91f3687690ff25ca3ffc9634775a09e0fdc41394190b8215dc289855107b61dd47e48fd11f9a44543e7847d0f9a200a3bac5510eea445423e87cb1002) (q (ReplayFast.packedGroup 6 0x3ec23655a5890e153c1f485012652137c996c6b302ca4cb2ad1c2210555568608483f308cd567e06680fb02355676049811cab370d6ca8d55998152047a157c34504460902155c2af06c60aaaacbc153263955ee1ca957aaa37042c32b82aca52f14e4a8d9296ab2b1acc193559382a612b2ac8c2212b1f4f8c15455638f52145aa8fc547245148be3a886ec8f2f151ca8f425f8d4e18bcab1922f105a20cc3cc879704bd56361cd82a8ab1714ec92d55898286561e2478132ab0b146c270558387220732ac0c4db104e0c9aabfc17b065155f622380caaaf705440e45527826a549aabcc39b249955de29f86e4aaeb151c07c42ff85fe1ac233cc2b50cf155ce4129226aae31b5ca7f86ecaadf48440ec527b81f649eaab6c5470acd55aeab1883b038953c62a294f0a5f70e4497d42f186a60bc2ab4c2210551559e353929e8eff1dfc38d81c4aacb093415a8270aac718bc29f86e6aac314fc94b425f86a6097c178555f8cae042c2345549888e5522aaec2252625556e31b86350b25556634e92269f670e647d9555784a2555608582a6aaa70d041d6555183fa0b441815533872e03ac0e48143029e024405492ed2a65552e074954aaa9f07f4181554d8c8e1bbaaa5c0e30051552608280caaa8f07f41205545859e0c1aaa1c79b106d55063598165065554fe91686e4aa7b16e41ed5537872e54daa9dc657055154e635c86ecaa6f151ca74553381d654caa9ac82d24b554ce0e4828504fe053ca98c5b7042154be1c585430c361b92a96c1fd060954ae1c794faaa53496c5a755278d3a0c1aa92c50701f1548e0ac8306aa431514a8fc50d01f1547603a80288cf3191c33c55198a8e5462a8dc8370f3e154aa77c06b047253ba33cc6790ddd54663798566aa2f4c7c13755158dda48440eb5513827a0702a88d21724b5543e185950d86d20a02a85c3ad2a130d8c140550782be4812a82c62f1705540e92a86e2aa031b5ca7fc717108153f62408792a9f70e6c1d854f987360ab2a7bc547286953d629184aaa9e70b8c13954f18a9653c22b2c50d0a8a1592a78c4ff0ac953be02280b68fb31f6442254ed8b760832a75c8330e2e1b6aa74c0eb25e9539e13f94e584aa18e2905c3990676482aa71c04f041553860ec86ed29bf0594930c6b3065140d611082a69eb3151c9304f3b8a8e4bd279cd0351e7601a40338f389e7740d47ac80651e7540d602c805b00ba40d2960c05b0816175404592c107c953762d4944ca9b7066c98754d98b62011410754d7a59210b40bd80b6a59310b496454d580ae0212a69c191289653463b0808ca43701cc90d54cf8baa086aa66d2cf2899532e01892cf295d53262e4805b0439531e2e4859d0ce617c2a62c03328d5448603a9120a05f40bc38f54bb805e52eaa61c04b041d530617381f2a97f169c1778085297b1d840fc5483809e520a8ffc5a923fd52ee20b83d2a97316f402993eea96f0a8c11554b5809e16ec1808210a967166ca3354b194fe0fa454654af8b3a5132a56c59b2957519c04454a987324932a53c787057d52962e3840d0062528e2ce8804a94300cc045549f8b3a170c334943128995276016949b80ae0222a4cc4d10846209aa4bc02d0b86199c402c8050111525626684cb0a691d963b281f8a9270a6c7ff5491832a02327c9c5c31f25523e2d492a704ba45a2a46c05327e1522e13282bea913169ca2653f184624fc2a30c5af28c1117e22d845ea68b173c9a2548788f252163e58722a90708ec2d8948185f60842a3dc2e928f551fe2d685fea8fb16a41e8547b8b4e07e2a3cc2e7174143fe2d490fea8ef173401692c4a8eb0b3c19447718e761dc2a39c5af28e310bc302546f811251b696a821aa8d7519c04554698bb610a430254679f961c82a32c5dd0c09518e03c93f0a8c310941ed545f8bd208aaa2ec3f90c0909de17a8276a8b701bc05b54598ce610142f854578e021ca406f52a5833e4a92a2ac3992419514e2278bb6a8a30f4492e85f0a89f01ac089819f0165513601b8265254d512e01e944985ce07e2a23c435008a08f499e54458b760842a21c2cf073a0ca2a20c51909c150fe1c99248a87b16c421685db0c0950ee0ba8132a87301b40ce80b6a86f08f4022806f27e150c63b487ff0be14c0e2439302a84300fc2d483d305ce506e3da871303f1505e01f85a91f95504e13293f6a81f01a42ea9344a81b1dd43af540b936a17c2a01c41527ed09de13b820aa803122c09953fb8bae50c23b2c7650e7605029fcc04505054fde2d492a724be0f4a9f8c5dd0b624fbe11582110546083a9f6c5bd04214fae1c783ad06c60a129f2c5bd041d4f367e587b8a78f01c421680b4a73b011c21980b4a6ef0cc4195534da1de1f3a963c03f0b3a17c43ff8769254e49ae12e9338a3ff00fc1e950318b9240c2893c5d500d20a549c25125807a0f3a891c5e9021608aa7e8c5c7080a0f8c95487fd1fa1448615292f6a1f743ec8134807893e201a253c067094d3ece1a183ac843f087c7d9511f89f611f288dc399075d442601c844f1f9d414e2ab87930fd13f3e23c87c90f8e49a49548fcea0a3018c9ba8297272541261678302a053179c115501985ae12223dec2ad06d2095c014813305f3148c295846885ef04cc014421fa05201bc10f83f905f20f74031904904660c5c6df8dc120b6) (ReplayFast.packedGroup 6 0x2b3c09b80830e1933ae0c1817b010a01646d847ed8bd2362c29085290a6614bc3f6835d06ca0dac34182350b5e17f440f8e7f0606164c17381910d7a55fc561468b99a20d741b78285040a202c6f286651dc6148429485330a5e1fb40158d0b196e168c953875f244233ac3458d0f1267016c9a2468b8c16199468585a300564a9c3b188090c661da43ff875f0e7e383c69485dd046a574c68b8d0b03ba004c00a835d06d601442d78d010606164c173868b12662f5432587f29c1f170c2f883f9083210342108d1b1a3e349c0289499104e340468284b700b206149bf4ceb86ba0dbc142895d172233ac6874cd19a0e0814023835d06de0a144058de50cca182c7718cd10b4607dc3b188092ba618ca696c297057d334602381bb1bfe11545ed8b8b052e027c0888d4491af11541ea480b9016379242fc5dd0455202e0dd81b91ac60814022802b06ba0dbc142860b0cca235c4058cb710be343c11585c10bba5704694480b8cca09a466884550b421f845ed8c0b10160a543d983d119d633342098e2e99d708ac2ee868299a309a466c895d1c4e08ac2f485dd1d2e3a8c02e840d0b2e525c74d495d852a2e1246bc665009e01140dd81b91ac600ac46b826912ba33646c18cd11c4e0a542e7805b057e4afc10d4cd1837606e46b1822d046239dc75181910b8625943fb93bb0119259620f8e9a92bb11542d087e1101625663d983d491af19943058045196e217c68782311a52170cae0485f852a173c02d8817043508161ae836f050a06e41b281bb040a217c0f281ed1ac61c0c66880290786383c46b82692b8e34c468d8d1f1a1e57141548665052a34a44b2823d0bfa32dc200895891af0f0c1b781b706ca34b478c8ea71d8e33ac1548e3b052a257406c88d699d7173401c822f046233ac784840100ba022433493bb0f9d383e6f0835d06de0a140dd81b910be576c0f2802919a207b410283652b8e0aa4a1593b090bf08141ae836f050a06e41b281bb1cca3b8caed885f0552079c01483c12ba60f0469695d11d4d217e77195db037206ec49693b128563c647078295006e38ec0f3802910be572c784542b925a576c29981b90a5206ec2288ee708c60a541e1942b1c5d4ec649681b9037634b469882951a1e079c01483c12ba53b8e77195c31a593b8e13282691c1d35866b08297052638fa6b0c5330a5214842978d49052a3582732c35d06de0a147328ee31a2508161ae836f050a08147328d1319a23b8e6fb826b2bb6114472c4cd19a2639941ae836f050a06e40dd81e51ac61c0c0148e51078611542d080391caa21cc77189b307a202b43da8cd10e4e573a771c3ff0802398411e8cd0840b0d741b7828503720d940dd95c91dc6081415395d903ca358c38180290786578c6878cff1a36347c03093b107fe1004694823d196d578e13495e7125957661b2835d06de0a14ae48205054e3b8c0dc81bb2bc609a4aec892d00520f04af3d5db08aa579671382931a9d578e6878cff1a160a4c133892cabb33b8c134835d06de0a1477182052b9224042bf85330a521194aed95d92ba557761e184648e0706e40dd95dc840b3b8c1ae836f050a572423081b90376081413495db2ba611441e08d631c5e3aec014904f0baa01a42bf81f707b61d7c1fc8702840b06e40dd8d230ce2578c68582672bb6574c1e080290b2215fc2c3858d1202251c1ed8657040a02b408855e388c2347c69181b9037607946b180291a36574c1fd891513a626cc32b85fd022202b421d55e1815a17f421d55dfa5aa0222aeec20f03ca15f401455db837206ec4a089430051574eae98451089a346aae9cd2308aa3a6a771c35d06de0a14ae481b9037634b471d8ee3005207942bf8e0f04ca2404ae98ea72bb23b1c2ea8d2d03ca383c1328901006e15fc1ed83f910b64b140568ceaabb30f6c21384250489574e1ae836f050a07947078d2d04ca57444a04ee386ba0dbc14295c91a5a0f047538ee32ba6383a771ce3b07863b1c2ea83c11d4e00e42be820f1dc63c2411e8ceb08024b12771ce3b07863b1c03485d507823a9c1ff859b1dc61efc1f14ee38baa200ca2c8ee2abab49a49a155c9837206ec0f3802907820f0c2be95c91a5a3a9c76380392baa383c107822f046233ac78484192baf171c96255d587823a9cae9c265128657462278ee2ab970f0475385a904ca00e41e18ec7120608dc67584012b95217e42f83c31d8e0f0475383ff0e7a24fc4818767015a1c9467595cf80ba0222ae4d5c92b8d5736a18873cab930f0413389432b92346c2268d22ab930f04ae455cb80ba5332ae3c57d07860f04ae382691286572622a84511d35571e68d8d1f1a161684107822f046232dc6948033083219bc2e3934cab8b34c4696859706ba0dbc1428d1303720d940dd8d0f05520a5449682671a1607946b180291a360f0c68f806907fe1fe2496c1b9037624b44958028ab87099c68555c1837606e46b18d1b008a013c65b8d01083243caadfc16b03a552e62f4807d2971083617e820cab7b03640e155bb84420d1412355b982b20d2c0d842058bfa09140f28029040a164aadbc53b248a1b9230bc6df0c2e14d2adac1e903ce0a9aad9c53d2a2556c629e8792ab5f121c28084acab5b095c15645258a56149427055ab83ae1d563aa8556ab53140cac955a7a41e484c37781d70c8a)))) (q (q (ReplayFast.packedGroup 6 0x17402b8f231da611846b44813837606e46b184a910263a4c69e8e1f1ada5344a57481389521a540dd81b91ac616d41ae836b0d620c0c31f865f0cfa204c679808d1adb06340c983191ad933ce2e187210e4a1cdc40185f10b3a342c6ba802d03264f0c09083191b45204e6988e131b2e52bc0c994d085ff14842978e771d5e0bfc75945ed89d200241e486d50d9e1b242f685210a5e33546798cf705ff16cc34a82ff095917b66e386c90d9e13a4019910126be1eb493492a90ffe4ef42f687cf0ce6447c78c881300ba43d427a808a9027204c767511f80b602222f6cdc722024d7c93487ff277a1ec43e586c9079213a4290852f0b8e17242f684ab223e204e294852f1da638ac34a8812a23f3c6488f808ca20300cca5950f580ba0f9278ccd231dce52742308d549e13184496c4ee3837213440c04ec7837206ec2c793109d4f017473dc195011538ee0dc81bb26f935362c0864099d70224668d1010e4125262d588d78cf617fa42ec5af085e51923f6c5bb096500260048dc68fc3113c522400980123782102c059030a021209bc0bf01bd00261ae836f050a08140048137198a1f840238dcd04d233423f0c02b06ba0dac65b8047008a010c68d8ee31a161fb469485d70fc2574c42e8435266e028c11f8ac91a2e0c0c19b8be890bb148429784ac8fdb1cf43b387b32256348a09bc1371a0d083602e866f0b2e10342e3880483ef0c5473d4137826e09a40408009040a00ac1ae836f050a07dc10684512ba63b7c75d8053209e0774a57875f0ece1c9423081191aaa015c42e94d4841b09a4040835d06de0a141064633883e118476141f7826e09a4040820506ba0dbc14281f7041b047c52241f780ba1144ae98edf00a619bca52904e826f09a4004820500560d741b78285036e0dac0fb81ed03ba168ca26875f0ece1c94319820d07760174a6680850802101c74d8eeb00a20c2c6c582ef165e2fa406881370e01083631985a3289a1d9c39287630e5a1d7c0ee85d704d20204015835d06de0a1446b820d010a217408c84610fda19fc76b485d805606dc5228a1510ba1144ae980d100a21c0409b8d8a841b001402b820c91af168ca2687670e4a1d8c3968269299a5274002820d81be114410647ed8b4651343b387b300561fb43e988d71d2d1fb6290852f1d7e105c9718e968c67168ca2687630e5a09a4015863301be0014a6683f90b5a09a4040835d06de0a14522811908c24fec77984071dad18ce01595d300a211442d1944d0ece1c942508d8b1db6064c04694d5081608366aa84611d7507de0048205037206ec0fb820d0c66358c02785b1040608ec3f0836506d61ac434a83268fc3148429784b28c6709a41ae836f050a25248278671181619fc70f42bb87a21ebc044420d84d200241ae836f050a08345c98e1f0cfe2e4412cc62317150836004835d06de0a140dc81bb1ac616c413482ba83ef09a4004820506ba0dbc14281b9037607dc10682591ac616c415dcb8b272e115475b42598bae08ac145833104d20d741b587ed1c3e1c8c9cc8787060a0aec19a8b86841b07dc0048269010208141ae836f050a08c410687ed0e4611843e5904f1c0619c4228840708f107de0fb8231046a37ea0fbc0090bae09a41028013002a0d741b7828506ca448411586330b6207dc2c482588c674484040820d86ba0dbc1428119209e114452241f7a242175c00a81b90376358c2d892d903ee353473b845528ba43d20fbc36b0a5e0c5c106869a80130dbc319828b040a0d741428009005633ac33281f7196e011c0228d1b1dc6342c2d082bf254e11ae3b4878483ef199413482bf0f0a11ac3b487e103ee383e7078053008e3322707ccd9008a37fa675cd3119de09a40238eab19a311543c4cb8b013e2912004c36f06ca18cc154828b040a00ac0048ee319a2168c95387630f0e0afc33286711dcd00261b783650c660aa4102835d050a013c0dd81b91ac60a2c015800919d6199471d8e0f04d20afc3c2878908d61c943f080851b0606140c88e659b560c5473b4e3b8cca06ec0dc8d6301121c8439192690f0e38ea675cd311d5609a422a8221171500260dd81b91ac600146758009011a1c8439192690e561e1c7328d3127563aaa732c6651c770afc1348d1b0b42574c1e8400980b201740dd81b91ac6060c71d80090302399418a8d87032239ea732c05900120c5473284d1032206546c740098cca182c68280091b553996332860b1a2e39dc004c26908aa002271dc0591b2e36e40c883151d1133ae0028e0f19d63aac2098ee69c1f346c2098d2299d7199413482bf0f0a1cacae980de99a300ac7718d0b1c26199415f87850f1211ac39587250fc237fc0288d751016021400280df12931144827480b832206146fd83151b4518ce40586331b7d1fb601585330a52148429787ed0112023402e8059032a4ac46d1880f1c0d1fb6771802b0a6614a4290852f07f21fb4042805d00b24ac46d1882702f6413c2288ac88fdb06440ca818b1aea381c6d18051101e37fc2008e028d174eec044463399a23314345880b1bca182c77186650b4607dc3b188090c6611443c38767057e0a546e195d303ba3b8c102802b002600541ae836f050a14cc0db852900a2362c23185e904561fb459d80d112920fe4212949f1dbd25264a481b716761c94601882719d6) (q (ReplayFast.packedGroup 6 0x358c9eb8db91a62517604492d5268916260ef8d0f1a46371c6d181b90376104c20e8d1b1a4e358c9eb84a3101e36e46988d011a0a061440841df83be0f0c6d185db0b114f5e6d193d7001116261fc853306de14a41b281bb0e0a0aa42c48468a8573a6c6ff866b2915504e71784131c4d204602d881126891c1600485ab06de06e41ae81bb0c2219ec31e860304fe07fc0f2802883bf371c6d180090b560f0c1b781b906ba06ec0ef8705280f184433d863d04fe079401481ff24751c1601683c3037206ec38281e50052013ca09805b01121c8438f926924424d147738eab280e365aa09c705037606e41e181e50052013c0168e2f1c7e389c6bc866b089e521c725c08d040a064c6d2880f1c651c1601687051c5e389c6f9893da9ba497c87f4705805a016c04487210e3e1da491093451c26537475541df9b8e368c2ed83c300120dbc0dc835d0376358c212827f27ae077c02d870483bf06ec0dc8d630b56077c382ce2f1c7e37cc335826518061a0472541df805a022439187cb0e3e48843908769037606e46b181b703be4d14709826503e624f449d8b33005201446cb85ff0272197c38280d108f23b9a9ebc67b26d5368e17f8dc706de06e41ae81bb1a52339c76f8e3727ae3c346d18ea31ac609fc705824504ca17b45144da3a7ae3c3402d802d089e104c04487210e3e49a491083d10ada1f746d153d780b600b40dc81bb0cd60a549a2876f0ee61e1c39282bf011209942098e0b1ac63a8a9e1c11514554ec60169412a75706e40db804f05f6069c0b153999a1e38fc7158d6d1a914e5601680331a354b0e2ee92c2a6ff4dfc9ca8a41056a29d29cac2b3056e292a9bfca3d14b60ae452853738b9a4b129a6c7210ed2537475b52c3846a18022c0c5ab0c7a16042ff5299a532037a7d2d223268936e6018802d1a15368e2308d5c9a5b0174961937299e702fc9ca4cbb854e19722b9c2310c010bfe00485730c220bfc1b781b906ba06ec4b285b51ac609fc320457385fe06e40dd85731ac6259665d841912c932ee66f841119b115ce17f8dc7037615cc65b8cef199219a413294af0ec61e1c69682bf19760a2c2c4c11f022115ce0dc81bb0842106420f840d1d363b6c6918fa51dce413c75d83c10cd20994a5787630ece1e1c39282bf052a38bc0f39499005236c402882051b1515c69de859b21dd0bfe6e38cc505fe00242b88d271a4619cc67945719b8e33142b985710b1219cc6ea45718ae600242db857127ae06ec0dc85731ac6371c662857105fe17ac6dc86731b463a7c21f844f1931368e6e382ff198a15cc6dc8673037606e40f283c30052013c6b181ed0ae200240db937f1b064d3439092691b464e649d5811f14714eae2db81ff0c7a1604287850307ed4e6655e8b0b155207fc06c8ace9b47060c0c28da2a69b00b4046820503064c467718daa9b7306ec0dc8d631db63b9c74d866926fd15ce6e38cc505fe4d349cc8dbf1b7215ca2b8cdc7198a0bfc004865f262200b42b885892bae4e662f585330a52148429792b12996527c02d805700b23b2c7158d531b5a4e5e890831504914df674b92e31bfd162601685eb037206ec6b1843b0b12575c74b4589805a162475d85c700ba4d7a2c4c1e5037206dc0dd9027089e43ec3da89b3176e2d9c2e387270052080c046804f18b204f46c34571998a00246e382ff262206e4290852f03760f0c2b885731c0e07946b18029009e12b22b9d4cb293e015c77e84611ab115c60048dc705fe33149888db91b7e00246e38cc505fe4c449be865f1b720f0c01681b9036e06ec0f28d630052013c9bf8eab1b06170c9cb85f10ae215cc2cc8eaf273216246d5818500b2081409087210e3e1c1491093b1268a4eac71345898b6e080c0ff86b10b1219029d8cab701a22a5a9d5c1bb0372358c9d58eb30d9639dc116811f0a1e28c29d5c4cf0a1e209a9ccc36506d63b8c0d084d10a1e56029cbc02d0ffe200c9348725011a08140c18da39dc6368a9bfc3c3005a4e5c3ff880324d21c949bf9027011a08140c18ee31b614e5e9de92af1dcd4df632f8db9078600b40dc81bb0c2219f42f0937d0e421c9493488031c3e07942db8d630b263adc81387cf2686171477586951ddd4dfe0dc81bb03ca358c014804f1b16409c6c14da3837206ec6d18db11ac6409c6d5537d805a0234a4e808903060164771937c9b7352bca65949f0ece015c02c8725011a060c7718db926fb118469f53118cbe349c679d31126fa342c2ce803126fe1c84392926910064e5c2f88d1b0b8617142118d3119e6133ca0c53979a1600c42ce83d2a6ff0234044818300b24dfa9bed311078606e40dd81e50b6e358c0148d1b0056013c680937d011a08140c1937f9dc634129bec7210e4a49a44019343277a1f3c69a8d310b8a17243088d391a1e1a5496c5311837206ec68f93110b8e01746b18d1b00664d7e34587cea69b00b4aeb53119a16347c971c05d294944062cd934c9e3314cc29484629d1b01a43fc4d6d817e41422f6c46102310bfe6e3800906de06e41ae81bb0bda0bfc65b8cd90b6a358c13f8cc9293e33bc3088cfb0cfa18ea409c02d011a02240ca818d00b637ec6d183151be50bfe6e384e900120dbc0dc835d03761b5436786c905fe358c13f8cf3102634d47468e172996016c18b8e4299e734e470d94cb293e) (ReplayFast.packedGroup 6 0xd7466c827f03be06e40db81bb19a233bc0144cfba74611a2677c0a11a7a027c5cb4cdf86de33541ae8cd904fe37540ef8dc7001214cc0dc85290376347c6878cff078611a46778029008e346c66f93a3206234a2677c36506de0a9c6e38d0f19fe0a4c08d886099bf346c9d184111a51335666a83dd06ba0dbc66c827f1baa077c6e3800919be3c646758cef19f610141fd8ea299f706dc67d80a11a7a027ca298dcc9a7b29e450e80d91485028605380a1142628cc06c8a2899f706e40dd8cfb005133be0dc81bb008e00a46778cfb99f636fc13289031a7302b442d4cfb927633de1328dbe99df0d741b584050806382c77b84a1094609947888d9106160bbc4984ceb80120d741b78cd904fe4e8a66fccdf1a1d339e4da94c699bf06e40dd8cdf1a3616d402383db00520fe42c691270c7a34c433e8d3c99bf17541fd91271a624e8c694867321f933561ae836f19b209fc6ea8dc700120f042be858b0c7a197c66a8d1b1a1e0fec2ea91271a624e8c87e8d2899ab337c2c5835d06de336413f80090afa18f46ea81df06ca54ec66a4ce384ca37fa66ac58b0afa18f41e083dd0a6614a40dd811108c619f475b844f07f6335266fc53307ba4b8266ccdd5037606e40f281df008a00a46688d07037606e40f280450052358c6e6844f07f621cc66ac9b3015a2452668c3c31ba133061b783650376044423082a8920706e40dd8901120600a265bc67d1de50bfe1ee8f18840f0ba45c341df8012371c17f81df040e16ac78c8ac78c2219ec31c400587f600e423c91090f92001439580de927b16ac33d929c901b3aac6a791211c4d16262ee8600840f06e40dd8d2919ce3b7c761802d080e017449e820704ca382c6b18ceb1d45081e6948ce71dbe3b0c49e805d080e00b40dc81b70376203470581e51ac610ec7518b6717fe26cc014804f040e364462c813d0b11203602e8407005a203249ec05d080e00b40dc81bb089e3a8c6b18e0b101b4dc4a66458999a2021a0efc2ff03be3772144c4131279077e0ef800906de0d742d582890c2219ec91d823127ad0a2600485ab037606e41e181df03ce00a401585e91b8e0dbc29483650a5e16241448235062a517ca348317055a138440f9123101a2b1c30086811de52b1e1fc8ac71d563a7c7598dab0cd612f4a5886811d6d2b1e294852f09c232dc6938f03089e2b1a65bc3f9196e34e47918dbd089e19ac02c818d08f252140434cb787f22b1c2278d311a0a19ac25e94b10d0234f2563c6b915052036294852f09c232dc66f8cd91982338c67b844f097a2a0a144c0090b56077c2f4828907f220342c4828919f63adc2098ef29017202c74f84131db5202e20b841d1d350a262c481bb03720f0c0ef81e70052371c004880b08520a2456386811a7a3a4c7838195011a1c849a692691de63adc70f844f009e44946ce4ac783be17a400485ab06de0d745634289801216ac0ef85e906de0d741448ac78c0208c4409c27f0c7d202e2c48dc70012202c65b8cdf19de3364335844f05123262405c5290a6611a40ef880b04623a0a405cdc70b12202c4078d0710262b1c9d88e77032a3a7a563cdfb032a381a409c08d0e421da46e694dd1b7d202e294853308d203ec1b2836b06521c1635995148b1300242d581bb03720f0c0ef81e70052371c1b7835d036e0dac6b1842500a209fc41385890e0a33546d183031afe136c0d88eeb158e09948278e071026384c6ba87230cd6202c3e58aa101b211e26bfc35d06d60c0c41385290a5e13840bd8eeb158e09947038dfb0d9a386a563c1b716662f9c563813d1b1e06546bf4eeb86ba0dac1818d0b1a02345c0c882e715c93a0ea2f8e0f821628c26d1c5290a5e08d418a93a109c133562f48cbd046a51c2382cdc70012077c1ae836f037606e46b1827f0b12109441384b70786079c014805100561c146918d01083a349c4078d0500b204840c28205199b1c7c39f81708e0b14a4299842508d2209c0dd81b90786079c01480511ac600ac1ae836b0e0a413c6c5826519aa3b6c0c98ccd062a0c0c73f82e702f62b0a666cdb1040a1c843b494c1199a4dba66ac5e9101e36c402c8185040a52fc3908eeb0ed24cdca608ccd846a39fa382c425104e06ec0dc83c303ce00a40288d6306ba0dac20e870528be08d41818cbd1c0e363c741826503220b9c5618cc982f606c265ec36506d64a1440783288e0b042c21281bb0372358c2d585e90e0a099470f880d8d0217fa382c221145116260dd81b90786079c01480511ac60f2465b8cdf19de383c335826526de32f41ae836b046a335418182e717de0a263408cfa83bf371c0dc81bb1b46077c65b8cdf199a16243828cef052a173c335948b1ac6332401b8265057e1e143c18769101a0a24953548b99be0d941b58cd9081e338ca43d285280f203c19747058b120fe46d185db07861c122c4cda30bb60f0c0dc85210a5e06ec2c4940703ca358c014804f0e0a10a425654078012368c2c4867b0c2216ac1b7835d27af09fc31e458983be333466f8cb71b46371c1b781b906ba0d940dd82a919de0a5433585891ac6109413f8cc904ca2f622c4ccdf196e33642278b99186617f461f41df9b8e368c00485ab07860dbc0dc835d0376077c687805b0b124f5c9ca80890e3e48849a294071a614f5e2c481df1a1e016c6e381b90376))) (q (ReplayFast.packedGroup 6 0x204004807d253a091c03b807b00aa352c3b58cff1aba107c6aa4cff810233fc20f8965084236c46918e2f1db600b414984a31b3a362c38f820499ff34a46db8e3719de3b7c016841d1b3a3bdc38f93ab040a36423b5c07700fa01543b58d291aba38dc6778e828ed701dc03d807d00aa4b046a48d3f19fe00b43b58088a58301f4960871f244243b46e152c1a93a341a6a5c00900ee01f403d8e211a9639846898da71cb2107ca4e876b8ed61c7a94ec00901024a747308e59083e4b3a937d26f0dc94a76004807700fa020494e8cef25824b3e03b83ed023228c2960c41f255f38bc1498d54a53b0d94004807706de01f415380812785448e1fc9274a2334e647104f0380963c0a5c2c5ab1709445602784b0a1fb12a43678e169e2305ec0d74f07833602c2781c5b704f6083a779c11300113bbe00680410011029e0dc81bb014d3bae035911c9d6f1ebc9e247658b4e0bbc3b24e839d065272751c23b28d13a4e149818b29aa3a0e96a82169cef488c9534e1f86de0d740db81bb01e2003c02582809c1706dc0dd80f69bf706e40dd81e700fa00a26dec04901ed36d62d4803f1b474b3c9534d9da442085a319c4070c65346ea0f83d09a17165c2f84cf392ca4d7c74d4ce386fa14f49494cdf9cb23b9c9a28e2e99b3150c1c586e499ab48541d14cb79cc2103472a495b80fa517a3d2c77d0f4913ce279816b1b69240e2029410912719f46f748598a6614a42344831a7761fda406c40728ed1f8614a93b526891e26418814085ff063425d92c083bf00fc2d4880d29b9029e2be857f0051028603093348013077c004895b05fe02840538edf046e48ea053c1df12b6079c6bf80a11d3606e40dd85eb014e1e24022802907863aec1ff83c30372216448780ab086e224c2808181123605ac6d847898142371c4ad82ff014e077c0f38d7f00121844290836f06ba14bc13f8cdf1206010c65b863d0b6612ca053c1df12b6079c6bf80a11d36166c691800905fe18446e3836f03720d740dd8233045e09fc66f904f289a1da43ff80a700520f0c2be8ebb0c7a0ffc2e3865f0f9d029e8278e7f06ba0dac021809f1b160c0c1738a3e8143077c4ad81e71afe371c1b781b906ba06dc1b581bb1a0e028411b8233045e09fc3c483c30052010c04f80a701460c0c69e87e1082233646c18a1513fe04f451f47e19d46382c13287e08f131e247518e0b1d86113c01c82650b524a9c1fd880da4be0f423c4c5330a5214842978673101a1e2481390fb0f6a171c38994af25611e2674b8dff0b8e52bc2ce94308143077c4ad81e71afe1e2466a80a1101b10142088e96814333543c4895b05fe178c115828b1a0e19140ef81e71afe08540508e97101a171c0318cf2814306ec0dc895b03ce028401482ff2242341c227811b10e502866e387890ce6256c0ef81e71afe341c1b7835d008a09fc95780a099ab371c3c4895b03be079c6bf82ff0bc608ac683836f03720d740dd83c30052011413f8cd50142409c3da8713295e36fa050c045036e33640508b8899ab19cc208865719b22e423c4c00912b6077c0f38d7f05fe48ec8908dc71a0e0dbc0dc835d03763a8c227911d078600a4022827f1c1609943c4446babba00a217fc1df12b6079c6bf8dc719aa0bfc119822f19c611ac6858d291a62346c675c03f0b3a104487793bc88d7371c0ef895b03ce35fc66a82ff046608bc671835d06de09fc299852908c608bc0f38d7f0a6606e40db852903760f0c014809f014e34f42348111051611ac3f0841119d5338e6918e9b1dce3b7c73f904f293e10541ff8edb1d764f643658eee85ff33540ef895b03ce371c0dc81bb05fe338c6918ee71dbe19a478c83c328be00a41458045209e363ea578cf7a94e1d8a671c1df12b6079c29981b90a5206ec671804519ed338e6e381df12b6335417f81e71afe0dbc1ae836504fe363c0218f1928be0a2c1568ce308d6042c3f0446b9d4637fc755942b08d652ba671cd291a3610446714d8f8a6606e429481bb19ef00a4381c3c308c50bfe12e870305fe337a381c0450e050bfe0f38d7f19b20bfc2088d2919d7099470542ff83ce35fc66c81b903760bfc6ce83c3005200ac0218ce304ca113c70591152231338e6948d311a0219cc2e190f299ab14cc0ef895b001214a42d582370bba33542314cdf9a4609948274cd999c6346a002c44f00092e16340860092b7077c6e3836f06ba0d9466c827f1b1e256c1548b8499ab10b43024b85970a33dc6834b85970a24b24adc95b0012371c0ef8dd519b20d741b7827f19aa33ac66f4d9d8a6614a4290852f1a3e09949584d8f92b633541ae836f19b209fc6ea81df1b8e00246ce8ceb1b1e371a6ceccdf1b1f370c14a8de499bf14cc29485210a5e118468f92b11d860994a5786730ece1ecc8138e971dae35fc33e894692b70d741b78cd904fe37540ef8dc70012337c4ad8d61274633441328cef295e1d9c3d98d8f204e57926c7c5b5008e35fc42d8903015a0f6a677cd5d052638da668cdf3052635124adccdf06ca0dbc153835d19b209fc0db8cd11256235406c895a99a337546e38cdf06ca0dbc1538cd506ba336413f81df001206e40dd8d7f19de33440148d8f170a09946ff84111c152e1651e809f1709363e299852919f535fe0dc81bb0782011c0144cef99be0d941b782a719aa) (q (ReplayFast.packedGroup 6 0xac9b98e3e8adf016c253802b1bc207dc2b78cb70bae1f8c1458695197a3b4c2e9946e997b17549c246959bc2129c0fb856f196e175c00985ab002a18442c9800d00120134015869500b602249b387211d2e57547674cb78056016c044871f24424aa49a292e51d9515be0068009009a15bc20084131d7515be74b84071d35129e006800903ee129c2b79285101e0dac1b28215065d15be02d85db00960124026802b0026003400a8de10b56202c2b78cb71aea02246da871f04ba48849a293a31b2d32de026880b00b6012c0158de101121c8438f926924424d1465b94bb1c0e3bf46da825d274532de0258de10ada16a410d8e1305161f8e30886338cf619722b7c80b00b637846c18dff1d3e15bc9e28811297e1c7c7558eaf244218442c986951d66174c3ee84611a9d129e6f081f7094e18cc3f149658b52534a3f1c52f0a420034004804d009212b2319c00d0b5618cc65e44a7894e07dc006800900960124026802b1c4e35e46f985a928ce392a253c00d00120134253941303ee0034004804b009201340158de10b56104c4058d8b209e203c31985a91b6239fc1028761289518ce11a9468894f00340048049009a360c253856f832615bc74f44a7801a002402680491b0607dc1fc802b1016207c25b880f1b5601641028121199907de0408de1094e07dc1fc923712ca37722b7c183030a4c4217dc1e5009600a20fbcddd094e37840db81bb05f607dc01580310c6507de17d81f7094e15bc3f18cff078637ec0268e9a8fc7129c0fb856f07861f8c6fd804d0092012c7288eab0cd234123f1c1f705f615bc3f181b9037632dc6b1904f1dce3964717859d19e532de65b8e508fc7015403e80771cb21f8c7174cff9c5e016c72c84610fc73554aef87e299e7016c3fc4cb781023b9c2e186691c5e016c679456f83ee166c17d94670b3643bc044856f08c23b9c9de8dc68adf015c6aa42fb83ee129c17d856f009a01240258cb71b8e19cc67f84611a0a166c87793bd0f9e384c6cb85c529a63c8c18b8e889a0b37fc6c1859d1d56170c2f887ff10061da439280f5040a399267fc673009a012c02483c31bc234146ff8d831a9e167402b80890e421c943b4880303f217c417785c50b863abc7598cff1d553416339804b078602046f081b71a1e0474007825d1a261c84392876910061cf49de87cf0b8a4d0c6824d138112015c6a04d0f8f6a49a439387ff01121f3c02b80590b8a34fc1918d689a0b384c70d8e1719ff184434a85b325b132de253856f0092003417d81f7196e0224046805b00b2060c6bc8da51dc6064c7194cb7894e15bc026801305f607dc65b872510061c8493483c31bc238847138cff0ce618442f093430f9e390c2e285b31c8e1a542c94cb78e3e4884a64456f83ee0f0c6fd82fb094e06dc0dd80f704ba15bc39e87670e4a02243b5c05b1b8515be6f081bb036e03dc13d825d078637ec6fb8df30ce6016c3f080891c261c7c91087e30add0bee0fb83c3094e02046f081b7037600ac0198031005e37ec17d923701ee108c13d8e0721fa35d22b7c4610ed50bee6ff8d830b6e3c0c13d821305f6091a0fbc4a7010237842b781f7005600cc018802f036e06ec07b827b1bfe35d491b84a3087918ce07b827b209d07de0fb86330e42022402e8dd08c67378429981b70a52148429781bb0ed203dc12e827b0e7a575c95841f79bc218440fb804b001a097407486330ed21cf46df46338c661ee49e48dd08c6706ec02e805b00ae38ac6a982a5022107de0258049009a18cc390808900ba016c02c8e971b0e380c7158dad0b36534c0fb46339bc21da42b88d8326fa37fc32f859d03f218f417785b31d5d15c693493c08adf129c2b781e70c6632dcaeb8ecb0b8619a42b88de1037206ec74b83c1009a00a468280552945341e12e80f6996f079c6f081b9036e06ec0158003006600c465b86691a0a41443b5807500520f04449937c9a0b14cc0db85290a4214bc0dd8893256132de0db81bb1126384a3b5c1b70376224c6a24633894e37840db81bb196e00ac682456f894e37840db81bb0c6617242b78e550ed64b14682c0311bee224e13d80f68adf15bc319476b80564b122b7cde50b92016c14a86690ade4d12319c4a71bc206dc0dd8e211c5638fc33492e31be609ec02580f6894f00243b5889300ea129c6a586331a1e38aca3b8e3e8c6700244498075094e1dac6a586331a0a4e54016802f1a26347c6988d011d1a16642548d349a0b1724004805501121c7c9108fff1a0a0a549628e549a0b17249628eca8c67002402a8e611a5238dc786802d28b9129e004889300ea1dac31984a71d8634a471b802d26cd129e3b588930c66002403980551a0e1dcc39287bf01124e54016802f1a3e341468084a30b8e129c6934d078ed6224c68386331bc218446ae85c7258a4e542da86389abb1dac449800900e601d471587431b5918ce3198edf081a3aea683cd5d005a341a6aec0090ed6224c03a8de10cfa3b5c7348d5d26ce38da734c5c7081a4b126dbc5d50fb93676308867d0cb9364611282a69a97352c2068d5d880e3b7a6a5cec3083e3aea691cd4526ea384a65bccb71caa398473485c32589224e88e876b801202046f0836f06ca01f403b82a70ed64b6c12281191a962164515889314520ad451c4cff9c6e38fc9de8e268ed7) (ReplayFast.packedGroup 6 0x193e32786530b2538ae1ca92049c4f02bc710c1fd0491386e2a784688cab094414046518ca219542c94e179a1e54ca709c03b297d382e1fd91088fc70ffc3f14e0780b63a4a685c5c91a15380e1bf95b69bff016c73d4dfb88163a9a696c40b1a5937de01f94029be710147c94ddd8b8e51626ecc23128c5370e20890fa9b7310448184db180b64e9a157c05b25ad07e62d381f8851300c41444097812e0aba6d6c4872b51081601782049b570e0ca894da7872654b26d2c03b2981367602d94929b2f00dc87f4d8b807e4fda414c4f71051361e03093568f230efc3c84485877e12123c5c1e30f150b360f182cc8eef078c3bb470b83c61c2a3c6c1e30f19093e0f0824e88870ef42214d83870e34fa46bc38b11ad35e601f947c9aeb177c6ce4d6980f63b8a6b1c06d29b535861cb94e89abb1524a834277809609da6acc07b29311f6e03387da9aab19942e682970c1619326a9c3c31bf5353e02993e49a9708f4a6c4d4988664aca413c07d104d3516909920f0dda0754359816509c1350629c84730ab10bc6178826c9a7f1504ade4d358a820e8c92195bc9a6314f41c184fb0aae499cad94d29a40a4bd406192729a4f05740e84d23905a20e4909920f0f52075c377829724fd347e1c585430e96485c0e09527244d345e11093129a27179426a83f69a1f03acabd4d078fce155a682c339074d1c1e38381d49a030d8c1ab828099ff0e540e64789817e00d43c44cfb82d60752677c2b70741337e2ac928d0fce191490992ff19a303ec0eb4ccd8aae330694486ec997b0e7481a4a7b86d20d640fe828092c70aa415680c32a3924f61c9950d0609235e2a181c28e3b1c740eb48598b663c223f1c0330b3651ac2e380330b3613d49a483d28adf016c7ff4533885a4aca17dc1b903760bea0fcc2ef03f113ce01f8fca83ef4f4410d409b83ee026c662436b869a090204dc09b06d60fb60358ef286d737841b583ed09e601c488e44f387f23bbc29981b90a5214840dd8009246e158c23583c31bf600a42348dd51b9a0d941b782a70822103c77b8e5d1ab238cc33d829312be11d44b1446b9b9a37641fe8dd087db026c777836b0a6606e429481bb07da13cc2358dc71a820d940f395b512ae0a4c6e144f39dde14cc0dc8529037602b4235836503ce56d44828dc31a820a4c6e343ed86de14a41b2852f00e20254037806d0126024415384df172e3f54279409b9dde026c977800881370fb41b585290a5e01c4037809b013201ac03684df06ca0dbc1538a2b13fa28d40b584f390b2369a1f6c36b06de14a41b2852f0fc60024038806f00d601b415384df07da13cc46b8e611caa369c72e856f097629ea46bc36b0fc600241b2806f06de01ac15384f307da01c4294852f00da137c677856f10b228c404b8fd290b336941498d3e8adf15bc202841b1d7d13ce03885290a5e01b426f8a531456295c04b84f314010fb63f180091bc224f403883ec8fc73bbc97746958b521a52253c5a9007e1f8a1b5c4a710b201c421583c31dde37ec71d83f709a24f641b58365065d224e05980b50352090a42cc1f7198a3bbc7758859001214cc294846502164bba42cc5330a5206ec2328ef30221202e0348cbc8d2b00fc34a47e3a6860bbca0d456fa55e3962253c1f7198911b601f85a9254d0fb6299852900d611b20fbcde103ee15bc1fc893d1e3207dc6f085330a52129c004807707da11a23b5c0771981129e2b783f91bc248dc1e184a71bf607dc1b2836b0ed601dca43880a8ed715bc1fc8de103ee176c2d588d710b115be2b787e31ba115be2b78dc7094e07dc6f083c31bf64dec4498ccd0ed637341e18dfb037606e401481e519a200cc044871f24424d142308cfe99a3337c7134ccd8786129c6fd8ccd00b6015c6a44ccd86ca0f0c2538dfb06de0a9c6e381bb0372224c01481e51d8e15bc0fb8de126f633346688d4f1c4e37fc149803112ae02241f4871f24424f4c9ab85d31d65334625383c31bf6079466f803301121c7c9108dc7036e06ec07b825d1b6a334410b4cdf836e06ec67d8df2912715bc0fb8de126f60f0c2538dfb1b8e06dc0dd805507da224c66643ed8bb616ac33d83ed0bfd333667f8ccd1d36337c01995de99ff06dc0dd8e131d5633ee6838db4999b06dc0dd866b1a0e1f846f98db51c4d15be6f081f70a6614a4004856f00ee333496d8cfa8adf371c3f1800900aa37840fb8d1f005a022438f9221223a01d471593450ade3b2a666c4a7001200740fb8dfb00f601dc666836b06ca0c92666cde1047648ec42c47e383ee33343f1802d005e34049ca84a31a4e36e4a418d1709521b4c69a4ccd8fc600c46df8de1094e06dc0dd8892996f08c478147e3894e1f8c02e80890e421da46f092c50ada382c12e827b254e36fa3f1c3dd1bc207dc00487e30adf184433d85d70add1f8e02e80890e3e4aa49108dc71bc207dc2d587e3196e1774962856d0b9a34c4a668d23046218043408f26996f0f7488c8d61299d1f8e02e80890e3e488400480751bca4d146e1456f8a6614a42b7865c8d2b0f4492f92a68adf043c23244a79b8e129c78c81f70ade17742538de10a6614a43f182a508c915be2b784a7001a0024025804d1bc207dc1b781b706ca389c6f98e2b00ba100434a85d70fc60a9c0858db504ba003a34ac00d001201347138e2b0802))))) (q (q (q (ReplayFast.packedGroup 6 0x48c4a52c343017548c6a5294cb2bae0e3c9188b26abaf0e641d8523187062e3c55d8bd1027a57f491847799dd61de2a52cb7f294a32d2786c38b0e96485c46b8f0d019a575a3a2c4f502d61d1467d5603aa9a495471d56018a923582affc4871a8957f641d9238abf70884aaa54e3a4aa1b92990d32129c60722afcc5bb0d6136b62a48dacabef022c3b092a6abeb1524256414f81da053c0e44019803e006408855f388c210daaf8c243048202bc2ff54ff8696080c051824083b305940ec54cf82e6533a36cd4ff0db151f61bc947cabdf0d3c8a84d278a920e5c0768d26abdb0b1c87746e18c4a1b82af5c29b226557a62a78d44abcf0dfc37255e5889a326234cc5e50d31578e12683810f1d577e29f925a8dc31a9c37046e7870a1b9aaeec0fb08cd4eae9d59538aa0f03eca835431873a088468b932d064d3ace7598cab182e189c65a4eb3a862188c7595431a8623052928c38324a14bbe2fc92eeabb709fc30895d98b6e18e2a3ed47d0749575e30d8282abab04d425946978d2e1ac2ae9c04902c557460b29486a94f0e6c1c794a6ab9f0884ae5c39d259d572611095c7873a4962248c4910d35571600f801101e1570e0ff8244ab83484c9079030ab7b0de4a6855538732554aadbc3e9087956a61c28e3aaaff0e2cabf559386664dc46d5557f907e211ca428e58aaef07940f38242aabb010407855338aee1972a96c2d50651549e1c783b0a8cf150ca33551d8f42544e9079538aa1b1bb40eb86ef03aa1acc07d864502ca5372a83c1650d66191415854e989760752354c83f0dd91a8635086a90ae9537e2ed85929dd7483caa64d3faaca3bac69f54dd84420ac2a6dc39d04420d04a6c875b108a1bb437786b30c8a563aa6cc34103ae075407d816529a732f41b48d16a963195cad1474d873a52c20cbc1970e99494692887a329a30cd41d1548587165212a67c2d51a2d48b6916929ea9970d0405d54c7827204fc38852d78c8a4b5a374c6450dd1530e02594c18b620842a5fd21303ad52ce877882d248d52c6909920f21de0da481854a784a2206c41f8757206152962a194671629528e3a9883924b5527692392552a7152662d686010b061ac2a4bc5b10505524e3a98839248d522e0bd94878a9e4a1aa33d467248d52163a5921724620bac913547da4a21e8a40dc38b0a861d2c90b881aa8ef15dc358481b91ae206c37254718e9607029f6c05327d951ae2d686b0a8cf20dc38d8daaa60f150c1c5930711ad51160259444a8c7012c024830284df0dec13740f3802e0034079511984064462a2ec39528b94fde9fb80450605517e87787a0a8bb05449e8957aa8b31be484b5453871a4ba2a25c63f21bd50c63178ca8898f1454263542b871648c43c488d6a83f0fa4958c54f2561506e32280fb0555504e87f86eea823095cabe540383d2079c15446778e3219da9fbc3032786083a9f2c5b70c75196632c865b0b254f5e32286ee9d2f1b7474b51698d021b0c83d47d98fb2130a4e7c39502b645a23acc37b07491d163ac81978e8a065a4e5c9cb139e00a29e8d3c329860c0a877d213241e43ba9e1c3030b760c1a9e0c6b309cd4ec61c48271263e1b9a9d5c8450eb633ea9d3ceeb04e120662db881884db09341365399a45a0e929cad22d244d4e162268d78a6fb3bac13653078ea64c1a9bdc52d0a3e12b297cd2f924bd4dc692183a2a5f3012497c507f82ee5572761cec317610bce1c982f320fd4d7e2f1865ca6af195c155534d8d725452384c38b24611866aad86190b25093e1278708a6931bd405d53358a7e320a992d32b0ddd4c4e1678324a623401c0c29038a60f20e4373507f84ea0dd282fd05f1f6e0a6c83f52ef8bea164a970c3e925b7153c23152d78d661bc270fc61b1c3d4b3e12882a724b24b0607d8645242348440eb493d841224f2908d2110ddd39862a48e60a56714fc22886e4a5634fd426f52af86fe1b8a94ec6f91be14a2635986eca4f7153c413525f83fa0a0a919c503242b0cfc788516984060c0a88cc1550605442637c9084a1ff396442350fd87d2119a87dc17907de138a877c6ed29be0752828c7a3074940d61139258a0631bbc93d81d69fff20ec46b4fd58df642127e9c6df04aa0dd27e5c625049a09ba7c9c369060d3c9e34e8da69e4707f430d869d12793c66281848726493c362a186e49dfb06e416892329ddf150c1c58eef03813bde28481b29de713a40d94eef9076489a775c77d0e9d3b9e0ac83028bef01e411543d78bee08241eb4ee38292056c0144e278bfa389a76fd24307493b6e90a83a49daf0ce4769ccd519f539762fe8e5c9d9f0c246a784b09d970e549834ec7a42a075a761c33915753afe0ac83089d770da41ad83048e8f1d1c3d34eb38c4a3022757c53f0a862dca30cc4450c313aae90292f5009203ca753d2f5240a01248b44e9f83fa091274bc2d306e90f5e1eb86af0b7d0a1e143830a9d2720243b14e8986ea492c12a85928e070f143814e8382be38fa73fc62321bd0326064825a9cf737bc1514e6985e60dd2732c62520f939860af81d09a5315246944e5d844202bc1234e598f520e8a72ac1350d3a12c2728c50f2b25392e0fe8a7b0605391e19c83a29abb0e546ae4e3f872607f453d830a9c77188cabb4e3784ae32f2719c251241138be6a7820f008a10fa143c369050d) (q (ReplayFast.packedGroup 6 0x379ab80c22f2e015c0e3658ed4ae03374c0348dc4adff38c40348ebcadfb0db41b3822f04720c9ab7dc6cb0d923a12b7bd2212dee388ab7cce4f0d9639c2b7bce4f0d9639c436a8e5f27b24d6472b56f3847208f43d696f31cc6393c3688e6f0daa397c2508e530b360f4c252803d1af95bd63338e570bc239aab79c7fd047208bc11e8d751bbd5bc636f86dd03ca0f042de8592addf167c22683ccaddb16ec25556e58d320c9a6bac6df0a620dcc293851f03ca35d41e196eb0b7a1a64b7256ebadd6389473c85c90f9e19cc74056eb87861b7c29886dd06e6149c28f81e52dd61a642c985e12dda1b2c75a56eda77a1b2c79256eb8b6e16ecb7585c90da23912b75c7f72dbf1b4478e4d75adbe5bac75c8d7505165bb47168e290b36377471856ed90163a643e786731d7935d675c8d751cfa39e42cd8ddd1d013ae62e385c91c5935d636f87f72dda177c32e865f0f9e3aa46ba8eb8addb1b2c75a8ed50b36377477856eb8dbe1b740f283c10b7a164c2ef96e4add31b2c72456e5adca5b9e36a86c91d215b96b728e851d2212843618e8eadcb1b44b70d6e12dc71b2c78256e189421b2c79456dfadbe39f476693bd0da21b5474c8ed109423b02b6fd6df1d161b4479096e11d5a128436a8efeadc3166c6ee8ee8adbf171c33493bd0be21664b6f91271c515b7e8938e251c8a1b542508e349a37166c2cc8eb088ff11342d08d1b08fd5b762ea8d87244611b2b6dc06f046602d2b6cc267254d07de030829303ed5b5e0378045045e02d2b6ac5b924315ade239862324dd57deafb8a950c5e2a1aafbc6270c4a2a22a22c391039107de2e481f6a67f14ecb5b52bf8c8e4a320fdc5a903f5476e13395f6a3a70bf4a2251d18066171c99f87ce896b01b402184b4a38f000c05051bf8cd61f828d8d1bf23a246c420791d2857b01a414a9345257e0af28dfd1bf238e0fec8ed51bf87ba100c8df56d3a4424d62b68c02d01115b3e0188088a5bf175496f56cd847a3c0a8dfd1bf07fa4742b65cedf24055b26917927ead8f151425541cf8722073ab62ca7f08de2a1ab61c38d06c20eba0fdc1fb07a95b0623a8a78ad7f01bc11556bd8c4e2e4a90cc54509fe4862143c39303fa0a1ab5dc5430aa6499491353619b564d8467d43a79d8e0e9ab5cc2b90eb15ade1bf8557199a1fa43f892170f525ad695796b38d8e0e8aa91c2cf067e548ab58c38f1f655abe1bf82b90c4a54fc3ac56078746581c3d356ad8bea1a0ab55c55b2522534290ec33524395aa62768556ad4f0e0c0e056a580ea217ab3bd67708cd59863d483a69ca315247284e5d868a39723f1c05d0fc5240e03189029bf700c46fd55b386fa5982a67c345299d3abe29d8eae83f300ec0fc52c38b5a4b0aa08c3832b651246086941085b30b6424856a386de026c30d835d0509523e018904e8f7b56d43de425f8712097aa01c03f291d258ea01896285e30e041784fcf87f63f3a9bbc16526ed06261dc8188903b01a440e526f8a7649baac0c07b2b015a862be8604ad3f0f641688028ad230df4b48493d8b5a24f2945d28b0aad59ee268967aac1713ecb05569d87121b8ab4dc53b0a7a23fab4cc44701ed5a5e1c381c2ad2b55845985661870e5982b49c017001a03da9f0c1e727c15a469b881c2a8770514a1d568f89420c1ab46c83b2ac15a2e38a86e4ad131d2c46b80cd07260a141b48d1ead0f0a5c0eb5685904e119ab41d6270c095a06293853108d159fe33f8466acfb153c26f567b80f60fdab3cc5e90b2559de70d83f6aceb28bc19c89fcace7111c70d46198b26095430c5639ac7212cab38c387038133066608558acdf3e5c83e845520e90d861b08357060959b62ad9291074d3e6e22a8f9aaca70794b29566b8a4e14c423156698a7614e45e356678aa2599690586f8acc714ec29e8b6eacc30e2c5fe4e61872a3982b2ec4f72cb90b4624582d0acbf154437c565d89f6281a244c53d0a72287a169c2d3091134d61c38d34acb721cc237886eacb3347c3f4563d852a58f2b2bc0cd2cab0df40e1565383d20a02b28c5b70c81593e30d809aac9b0dec15983a4ac9713dc5ff564988de2a02b23c4f716cd591627b8b42ac8740a4a3a564182f64c4a7d7c26704ca3ebab1fc5ad0b620c12b1ec5cf271958eeb1183a2a877122ca1d562783ca589ab1cd275061158de43082b310b558d627b8c78ac6713dc64e502da5920472168c2d1205958c62bf858d0c8150ee168943a9a9b15dc6a647558eaa074ab17c53b0a7a14e45bb44898d5a1222b16c53b0a722a22951c5af0955127624e92a2ac570e4c1834e8987263a22b14c37d06fe13b45be562783ce0902b12c74b1b05543e1c9950eac470df41bd837f16790bde0d1819d05ed58860388045016939a63aa81d485eb0bd4734561f8b8617c253dca7b0696369ab0ec2d12c39135626a845eac3b0514099561b80e601d4989561994aa0acc5225617a4d24d92b0ac53b255d584e29d8539190d584614b829320d9583e2768bcca7330dfc9cc92aeac1b33540eb560b89da2b2ab04c2b3155d581e3cf855aac0b0dec1bf8a4caacb55846405031a41e484c128839d2061490e6c192430eb1487690e95388ef31de4ab255fd8152047269fc0d90c4e34fa263c4c724b519de33b8842a46357f49185531850a013ca9855fd8722575a918d4cb174a) (ReplayFast.packedGroup 6 0x5c3475a53098d961b0c73c96f31d613c861e186df0a620dcc293851f03ca3ab42de869909423c943618f209d2b07941fa8cdb0b7a149c1e1851f0dbe14c41b9869919f208e46748ce10836339425084158d8633d21fac3c30dbe1b740f28e950b260fd474a8e910822105420c83f919c207941e1808f06e20db429680452c42083c76e933d276604cc014954b2a9147469d981a9060d3a56748841108320f241fc808f0b763384b778eed008a01c405b81a90da23a02748cddf047307942d894de811f08e4047822d0462079465f85bb1bbe37a43688dca9b0b179c73e97031d8908e611c8dd299fb00cc8954cbf8dbe1b741e196788d175b7c74343019cf23a943688eb084731a2c11c8e9119b63614047823119d2171c1168cd70dba1b4467a8cfd2bf20c04b7b8cbf0cbe43ca748c08f07ba1b7c29886dd0a4e0f042de8dbba5b2118a6c2c08f046208e43458ce907ba5c3a6b7c4a32d1d1a2e345808f0462377a3e0d39f01151a2e047868b2de2179c3e086d10daa5b823f1c6730cce39aa3e0c08f0d165bc42f3822d1d1e3a42345c40d0b8e0174047822d0f8239e43458e950f9d1a2e019868a8f834c24047822d0f821f8c6b78f011b0a062c6dd86cb1e52134e2698e449b0b103402e91d10cbe5bdc7954d6f80ba023c6c283011ade52843909365a4d24d926b7c191031635bc19186cb1b35361636e95f88f834c2475887c1032a06446c28ea08f8310342e3805d07c61f04393808ca613023c11693090da239e2984c08f045a10342e3805d26125bd2722c6dd1c895bd62e387cf0da23a5632f8e949c8b179c3604cc3998638d4b798e4526861b0c72453438dba5c32661c3c30dbe14c41b985270a3e07943648e490d3216ec6614d7b8a4e0f040f285bd0a3e1b7c29883730d323924b798d1b8d863912661c6cf1c89023e0478dc489cb38c4b798e450b32103402e8ddd10061c94044802f094635ea047cd1b0ffa488411c808f09ca4d0cb798cf50d8633e418c87431985346e11c808f09ca334c9a185c90dbe14c41b985270a3e079468d8cdb078216f4b7a96f319ea166436185f119f21a64b87d2b919c15bd636f865f0cde18e46764d1b8472023c27293430b92346c67a86cf19ca1b743618cf919fa5bd41ff8cdd2e1b179426786c0adeb1f3c32f956f86821bda68dd6f3011d13969a1956f1a36103402d84e4a8131efc9e44d1baade48843fe87730e4a4d0c2e4808f0dba5bd468d94092dfb5bc42de83c10dbe14c41b985270a3e079495d85991da23c0434c86c91e51346eb798d1aa6cb166c9b256f5aade48843fe87730e4a4d0c2e4808f03ca5bccb8683c10b7a5bc495d805b0b2e1664b7e8ed11e3a107cb688423246e34da95dd2bb083e17c433996f4a5771b7c29883730a4e147c75e8eed0d324aeab86c08f2de655bc91087fd0ee61c949a18d1b9a365c3420f84191d395c362e485f12e1a394c3398e9cae1b016c0198088a6cb10649b2570b9cb643b49a297099dd23af42308d56adfb16647765617a23e585c39056f38dba50229ddc5f12776447aab7d4c92685502617e95f8a69717847625343811e08ec6ef52dfa24e3c3a87ac6650fc136c6b7885e11e1e097402d8e630fc219ac770408fae12377c1b3836d2e1a07942d894df2e16372cb7e82390dbe1b74b788593011e3a646d88e4d88263af26d8ce2d1cae059436e93430d661b042698ec1032a36c46bad56f0dd9023e1b3836d064e023c20086dd06be0d9c36084b709a605ec6ba8e35032a22b42fe96f31c9935d6a0492de811f1b7471485d5011e3ad436084b709a635d49ac934b21e9023e71485d5011e1dcc3df805d0d720f942038e9cae175c2411c81e519d216c4b8796f12e16336ab87c36706da5c362ec8326ae17537c66e8ccf26a633741fd8ce0a9bf1b7c36e83c329bd5c2611c85eb048d5c1e36f853106e6149c28f8eb51d320f0c34c56fb805a00bc6814661ade216f41e086df0a620dcc293851f03ca1a642f086cb1e4a198486e4e8f8d865bec2508e8e9d2b5bdc74a57058dbe1974145880aae0311541e854a188325282b7ec36d06ce0c92b7bc35f06ce5bce1d686f69aeb35d46728ec108023a826bacd7519b6102c74c4d7587fa105c66e423986ce0db411782391aea0c92b77d6ef1d42104476e4d85894a3612b77c41508363a72b71cef10d963a0275cceb50d9639e26bacd7507f208e4117836706da3ae426d8326a6870d9c1b683269d7335d49a18eb8abe757cc20284111d3157ce75e83ff1d393a16b718e84a687374c1fc83ff24ea373a75cc23d1bbd35d611e8d7526863ae476253439aea08f4b79822f0eea38e275ccd75047a5bcc910822f1c72398c75c8d5f042f0a4c03082169d7308f41178d751cc65bcc9108e3908c23c3c2e78295043135d611c822f06ce0db4192822f04725bccb7b8d750ffe49a49a185c92dde3ae29a1d6f324424d0c10e9343045e5bcc95495f307c638b2af9c22f04723894b7996f71aea1ffc93495f32dd15bbe1b68367045e08e419395f387861b7c29883730a4e147c0f285e50d325bc42db85bb1c5238c471e96ef1c894d0e11e822f04725bccb7b8d750ffe49a491086df0a620dcc293851f03ca0004b7e9701078617949ec84db0d325bc42dd95f31c524d0c72255f3a1da086414a95f31aa24d0c6b355f3abe6))) (q (ReplayFast.packedGroup 6 0x1b741b381e51e163a9478185b71a5632fc2c98e63089e38e42f08f0f05523c1e14a8b989c5f38bc78b8f071b9d3cb6038842b27b202dc99e81a906513c7e0d480b69e0f379c48a844d03ca1b7436f83c30bc2164c2dd801f011e147c2968f07176d3c5e71783c30dbe1b740f28ce919e217842c985bb1e2733d477ac6c30d9e33e49a18ce49c5f24547178cdb089a198c322861b011e1a0c5e24e2f922a198c322861b003e023c0f280451c5e3bd43418f13089a2f12789c59700e2198c32283c306e20d7c1b3851f1e263c5c1568d5112b607dc7144f178226030c97880b10052050c9024f138c360dc41af82851a3a11441348c0a9deb245400f8ef50b76198c322861b0a3e14b47298683089a3264783c42b09553bd648a86630c8a186c1e1801f0dbe1b740f285931ca61a0c22683eb193138be48a86630c363a942268e630c8a007c28f852d0d06326421596ed003e3264322808f06ce079465f8e2f1c72496414a8c3e9d8301b47834eb9841e374a75ac2950add36ee3d7911e9b67016ca374d939e3a1b0c9a190dc9b1b4c24b834915841e3af411c8ee1122a083c75e82391dc20f0c36f853106e6149c28f81e50b761a64b7996e29afb1b7cb2849159dda244636186cf1de24d0c76e47ed8dbe57623edc5312615083e1078dce8ca7018c9e445f3a6123ad21e9c5d72cd50f3e33f966a841f0eec00f808f0dbe1b740f283cf007a194c2d0820f0b620f4c2268bb7178e245448883d10b261eb42e085d70bb217cc5e286630c3a3c9435a87f287a7083c2d886530b420f3c01e8135003e023c3f6937b07a65bcc3d687b51d024aa43938d7d19c2011421a933d274236cc3ed8ef09afb017489147ed826a3ae2107c3cf026a147c29687ed041d246e895925d1d81083e32985a1079e00f400f808f0dbe1b74107891b1dc2113448a83d1178a1eb433192211e1e4b646c9491b841e194c047891b089a19b45e2491b8b8e194c1e7801f1cb619bc879420f879e007c32f891b0cbe194c2d083cf007a0f7400f808f0dba0794770844d176e24541e8843b0f620114404820f04ba4e043278f0e8ca70f3c00f86df0ca63b942db86390cbe3bd4770891b8b8e43ca329c3cf026a4dec1e78135003e147c29684b30b765bcc6be81e50a4e1b7429886df011e007c1ee85bb1236140427f890f176e2eec2c98473177a194c231491bade616ec1ee808f0dbe14c436e852706ce0db46c686b30d72246c6dd83269c8b4b64b354d8d8b76007c04786df1b1a3c0c31c86410cbe097472280051a75391636e942d1c8a1b047318e390bbe4b7a6c6cf0b285a43726bec6df0b8e43cc32f86670c723c7c7438f1b0dea1b2c9f4902521b90f3e00f808f0a3e14b46be94b50956375c6c68039089e2edc48a83cf0a02142c3d69269178248843ff86b91e5a4f447898f170b8e370c6ee865f0dea39d29e8c6df0dba07942d885930bb217cc31c90dc9e5b007c7608f2d1e2f3c547228d93a6b238e26c6cdd7011e35f4a5a852d0a3e12ac00f86dd1b263c4c6c6861b089a2edc1e685010a1649a45e087ff0d723b0478b8f150dea4f4c3414ec18b8e19b43e74d8d811e52d46c98f13003e363475085b71e16399c7608ddc9b1b023ca5a93d11b2652047818d8d1a31520674386d11e154f460478f1d1e0634da789c59b0b4a3c4a6c9c08f296a3cb4a408d9327a23c0c2d28f1ca903520c2d8808f06ce0db421a944727420ca29e8c01f011e364c7818ced00ba00cca554f2d8b62007c04786df0dba07942268bb7122a14042858593178217642f986b90dea3cb2760c7ff0ffa49a49548ec0a57300e4b804ef58d023bd26cdd1271e35364e2d8801f0dbe32e469780330c7219ec9b98d329b1b1b446954d7d9b1a4ae400f808f0a3e14b4259937b0b76366c6be8d92a573023c226844f1b2a3c0c6814d9b976e14045e0942d0d72366a6bec6df0b8e35f46818dc30cbe19b431c8d949afb166c00f808f1e0636546be844d10561fda8e8c05d005e448e0c8808a9d830f4c00093c89d73147c29684b29d43013ca404e958d8a39ba747c08f296a4dea1fac8890c4621ca00fc3f9003e49d41fa8e4d9c9a101c2008e9c9c9b33841fd8cda87eb007c1fc927507ea33747268e9881974ae4670840d1d79007e00f806b0a4e0fd42988464803f01141fa83f9011e02dc00f83c10afa161410883f906be0db475095f323a24cdc7628ea507f63b8200fc3f9011e011405b835f06da007c75c94a127d9007e04783f9008a02d4747801f016e0fd41af836d03ca3a849d981a90196552c9e8820a8197023c02283f9016e0fd42988371016a3a3c75081a927664cf4af986df0dba0d7c1b3836d03ca032c0818e952c864fdc9e1825d050a164c31c865f1d82373c1fd8dd29d833b8472d8e312dfe175c3f08ee89d1f023c02283f906da14b40f280291d1e3ae61fc83f524ea3a867508eb91d820fec76e4eb9881e0ff475e4ea19d323a742018ea09d2b023c1b8835f041608442db82849d1f4cf49d9813287eb0fe41fa8e8f1d2a3a44047804500e202dc89196ef03524f6475c55f9852a2e72a50c4a123a13a3e1fa82391d1e3a946d8c23903ca16f465f8e39011e36c46a74e8f87ea107c21094a12bf21b2c3618e8f2de63bb2afcc5270786079428f86df0a620dcc2de86991de1528636e8ea12612) (q (ReplayFast.packedGroup 6 0xe2c9228cd885870b0c18096e705863a14180c239041e16f4047851f0a5a0ecc18042c38472083c21f84331cc610c477c8e911d8a5bc42de83c1003e1b7c36e82c31c8a38e2161d351224e3c542ef8f0e8473083c2de808f07a610f47508239058636c410796f10b82007c7628d890bae17740178e571d9a3a6471642c38472023c10785bd087a3a849f682fd07a65bc42e083c1003e07941618ed11b1216640178e570fda4aec71688030e4a081418a8dae8587079410785bd197e10f46bd820f2de217843f1808f27da08e40f285bd0a4e0f0428f86df0a620dcc34c843d05fa0f4c16185c11a9e09741e4801f00b61ed4044872510065bf42f885991e421f847374239811e083c9f6843d05fa0f4c66e8cf504723bd4674443d87a6083c2de83c10dbe14c41b9852706ce147c1b681e5087a337465f96e4887b0f4c10796f1087a17742f48d84887b0f4c047820f1a9e0974b78843d1b623b1472b8e2d0bae016c8df8ecc887b0f4c161820f2de2170400f808f09ca3c0c21e8d211cae39f4716802d1b661b2c14a8ed50bbe3b3221ec5eb041e5bc42e0808f1a9e09742de83c1003e1b7c29883730a4e147c0f286990bc21f8c21e865b1c9e3a2c74c8e248cb75ba402d86cb1ce21f8479244e5811e083c6a7825d2de23b247338e871c7a1784330805b0fc23c6a1e9c3dd0dbe083c1e086dd0b7a39141e944158aa21bd21e9c2c3041e5bc4047841507a613947338e631e06175c68a880d1cd5139600f820f2de210541e982c30b82023c27285d70bbe3c2c781843d2589139632d84e48f6f10bc93a465b8586083cb78808f003e449c78d8f0f1e06176432d8f25005a20721e9c3dd07a633a220ac01f082a1edc6698ccf224e33c23dbc2c3011e007c02e84e50f6e0224016865b1e06366c73347b7ada61c7a32dcd15224e34ca272c2c3011e38f47208f03101a344220ac5eb0586083cb78808f0bbe105432d8e3d1c463924781843d1a5a38d427286cb1c49196e10796f10bbe0b0c3da805d003e196c88f47b58bd6083c2de808f005e10f478190dd1b2a1b2c7508e868cb7007c3db443d841e16f4047802d2df63a8421e4415841e5bc42ef808f27da33e43658cd705fa1052161c20f2de217042de801f011e14c429381e50c360b0c3da865b19d219b42cb8cc319ba118c2f1940b199d330e669837106ce32fc2f08ccf0d0633c415495f88cb7023c1078d4f0c360dc41af828519e6330c10796f10a62149c232865b00d633f6089930499e759ac661c20f122b109c93a47b5841e5bc4393c23907a51b262ef966a887b34ac1f5cd3b0d963462161c2c30102083cb7883eb1b620f4c21e843e88ff016c87a43eb887e17ac1618081041e5bc41f5843c86033a8425742c38e4e19b410796f10b82023c9f6843f085e11fc2f1801f0b2e17c440187250d92353c30d837106be0a1421187db01860b0c1e081e51472023408481832d3e4c3c1804727841e5bc423f85e3087e108c217801f1d8a4d4c71c46c9841e11fc2de83c10dba0794327447f841e10fc211966a887f49d410743019bbe37146b98dc90b2e00bc3f642c3841e140493a420f83ca3ae46618cbf0b2a083c11c86c9122a007c1618ea51cc600cc22683d10ce2445a161c1e51d72330c65f85bb011e256c145820f04721b240408915003e0c0422682c31cde2edc361843f268639c2161ccfd0f6a1c9c3d88787089a00cc33682c3178e023423f85f389f64cfa180c1e51d72330c65f85bb04720c0466183170be5330e1078eb904721b2448a801f19e619b42cb8cc31ca638a40fb805b1aa21fe42308eac99872454107801f0d923ae411c8cf30cda33f493487ff1a16388c66196ea99e73a9471c80330b421134345cdbb07a1083e75c82390d92245400f820f1d523c2c019859b0d1638f473387ed8b9219cc9dd468b841e079436e86df1d720f0c3f68f1b0bc2164c2dd8f1d04723c2c36190dd062e1a2a3f6c20f1d7208e47858915011e0dc41b386450cce1fb471e895b0d060ab40858a388fdb083c7548eb904723c2c2cd86c9003e016c3fc8e66841f364c75c823907861b2448a801f011e1b740f28f030b6e1fb46be955b197e1784107844f1a5634cc68a8d110b3633ca107c1e51d7216dc11c820f1b1a3a926c9ceb9011e0dc41b381e51b263aa474785b70c8a32fc72982a91e0e38a26c9ceb904720f0c364801f0dba07940198d931e1616dc3f68d7d2ab632fc73185c10bc238e47878e99852a36ca6c9c6c90066020475c8239122a3a6421f801f0b364a6c3d6926924421ffc6c987ed1e02197cb0f4d938d92364ca648e3c9b273ae40f28cbf0b76364a74cc01f011e2eda364c915041e079436485b104723a647828f171d921134b3586df0dba175c2c989d30cfe3b6278bc20f04721fb43408ed89e0b083c36482391cae245432f86710fda3b22364c20f0d92374a717c5310a4e4ad2364c915011e38bc78b86c919da336c78187ed1e0232e432f85c31b853c061e18915011e1b7c36e81e51e0616dc3f685930cbe17042f08dc31a653a3e1e186df0dba07947548ead0b6e17842c946c9a04a0f0c36e81e51d1e3c0436786c91e3a3ca43f68d7d0bca556a780c3c30dbe14c41b985270a3e079477d8f010b6e1b0c34c8f04a04b0114047836706da3cb278bce2f0786245404786df06e2) (ReplayFast.packedGroup 6 0x17fc43f83fb103a475c1e087b507861a048d8481d90fe11ac40b83c10f6a08dc1fd9141047a207442a88eb2da61d7a475c26708d9239613396dc918323046a890c8918321fc1ff83c1213921fe1e190ac902f0f0c40b90ac90ab458c1fd9154902f0fe42c2857d0c0a205a40ec3c307824b2c827481787821ed63da91b307fe47523dac40507f64702294c5852d4112b68ec83fb238911ae3da846a83f700fc0fd446b87860f042358f711ef20fec7bf446b87860f042358407082646a2235c3c3078246cc20091c8886f15f42c283c3078212b2107c1a10b1615f41e183c1076e11ac10784370a52205c2af85470c7223ac21c88fb0c46428485f844f1f3a215408993d4902f06841db846b041e10dc294850b01f114a61db88e50a8e14a41e18dd3103a03e2294c3b70b1616141e183c5078e153429a966b08ca197415297051b8910de1db846b078a0f1c6f885690a1623942a38528841f15142b3820f03420edc2358437102e21fa21bc1a1076e11ac107881d07860f0421b867f0e0521fe40e83b707860f141e388e50a8e14d42a586ef136e21fc42286b90eb6433ca7490b6902f1914381c54d0e05083e1db83c3078a0f04293820f1b9e37c46e98dc11bae118c01f867f0cfa377c48d8de28a53153429a446b836e23942948642876f0f0c1e088171aa623042358dd107f60eda6a9c3c31ba60ffc1fd80691bbd23064608817078a0f1c487855d0abe14d2487c3c3121e01a41e448c1902e0f0c85c8d6f07fa0edc868481791820f0c1e08dcf215242646e68403103a42720d0c3c1102e426c0d0881700d2354c1ff90bc9aa7205c1e190aa80d30f0c85590c7118210041fc85850afa18142ff93fb0d0243047a49079217e08f411b85a1209e419c01f80691f4a5b6240bc1a107f216142be8d7b102e1812487c40f07f642b240bc1a11af635bc1e183c11ae6197c33f8681102e104c48783fb21623d1c83b90b30b4208f4a12803f04ce354cb6c48179af60f0c1e0909920ea428c85084070b9a182c7a2823720c601a414a8817268935ee1e183c11af64264202909e9af70fec20890ae9ae735440d04d6f87860f0485483fb217135461fc85850afa17fa3dac7b507860f046a84d539d264e026a8cd511eda100c7b74d51881e0ff47bb47b5882e1ed241dc83b0e11344616783932a9d277eb468d8292e30cfcb20471983c2078c3c74675856e49fa241c7190ce90ede6ea8dd7103a431a0d0c1a1076e142c24143b7876e009c00e80150046272c6a98d511a2220fc1db81a12a7225c44ef4d539aa200540138023003a0edc4e58d11107e0684280953913bd34b61c682cf0676347a374c0ab08710ede1db8d510dd21fa4688c74b242e235c22a8cd88dd31ba42a18558895b10e46888436876f1ba42a1855903420f043f387e9242612b41db850f0a0222d44e483c31a59354637488c09a770f0c1e095e091830f0484d487f8b0a163c36046e98dd2068240ec55f0aba48fa374c81d0dd21404287850b11824eac4ef46e9903a13a42a186e919a24ab2374c81d0a861ba43f4887e8dd320742a183c310fe1f9c28083b7241e272437492fc9a5b4f5407d95be90ff13a42ab481d89060f041e1843710fe17f440e892290ff20741e083c3086e10e42c2857d0c0202b4241887e937b1144850481d878220744de4d11815a18024f1c47313c6221427780ab118d26f64de85430aae0f0c1e084391a1713b427d88bb015621da668c38b0e96485c661d2b311ad26f61e084ad107e25c61e283c726524b5c970481d8fd212b63a59217103906860d083c1078e330c3ab8971095a12aa4b8c3c319a24f52487c44f089a33ca41dc83b19b1120e1e083c70a8a120c256c4ad10971a7409a8eee89070f041e396c683430684487850d275622b21dbc3c1078e1d2c90b8709244e04d434e84b28343243c25b84e91366212c2a183c3076e009c00e8015004626f42ab87e90e96485c38488d71b06489c66c8135006a033422480d1127e1a7430d87930906144c0c186a712e205041439689287e1cd49f081a903423ce4380490f89d226cc2a189b709fe26f42ab87e90e96485c38488d71b06489c66c8135019a24fc34e861b0a0622b46d58971050e243a67cc0cd19e73ffc66c4cc3a42e1d2c1e0881da44e395438447b587860f0420e840b234d1c9e2cd84192c2d0c462d191da861f0c4418746c980de4cc232dc0590cb51a6602e80311b4519862ce85f08cb700c40c5808a8bcf016cb6887af087d17961c894fa89cb0e24312853b0dc9077e22781de89731a0c1418c02887f168495c43c98792432485d8405215910f621e901b097a42da21ec4bb097240821e9c6fd218d0f261e490bd081242aa1e4c41b080642ba17ec59d1bb90abe2ea8407055d0b0e30895330c7108e65e785ef1775023e029801f1aa652e200fc01f04723b7410796f1011e4fb41e48e8105fa3bb436786c505850f2636686d505873bc42ec8ee0803f007c047820f27da0d7c1b68d6e803f08e410796f1011e4fb417e801f0bce4af410796f1003e17746ef401f8472083cb78801f0e4e3b8200fc01f0472023c1078ef127da0bf43618eec803f023c10793ed05fa083cb7885df0bb2179411c801f1cb63af47768e311dc23ba42cc8e8c8473083c11c82c3086249d2161c20f2de20b0c2f286c88603)))) (q (q (ReplayFast.packedGroup 6 0x7600e8015041e205c0138991115a13ec99f89c4804f007410780690a2604441e183c525b50076107801d002a1be200ec817004e007408883c525c20fd4343843521a1009e00a801d015a04442c2857d0c02439486c8027118e268c19c9097069e35740d040278cd2421200ec3c30782007485490b91eaa00cc08890e507f24dca00ec01d041e1c0c01385108e0700541e183c1210e42247a190970066017437e865f0876422c3409091089a3f3a288c511002a0ce419b896a8a23005445483351145007600a81111a760d3c00e8703004f599c40b401d82220f1497080151a760d3c28883c10786197c19881110b0a009c00e81810e06274c08588170456357485490b9218e408c79c8d952d36382cb48887e8a2334ec2c2857d0a2134ee69d83f902220f0c1e090e5215242e47318f549a77363469d8015004e00746e681810a0a1bf26e6ce55046a373272ac3c31e7237341fc811107860f0411d8e5520c63cfc832906d1cc700cc9b94e5582220f0c72a8e631e8e3d3c8938f409cc704441e180312d9e1c7c910936721664d1483b4e5582220f0c8239057224e41326c6c3c3078210e2432c0fb10c9354e3f3855a927f0e6449f4d0b86764a024fcc4fb0aa9276e7ee95eb2301008e1cd9258802b0054b58802293a704441e1846690cb584482f458f81d609fa00ac20f102e36341078817002a163c41b879f042621422c7c0152416222492d8864802b008cb00920b004e00540b1858f13b627e44e949db87820f1c6a949d3841e205c4bbc11107865774ad54951866e1b6a49fc33b28e924d62a784e691ff1ae466048c1ab8249e22c5c10b055514a6167833b1d9512b627d8816842713ec2ab4023841e205c4d98213095a342cb2d8d8d0b0a00741e281112cee03ec1e184630a9e005401185290b1601a428995992b0603da2c5c9b709da56aa256c9d31181084e10990bf0b1615f432042138426342c25642139366083c40b85850afa3634302893f00d213a410989510aa61fa490b925b28aa24d2109c20f102e26cc49f806909d215f42c286051b1a084c4ed85530fd2485c92d945512ed084e2be89b30b0a1814317834107320054011920b1ba2084c07b88ff209e03641338fa89ca309ac13291668cf3189c33c49b38786044423380fb136613a410788171b1a56aa685c1110b1615f4320868293670f041e18439041e205c08883c51b1a4b8423380fb1a1656aa49fc9b3127e18bc4e24e41803e413c1338e5a9c4b0dc472848b5a4aa558243bc6f31079044608883b7902e083e2b583b7041e142c4e2487386725a42201c38f080504466c681110dd3191494641118c8a044437489b300d213a471246e9822219141e1853908de1bbc945884509d21d6c3cf81d703aa03ec0b292b12d5226da088c1110c8a0f0c1e283c1078e1bbc422875b03ae03ec232854f07ea4a2c29c88b52d350fd627486e9117504461fa8645078600741e2802310e614e432b86ef108a1e7c08884650a9e5aa443b4d7b871a35ea4fcc3c109d212c24f5d5092a4d23ee10882808d2b099c34a48cfa9c61bba442c44f089a3e72437c86f110a47e4363919c910b1b0c36891a490df468c8fe86cb23ed068647d81a113f112b625689f912a2189c4ed45118c02373221bd09b1f3642fa1fac5850b16197421b83c3078a39042a68465021639541fa85110a0a083c4f593ab119d0fd643788850b1615f431c887307ea11c42f791dc9cab15f42c2850b0bfd394600f82809c8310dc27486451c813916055811c9c83205c712cd8d2515274e23a846f13a5100e20182a127cd36ee1c38269038534fe1c38d3e93c7483c37749c3803e0dc41af8280886f19142c585850cba10dc4e1856b102e0f0c1e283c10dde21143ad879f1c4a14e42ab85591b7610e408589e30a9e1192712c3c307820f1c0ea81652cfa22d64e48cfb1ca222d24e1c56b102e01a44e186ef108a1e7c6a089b2886f15ac40b86452d36389421b8dbb0c8a5a6c9464dbb9b762212712c56b102e01a44e189b308e64a326e8c391075937361e183c1087536ee23988728aab14f42aa4d959b2a26aa6d9c53d06fa4a526d8d6c508e65b026d7c15f0965368e94883a29b3758943f44d958342237a6c9d5110fd1363629d853913b515562aa9267282122ee27d84ed117527d600f93ee933f08f43024985a6e2070240bc81713ea06844c24923866a0dfc491481793ea205c4cf837f004e007400a8023066a272c29f8923a48a496a47bc64121b5205e4918341102e23dc1c883990759362635390da8b1f15f42c786b09b0b15f42c78d5d0d61261647b8d5d130935f61e083c72be935ee19d911a9ae703ac730490f871a243a6b7c4011e95354e29b84b29aa30de4a8e94d09297494c3764943815606d2487c2cf06760c1a478c2cf06760e6419248c1936611cc4e1487f911e05ac478485582ca1acc27146e987860f04374481d803e38447858f1b1a5e527c73344ad895a274c317894a895b188c312894288d70e3ca85440387364ada034c46b103a100c4878069095920761e0890f0786426240bc1a113e91ed62d196d8895b0f0c1e084ad2356106c8d344ad8812100c8da446b88d60f0c1e0881710fe1ed411b8855103a44f446091b10cbe1ed433f8681095a4ebc8e1491b84ca4c1a40ec3c110fe1ed41fc85850afa) (q (ReplayFast.packedGroup 6 0x19c42d18031254e1d8c3b387870e4a0b1415f839f002a0134279835f07b615fc2f68d5f00ee030c69480f68bdb007c706803100ae0a4c0448e39083a209c77c84ff0df112e62b784f30fb612e47708f0b1a5619c42288c0b148a17b434144b98ade1f6c279801f0db612e46768cb908a21fcc5c589410b7232fc12244b98ce6107c25c47f38ce61f6c00f84b9083e3c4a3edc01f0fb6231c70847db84ce099469744b9897217b452146db87ba007c8278ce11a4a52bc2dfc75f244216fc71881e7197e16e43f945bf80b65c2a2b7c4f30dbe16d432044f3803e0dc41af827f246e389217bc4ab1bbe16fc6f8801f0fb6413c74e85a905ee3ba427982f71dd215bcaf986df12223bb42d986408adf19a400f904f1d3a00fc1b8835f04ba09fc39e87630ed21e1c3ff93bd0832338436d8e31052a0afa17bce9d0cfa0bdc670856f04ba18fa2b7c67d003e413c01f86df0e7a1d7c161863924420a2c2d9856f0fe73bb436188ea85ef1fcc36f82f70afe18e23f9c01f06e20d7c40947db8b7e37c400f837106be19cc6e784110fe620ac33e89c110260bde45d83710a4e0d9c1b6852d00820b0c17b87db054e209c1198317062a3cb427042f7802a01041b6852d0226030c17b80b2917701c4717482b9bce33ac40547f38b7e373c3f9880b803e37023f9cdf109561fcc20886730dbe202c53f882b26be0a9408e482b83ce14c4293846308d232fc07d85b31bd21b0ca8a480b8822166c33e8de709e713cc9de47f3803e09146e284110b3619cc00f837106ce2ef433e82a9172e0a5470a8cf1007e1fb236dc01500820db429681e704661b2403796db287204ccaa545bf9b9e12ac00f87f30db616fc41588bb12ae413c776880b122257ca4abc015117619bc00f86df0dba11342088c99101626bc3418e190b26177c3618e1c9177005400f837106be0a0436f86dd1c1a3b84133844d0ce22ffc605894107f61a0c9a585929057005400f837106be0a0436f86dd0b82164c4158e0d1dc2099c22689409057079c2e285c9117638c422689ae8db712ac3f9801f06e20d7c14086db105617142e488bb11d611345ff82671c3a0c5c6fa48eb9de20c5c71848bb882257ccb7793431de11b6e34e801f06e20d7c14084ab066238347708267089a19c45ff8c0b081e1a0c36d864513c62082415c5a1003e0dc41af82810cde20ac1ff84112be65bbc20c904f1c82338401f873d00e206a43af87632442202445d84551a4a4ce40208d57016e361c1198e30917739045c5938104665c246c38e30905719bc2d0801f1016413c226882b0be1202e33785a1007e099cae647f3803e3b947088f0b0ce616a420887f30b8a172486e83171c791fce3e784f389e61ffa255c0151be2007c36f83710dba0d7c25581e70bba08d418b85930c0e2e1499b85950b5e19fc140880b2d4a22ec3f98de3003e37041338b888fe7007c3f98e011d52099c29885272abe28a23f9c0150dba1b7c0f385930b2a0c5c4ab8ee51dda3bc43468ee9003e413c0ee83b90c16172c3f9875f11d5255e2098075198e147c29693310965231e1348d0c9177007c72d8df91cd6399c7298e6f1ce2077401f860b089a0ee42e58958901737c425582350c0e19fcb4044ab9be21b7c1b88367101612ac2ed84610cfe32ea255c5db0a3e14b44c884ab1322007c36f837106be0d9c11f88bb05520a044d5895719e23bfc7748f1b118e1074338893b1346300a4abc01f1366255c7048e3519ca25ac77d49b3803e413c7188ee504ce0a5433289b292af007c3358957199e332c676829504ce26ce5f0892b1345255e00f841d12ae38f47088977852a173c02d946d2d9d255e335895729be16bc2fc95e512ed255e00f893b12ae099c14a8df4935708fc72f8e231cb639ac66985cf083a26ac26d8e710dba0cf4a358e949357007c6fc803100b6397c6d4818d205e022a4d1c5f929bd26469a1836d06ce501a4acc68d12b21f424bbc01f1c523aa466d8e011d5a25ae133847e901737c446f83cf047e374c36f85310a4e118c9fd85d70b5e1974726828b1016371246fc3cf0c0d231e00f8e1504ce3c6a45dc5ab0d0218e2456c29517c112ae9b79337095522a62bb86c091470d9c1b69594911f0ccc7694889890e13fc255487f809a54f2434c251197a0e741ba8d17013601cc30d82fb0501215600a839d04a20b3c1518efd03765a8ca3180292c363642428c38b01b255aa40bc36906b60c0a381c2651b1d161600a80e727bd14461e38ab3066a2ac21e3c33706722e7a1e1c0150b6e3c2217dc01505f60022107c011265d00766418c651aa2328a00ac01d0d66083c00a83c3078e05ec49a44ad86f25aaa1e2c33f2885083e107801d803a5452107c6b9041e205c4d989b709ee25dc10788170a7227221dbc3310e9904462768ccc803b04441e195dc802b0edc2c28015003a13ec447401d802a13a400e815f1af9007600a855111761444256801c87831e841d1401d803a005427483c311460de41d183c50f4100763818015802a00742c288df1b0a005400e858511be26ac29d85570fd2485c92d896b07820f1c2a48dae803b007499f88888e07005427d88a88b0b005400e886910a215f627d833907eb14f42ab9291255506861bc81a0878b484c90781d510aa1bb20d0c333074501a61bf9292804f56ac94982972515) (ReplayFast.packedGroup 6 0x544b14785802a216236fc0152ab5194600a865082af00540ab45c5802a49ca2dfc0152a95164e00a8e168a5b00543de4527802a50a2279c01525d9134e00a92d887d700542c94029802a00a21b8c41327090db6023842707b50d9e02793f0841b3adca5d40cb841a032c1b3836d06e221143ad81d502ca0c921b8c20d0196228c37642078a765a2a065c7af0fc61ebc0658df1041a081c296878507d60dc400f8dd31b82379c6eb8da10b3a019c6f943718a4e01bc065820d0a5a1e14298846519fa005400f837106be37c436f80cb26be19f414086dd25b21ebc10682070a5a1e142798bff0fe616fc68443eb802a1e1400f86df06e214c436e835f0a4e134c2e292d926be19f41408465103a13cc5ff87f307d616fe00f85bf209e3af477294af0b8e49f43fb45bf803e0d7c1b6844f08a216fc7438e11060a3c741748be68fe7399c72d84511a29171626987852df220342e288130cd21fcc3ff880b0ed22074a4f8d1901ea340ca0b84a31a392076020944e90273c943658e8a901b1714b7c8de70cd21fcc4068dd28fe7007c33087f2901b1ff495493751a851fce6fe86cb1c391f6e25283048f5f083410387af0a59032e10682070a5a1e143ed80cb0fb61f8e10385eb041a007c1248df10a5a0d7c1b383ad0df22eac2868ab50672372a3edcdf1041a14b410396f70cbe1e141af8367075a1be43ed850d044202e23edc5510516007c6e48dd31b82375c38189031a12044c6a147af8f0a374c2028dd68f0b0db441384cf06ce17a4b3d83288b8b17142e18f248db740a419445ed8062016404545bf8b7216cc7544597a44e15be92a86ec8a5b081c1068ddb0daa372a1e7cdcb05d237a2175c2eb079e2fa43118bee879f18bc3128c6685d731a45f8862718e9081e6ef820d1be2007c36f83710dba0d7c1e786db28d614b4b7b8681050217b42b782070b2e0bac25185bf209e3a041748eec8b7f16fc3c284131cf20ba47584785977e2e2435382671e3916fe00f8e011c22104c2268bb68b2f007c1b8835f05022e845c385bf0826101c2cb82671c024dbc70245979d524dbc764456f8ade334c2cb8e5a8bdb0054b1392ee8b2f2e8420984071ca64dbc72b4207803e335c66585ed040e33d2296cdf1041a14b436e86db28d6147c9518015003e1b7c36e85968db7005400f86df0dba0d7c1b6963f0b2f165ca6f85930bba1b6c12086068db717d446f45978b0e5a0a1e7cddf1be208341b3835f075a1bdc37c83cf27d24b222b7c01f1c9e37e41748e6e85d7007c2b78dfd1c320bac6bb456f9b320ba41778d80895716ac25544f3803e1f6c6fc8d1504d6399a25cc06f046e4eca255c6810c750bde6cb87af2da10af61198f1e841b372417b820d008e4ff415e42c58a865a4215ec2f7041a011c16282bd04661b2405b81a90f090af61b88367057a0f2615492c1054d0af625582f7041a202c16282bd09e61b7c1e484b92d021b6c32285e10cba197c2ce86ef108a1d6c0eb81f71b8912e62308cfd0d061f6c40e8c0317fe188c60243c98a62149c23192c108c90b1645d820c857b08342988527254237c425582f7041a202c02384f3003e14c429385970fc608cc1e488930fe60af425c8f0b0b460b1225ccdf109560bdc279820d1016165c3f182330792011c00f88930fe60af429885270b3a0b1623284a1008e044c3ed83db0aee128c25c875f0ec648843c387cb02161f6c36f865d0cbe0b141cf86f90aa24d647648ebd1a42114423d44b9a89a07d469b82ef1a050af61b883670d060aa437b839f057a5a042b7811309710af67708f0b1d8a3c3c133867105791fce71c8e2d080a38c21e4c59707911f8e02380b703520f223c2c51f0a5a50722cbc04706be149c28f8597016e06a42b18fb30df1165e40584f306e20d9c11985971dc23c2c71c82670ce21b6c23086831e1e0aa445646db9dc23c2c33885a304ce38e46af829300c20afc3c287830ed21cbc9ad92a68b2f08cc2cb8e31083638d49a184a11a3639222cbc80b046613cc36f837106ce165c15396810bc2197432f86db0fc60a4c6ab841b1ab64d0c2508d6b0d86359a3f1c0150dbe1b7449585930b721f8c6ab8d670836356c9a186c31ad51f8e9da90ec8db7099c6f1459786e20d9c2308683055233f425c856f8fc619bc77244b98fb6302c5f082951e363ba42288d32841b0bdc27984ab1be2007c25c856f0b2e1b6c82793f31c1a38446658e0500ba08340158fd08db7007c36d80cb171209143f987ff0ffa1da4954873d000200c49e48cdc8fe71fcc7728ebd0cde171c33047f38ce60bf433086b7062e3b5236dcee11e1633a476285a30d33101c34c459789e61b7c2da863b0cfa59aa2b7c4f3003e1b7c2b785b5246e18ec32f867d0b2e413c6658e051a1a203470a459784ca34ac65c92e31a4115be00f85bf0bda15bc7088f0b1d9219cc971456f8bda1f6c026801f04ce19c47068e0500ba3f4225cc2f7095637c400f856f097217b42cb8e0d04ce3c2a2f6c01f1996099c67645979be212ac17b856f0972378c2df841f0ce6007c2cb82670bda09146fa8bbd03ee1a0c2308d468bdb007c0f38cbf0b72386436183171c3916fe7208ee489730f7400f84b90bda413c67080310b7e1cf22f6c4b90ade13cc6638673083e300c52192cd0d0512e625c856f003e38347708f0b19d2))) (q (ReplayFast.packedGroup 6 0x234e25b88fd06fe33540b281eb03ca056418183570726234c0ea92130f420e94b5c82b311f212ac46a4951a62a1514a7a494f97563e745d08cd71f29251e1328df692834e541d148e186fa238249dc1d728361bba470c53d07465a443d080cd242623840eb493189f624b629d855691cf04d490c48e181f60462458c29b052e44ba44ec37906f624c2426c89d28222352419c8e7116250444ba44ab83ce07a4a9d43abac4e34e449d4009873200221b5c53b2d3909ae32289db052e0a547ec41638d4e25d2004c009241615fc2c886b102c60d7c13583ad068232e2135c1e51c3239bc13396311e39058e905857f0b220024358858d129e332c79581630de618ec4a389411e39058e905857f0b2200243588ccb12023cac06586f50bfa0d04abb40ef8aae499cb4b40098afe1644255836b10660024470838d07220eac07786b102c62134135861b0d12302c80b8ccf027a338447c484d82c6186c450884d0c4a261c344826b8b0e15fc11f860526da10d425840ef86d620cc4708391071a0eac00484ab069a32e42bf85910d62186c2c3801303ca008413580ef0156181434489270c4a2492470c009095607a40f5837503ca36fc1338dc68013482c419836b0afe079c00981e9003616440f588e106ea002467e86b102260a9c4968ccb1cda390c1498d6491c315fc2c883910d62332c0b18901069a254a0b1c013004a068c0b14833875a20cc47049418c46250248dc6ef0cc61562470c38d1262253c1c888d303ce07ac6639246906720cc1d6484d83ca262468688fc90670dac255857f0b2207941bb838d0722246c41988d11212150c3588cb9248e213413548338c4a1644abb946b1066161c2bf801303ca00844c385ff04d602b407748338b2255dca3585eb0026079401085fd27ba25bc46c88f311c2340c27b853b04d65a74077883301521c5c4a8888a92df07942a18cf1130225bc27b8ba10aae499c46b4cf1802607940108d0919ba03bc678826a9a13004c012816303ca34340f381eb1142489c663c82d241e5654376491b931223f4493891b27ba27c469888870152232a48dc9f70c4e275a135c91b04d609a4883491b9f4e099c7d5436b8956246c68480bb07220e341b58cb9198d343609e8d0c998f15fc2c881e50d6224048c1826722590dae2bf8013004a16440f2836b25d61ac46638ccb210a099c82e4cc783ca460c8968cc7202d34367f782671fd5342648d83b0998f099c663491b895607a40f5891b06ea246c1d681e5036e15fc00980250b2236fc6e38267120248341b592eb19961ac44a9ccc71ff1246e1d59627124e24043178912909b033441b871b038512ae04d84ab24951b9e208945089570e441c6857f0b22079437384ab11a2242449389010d621a9c48d44ab87220e342bf8013004a164425583ab25d621343588d18895716340f3801303d216440f280212aee02ec684946b095603bc089907d2122415483590db054e3f04174829312a521361c8838d002600941d592eb109a26244988cf303ca58c45d5491ba102246c82c484d8afe164435881e51ea11b9e1c8838d073e15fc0f38013004a16440f286e7126224044698241048a0dac97586b11a1a225a373c391071a0e7c2bf81e7002600942c881e50dce0904122836b07564bac3588d191a2a4da44318d0d109934660f28f5111b134561cf8cf311962624686c58d0afe079c0f28f3d027a3fbc7f68ff500b618ec33d865f2c7a3fda373c391071a234448489270a8634343a988390d4e1b9a686cd8312250dae0f381e506d534262c680bb095616440f28f9d212241545d5946b12620ba486d4d038d4e23f267ec013003600840db80ef001133d60f481eb071e594cb278374930f261c35389f699e3221c353886299d7006c012818099d316342bf839719cb18e4b294ce191fa18944694cdd8152589a66dc3832b25335e1338f9699ab161c0f385910d820caa669c6c7212d333e4c48625130d332e49886a7129d228645086a71195331e4988897027a234a65fc7a324fd32ee48489270afe16440f286b10d4e416265cc9090d4e249a63acd5111b1302e462862511952eae5d0905504ca41f25d0c26b04d2411a559c8cb13120ccc4d34ab1873a094415681b7072e0dd416a82d70786039407680288147028c0ff824093c7088494049d3abee291452586231499272616788550dba007c7128785060903c600b800d01e1271666a81d493830b3c19f8306936f0acc92149b38a7226be31789589357152caff49a3a562119c0b28645264926461bc921c930b13bc0b58e6892d71f9c109496386721d46a9c8751255525661bf953f0749255e1f4967c878709441e1491184a249c41e1c2a724920f0c13f474786fa26120ccc1990e8e0e8a475d21303a9237e2439328918f0ce41bf8ed285ef1d2c90b8709247a1b8a13ac41305ed0876018805b1cee0872052c27504f20dd204cc0a5013200a245dd3f526511a2e01984130d1522b606180490029228e20b949090b301849a2482b8c2219022f6c1850bd9207687692d529a9021630885e107d500b602b802d01091e36093878d0e8205c2406c83f108a1d2c3ad880c902720b441b92130e362036a1581d68fef101c0464015802a486a3f9c0151d11186600a86188fc700547714659802a1962327c0150c9d1ef600a8d288f5f) (q (ReplayFast.packedGroup 6 0x49c432b839d2b6a0944153822513ae0d7c2df81b906ea0e3c1bb80e901c603345589271139232f41e783ab178e2ea4595833518150eae1e782250f0a149c31183ab17462c8c5e1854319b62adc0a3850d02e606ba293cbc516522e9c29f8cdb157a051c24581730a4d1e161e7878519e62ca23c2ccf316462c7471d88390f5253421e7cbb3176a2eb458f862319e50d7e1af839d0dba244406689c324e2094415387850c36007c2c795b5139232f41e78ba919e62c724ebc39d06b20b5416b85bf122127261c989c893970cd401243ab87560dfc5e343abacd20eac5d1833513ad0eaeb3489d707562adc0ac966906622f1c16789cb0d3a1b4c4e08ecb0aae4a4c1c98b230fd22e2c3a592171b76579a4e5cbc7066259a44e549d7804a0e8c4e284e909da13dc3d0816517822edc90981d701f6507a4e5d2af105a348c3a68b98875759a41cf89cb09f6155c73487e90fe21d2c3d481a117460b3c4eb802506fa0eac59149d78662061c76592031645272e109869d0fd2485c9578bc6911f39447d440a5803e0292428c379111d202e2a08850879f0f3c4054367803e0d9a4afc03d07a9218e15a8862927b007ca5c492b803e523246ac01f1bb1231600f93f0913b010c76048978732342a444c545111112e621a84b88d9308cc3644653880a194a441c01f286d21c610a93768c33193c30c46e187021b82179c01f05e5218e1c48fca90c300dca66484d8b5624f217ac01f05e920ce1a591188d370b5c34d43ab975a06846ae8ba28523121c2808956851b13dc256427d8e9a1e820f5d5130fcd00966d1855680371a041d4957680270eac1e48013071e594c0f481e504fe006c0758861073216342bf81eb0c71008627d8206803707a40f2838f04fe0334b29861b0036259c67988d480370e3c66a9653073207aa009c3c9075607a40f280132ca60a0c9048377072e03340ed8021134e006c46e402183b6033444587510042009444e833104fa249c66e8ab284fb03340f381e511ae1d243a98839244e0b7c1748799051a4112012c88b110e150c19a96908043222c4b3801b8a86528c46b401387920eac30d8cf1004a0d5c14881e903ca09fc066861b0042079c009801b03ca221c438885706fe14fc3728cf510721ea41d18331048202cc19a88d310c500860f481e50b1e00844458c0b19e60cc44938cdd1255009630d81e903ca0a44419858f0042222c3a88541004a259c4af8cf3019a09fc1c9896f03b500960f481e50b1e222c1be81eb004a249c1c9827d03b6564cacc88ca9067186c148886103d6221c1cb802485230a4443082b711050a460f281e90b1e335444583770726076c14882b713ee150cac9889711890a460f281e90b1e1d44445896712be336448288370e3621341a289f0804b222c1be861b03ce079466c8301105a20dc198871b11e61c240ed82dd05ce1e64146829121f219f487b402183ca07a42c787511116004c00d80250042275c4e58cf319b2380c066883712260cc438d924119ba20ca67ac88710ae0dfc29f85fd0dca55dc41c83311cb133c630d83ab19e2033467a41eb8c36026c92581e71b8a37c414a867d03d533d64d38cf311ba03ac4334cf1875607a40f2827f07560e5c46e861b134e0e4c4b48cd9106e1c6c2a18dab114e219c4868ceb868a3372495c339119523661ce9554913b004c00d802500425a44605853d1395225e49283450b0e15fc0f381e52be224922c7c3970b1d0eae1d5890090b723641d143c983ce07a41ce83c88757225c2bf81e703d2216c84b957720c20eac1fc93fb21260a54495839d0551216e0f4885b113a24de1ce95fa913b0cf40048937113a225c49583a319cb1e84670d213241e335e0eb82970ddd225e1988cd7112e337442d4cd78672002449b4cd58b1a15fc6724ccf806e4a6495348bb90ca22ea663c9250572240263ac5a70439302e2a0969093e3161c2bf95772c4e02b42ff49db99ea00224c0c2b7243e553245dcfb51f860a547db484986fa5b2a409c3e911751e2628280f885373ef4833829b21811aae1be8541038119de33b86ee8d471d444f841db83b625a21d3c6ab0d4615d20edc88b0ea226044c488130a7a302c3a889811116262429e884906fa076c4e289db2d225b2c94983a7024213ec02f878898171b1c3698ccc902721240ed8eef2c2a20b441b92130f3e24c40eb81d500be04844094751a7d21d42473c69d11cd279eac2856093c7141c99349db8a860df40f283a312820c04b4887a304d23c3466541eb83d207ac6f28de706e925ee286931491e70e4c47948fd867a278a255c4ab2c6d23ce0f581e511db0c14425c84b06051d4644585910b0e1b040f381eb0ea20cc419a832b064e0594675835711a625ec995953891a707ac0f28ee68ea3234c3a889e691a70df40f285430ea225043a3869d0d4e04d44bd8309067a245a445c8fd06fe234c445833911e623b487f953891e723cc47e88d31116261e19c837f0a9625d627f8487074635143d048f391fa234c44585f311e523663d09213241e24ea469c8d3068a2342469c8fd11a623b40bd897511b225bc4798d0306fe079c19586b30dda20fc90b86e30a6e54924bac1e703d6079419f931306ae3b9a4b7c53b1245234e469833f18e9254e29d961511f34994b5448d3896e33540b288fd06fe234c46c83351389) (ReplayFast.packedGroup 6 0x36c7a982af045e01bc04789f5216e178c03190e324ea0fe49e48d6d0f763e849dc8f031aaa4372157c0db1ea600b486b81f3a0de43b43b987bf122a42dc32990c481b716f4029802d21ae3fec06d8191030a4254810831520de43b43b98725223e0fe41ed40db9bd62074837927501b642dc49e8423045a064e48390ce81b749d41fc94d50e3e4aa402b93c8805b3fec1578fc52106064c85b802d20de00dc2d1905a805b14cc7a9802f00ae51842d1804d20b63e8413280bf005a0404145895b046a425431e8da50ec25352016c0bf005e1cc4399872b0ed21c8c06d81f3027a00b20c9d0c5055e3f1403190830b5e3fec18885d703260b9c17f906f006e267c82d42ff8b5e0bfa173cffb055e3f1403181930622175c7a9811d005e101c9b3906f07c610bc84a863d23a20b9c50387210ada06ac3b48424885f08d4a3944259bd619ea1f1c2af023a3d4c7fd8425219d064e1ee8deb07f210cc2178f53219e00bc9b3819320de021c390871f0ed24aa41f183e10ada10f433dc079062a24ac84a944920b50c46157910285ff08dca3242e7880e4b12157cffb05ce01cc035807700ea40847a990b720de1d9482d9083005e04840c28055001a0bfc86782af212a08eca3994c10bae0b6c87181410ee24d12157c2af21890b9e173905b06221edc867431185ce416c2d18311216d168e029946086230b9c82d8d491ea637ac495906f1ff6064c017805b08164d52173d0c51ff61d9483785a30622433c9c38f5310ba08d484a863d09423fec84a82e71ea607b487383091c26280c02e81ab101e42da188cffb0eca41bc2d18311084a3d4c11b8047016910962748081083a064c5188a07046a06d2188c4e91ff6168c841803b07f210cc2128f53216e064c02e87f726e60c4439090e321ba1da489082a50cf608d490090951402283c15a8da48b47420c01d85af0b46433c34c83f9086610947a990b7032601749b9831121c62b1c86e46998b46433c84186991ea608dc08596a48d3300ec040841d0326047c04692370e4243743b487b48b47420c21793871ea6047c026923728c2437485b85a304ce1a623b2c03721051d8e0c2868b82421d9231ec1950322433c2518ffa8437433c25080b38da2439a042c49308bd00de01b90b704363d4c04290a70a66435c862867301663f1423090e3052a18f408987031f4118f604290a704363d4c01b90b701663f1423090e3218a14cc86b8047084e01c40f6821511261f3c20d90ce8167086c7a98037216e0214853853321ae43143398427052643b4381876f1f421e1c91b82bf04ce4372042d0c5010a3f1401b90b705b202147e2821b1ea600dc85b85cf0cd618f40ef8fa10082044c96390d7085a02ca31ec66b010a3f1401b90b704363d4c1fc8411081e435c86785db2cf6408403287e104ba099499c8fa0888b118485b42d988c2438a042c21b1ea61a2c7d0804100c20a4c01b90b700e243146dc90d70bb610b4222863d08da1d7c3b1872f0f0e040415f80bd0cbe19c486e80130b5651fc04282d9005118f601b90b704363d4c21685db04ce252486e4445806e42dc10d8f53085a01c42ed90c500c203ec87196770cd611143f0825d04ce43742d5863d0d0243aa345c5a904ca02fc667844f2189086e10d90a7100a1fb486b821b214e16a402d90c512ee1a2c6da90e3089a09749d190dc8fdb086c85385a9006210643f6421b80b600dc85b821b21ae20449a290ed21c6242e2308fc4902300c43b692210ed2242ca5787b507f23e8491b90dc843700c402d8037216e109440889b51f8a0a4ca4d87210e3e1da491087b5043643742b69237289a3e824dac037216e11844bb90e290232044867841d2189204601b90b7084a176c01884a32cf63fec8108205030a1c84408876921c64dac3da867b21b9201620990c4806f201401b8f53080e431201bc805006e429c488c3fb218900de6a48036900b0f744024037a1ae167448880371ea600c43f6c7ed218900de48880372189244686b84052189242e018871f011121668ff90a6806f00dc67390d683eb26d46ee4037a7fe3f1403580371f4201043ba81130ebe500c8538433246e4e7486e823f0b461ed41339095007607d47fd82e9101312a48734037a24e438c0ef90a70866503401b85d70f6a522486e90e70cf651fa059c0b3100b4d4c85b419b89c610f45dc40b3842a01c49e380b3047e4254195819b28423fea3e7c07103da0854299842721ae02d4059859d0ff2090c0ce806520411ec633485c3083e201402c87ad862a4082373c22f04f6420c837933910b23f12318c5c30cce10443e787ff24d2166c3738d79000200cc82d8f53045e420c3fc906e88ef1b4484a43cd889a199c2e184110b360f3430587ad0f624aa440487cb07be18c423b853b0221241e36a9094857710bc21a90a71ea611342d0803300ba0aea3c2c3370d4e53ac37040078066001ca0b87210115149e090818702e10f3e022945a875706e42df96a286bf0f3c1ce95b504a20a9c11289d706be0eacb51837506ee2ac493889c90c8a32f42938785120e242c58e86ef264a43bc2a188450e921e840e0875b255604840eb818700be20323c2c33504fb09f41d145279752517cade43cf873a56d412882a7044a275c1af83ab2d460dd41c78ab124e2272465e8bb5173e52cc58f43ab873a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14400290831f8a3e84862802d214e113c05f85a904ca333a002c0511f4237ac441905b00de217c890908321c64314132802d214e19ac00290b7259210b4a4593a880a300b48538deb1106416c2d4806f10be0e740038ffb00820144890829f02261ebc9e3942f016242dc1fc843502e6433c810806700f101467e2804100de217c1ce8007218a017402890b7085a508c2964051a042017c01690a71bd6220c82d85a900de001c7fd83dd07f601e48678435057a014405b4079887a0622028cdeb1106416c0038ffb0bba06bc0288435266e439a02ec041005a429c6f5888320b601bc0038ffb062a4254a6b90b707f65082028c02d214e0fec2534007800e12dc0288f5309724b248678d6308790146862802d214e00cc20980512042016402e905b290652d484a90e703161694043872124d20f44226844f21ba32dc7d0405da18a01448108059005a429c20980330bba0224390926906e243745c290ea80a343142ee81e7005a429c6f58129062a01e42fb909506ce0a2c82d8051216e203c867819500ba3f14456908305123e8202ec02d214e104c019805704ea022c7d0871f00921cbc9d6802880a337ac03c836720b600b485390c5082600cc02e8089005f505c3904007805a429c003885f12b601bc85b8f5308020142003c02d214e001ca41905b0b5200fc18a9021005e3d4c36483f9085a42dc03393cd07c100be862802d214e001ca41905b0b520c548108deb1bda0164209802f1f8a0a7c841830f10c236d47d0825d018601240e380f6805f00b485390c50826020407d802f023a28d402883e9216d00be86280fb005a429c20980810421001e01690a7005e3d4c00381ed218a104c108c11d146107b6003802f1ea65a948628063805a429c2098e0e800f00bc7a9909503ce00b48538deb07f2018c85b842900fa433c8628367032a416c0f6908303be3e8445188ad0e3e408439f8059000e05c20f6c02d214e16a47a981951f8a015ca624063805e0fe4028cf5300ba00b48538033273e0222017c1e700de010c42f828b005e12d4094889d07f210b40148103216e02f47e2806300a100be037885f05160e746f5888320b6010c0f3802d214e408419482d5005202f401783f9085a431485b806700a23f1406190830327077c7d04051a7260f82017c04300de12e4867802d214e02dc01790b729164b22017c3dd07fa138c5dc402d80a23d4c01790d7005a4e1c837402da10600b401790d700a23d4c2198193096a408401b905b290621c484a4193805e435c0288f5301eb08f405ad083006e416a028c02d005e435c251805120b6520c86790950952023e36990e680a300b4028802f21ae023ca3090b6811f00b425190cf081601741ee8031011e408421e818d0f81023e3b2906f005a128c8678315212a023c40440b38eca41ba047c5a7006237ec17494bc805f00b425490e7005e014e36790ce805f128c016d08301ea42dc01690d7218a19cc202802d21ae064c25090e70b3203d485b85c70be202cc82d85bd005e064c218808f1f8a01ac0298ffb0ffe1ff439b81ed042202dc05a93cf05b6060c08990211f42048401a814083db00bc059905b01ea07b485b4193805a435c01790cf0166416c0c983b30109064e0c990d683db08bc3ba906e81eb00bc059891520b5021636790e6805f023c7e2802d21ae3fec6f58ded1ea600bc07a81ed216e086c21090cf0936021210dcf5320de016c86b80890e3e488475a82d883db3d4c07a906f005a435c7fd802f081a4d9a07ac02d21ae07b407a90e283db07b486e802d21ae02cc82d808f1f8a3fec890822d212a111420685c7106247420f6c0b320b6023c7e2802d21ae07b48719121045a42543688205a1d607ce3f790e683db00b486b80f59ff600bc059905b1bd6170c33480f50e4a200c862841f26e617c485b8599127a439c11690950daa128486740f5805a435c7fd90c5083e0814046902103220c5484a40b3811e3f1401690d71ff600ec01b859d20de02cc7a981ed21ba16d40f987ff0ed21cf407a825d212a20ac86287b121c507ce86b82fd1ea6435c10d846103e507b67a9803720de435c01d81ed0cde1ed43b387690e4a1ffc10d86610bda170c810939721c5086e20f90c4816700dc83790d701661da43ff821b05ce0bf685b82fd21890b9e03a85e908c2109c1fb868321d64fa437a421b8b3a16d48628ddd06da42da059d4af0e7a49ac7d0408f805a435c047905b0b3a02cc10d8f53084e42dc8628653268e377210dc0b307f2023c82d802d21ae3fec01d949b05fe1c8439290dd0ed2200c2da873d04ba20ac0f9d0e30b8619a433040b3811e416c01b906f005a435c7fd803b03e60a2c14b90e305ce437433787b50ed21ffc05982ff1ea502ce01690d725a2425410d90b70ff602ca10dc5c70cc2102410d42ff805a435c047905b1ff600ec3da87670e4a19bc01b906f293608149718421204242dc6ac90ce85cf023c82d803720de00b486b8ffb007607cc14b90e30bc60a2c2da92371f4252bc3b3872507b60034023822b1ea6092410287ac83e707cc86e92371f421c0c157c673218907ce33780db8f6a099c67b408f805a435c7fd80db000200d40178fa11ea607cc2de80531bd608bc037808f1e0627d485b90dd0bc6438c6aa9275102a0fe4a0440db8b7a014c01690d71bd6) (q (ReplayFast.packedGroup 6 0x5949e040518a76256201ed213241e0754aa086ec8073121c27f84e0806f080432a40339a9e4452017c6870c221a22016c6b92a7213d436c40078d8e0002002c05f017e43c2000c00521ae00b4853800108224312000d08300023d4c01690a7006600e4401872529363f143ff9269006e41bc0f38007000a435c2cd90c50876409c2308089011a3e8487180590f62408484a88ad005d00e600290d7055e001486b802d214e4ef487180011ea600cc2cd85f10b8e42dca568057121500de00290d700023d4c01690a700661c9a000d0c500024374841803920de00dc82d800521ae172401690a70ce6370c6dc8fa11f8a09ec99c4001800a435c01c906f0b92420c01690a70b3619bc2f881f70ffe1ff47e292690eea42dc862912b00021fe416c4039a106001c00290d7005a429c6f5806f007217042e390b7085643148678051007a4374226869520b608bc4fa85bb010900f600290d7000e00e42e390b70856433c2e190e3000a435c36782048073420c00290d7055e00b4853800521ae440400290d7005a429c01c803d007e3e847fd905b045e52d478190e721ba11dc1d990e7000e001486b8deb1bda09dc15090e300b642dc215805280b7431400290d7005a0f34853402f83223fea003c0071ea600b4853800521ae4d9484187ff0e4200b485380071ea600cc00290d70b364ef4a4d90e31f8a118401790b6800f00b4853800521ae166c02d90b72106001c3ff802f9bba4312003c02d214e0174003906f00de00bc9d98ffb007a00142b890d6805f00bc02ec00521ae001c83790cf00ba08cc483405da106433c028800521ae016c0cd9439120d016e003906f104e016c268806f00c6256c02e905b008a5b5c1e782bd02160d7c1e2820a80bb016c003906f00de018c9d98ffb12b6209c268908300ba3e8402082bd212a510ca3c406380b600be2749083000e41bc00290d7005a429c117823320b64254862867300c6438c01787c908f2113436890eb03e64372031c00521ae19cc01690a7277a18c4400844b0f96333423e405d805a429c0ef90c480b7433c02d800720de08cc84a80050daa435a02dd083219e0144003906f104e01bca4580b680a3001486b802d214e01040228fa1128e416a027c2d52b0d001e8418007216e431400290d7005a429c2cd81f4800f1d9482d9083000a435c2e4802d214e016c7e28461000e438c027866900a1016e01690a7000a435c6dc90c4800f1d9482d800721ba420c00290d70b9200b4853846121c619a49de87fd24421b9c028cfa11b864312003c76520b601140f2800521ae172401690a70b36001c2f887ff0ffa49a4910843f1f42420c87687431f8a408408988ad254a3fec3d590ce809f001486b802d214e588408990c5210636e47e24007800a435c3379082800b001483780b5000e01440278f53005a429c2d88045287a42dc02d90cf086a01747fd806303520ecc05b860521ce01ac2eb94331f8a443c8714063809e3d4c02d90cf288e0014195405d809e3d4c02d90cf288e0014a41832a80b701747fd948300b50176862804f1ea60144a1e90b7000e0014837802d214e4b943dc9269224a113422790dd2d9a3e8202dd09500a252d40474007805a429c00390cf081e4312028c04f1ea6001407a906e800f0144003905b000a013c7a9944706550146002906f016a013c7a9823f005a429c2d89469122242da027c00520de00b4853804f212a01442008417216e433c841803720b616c47514051809e425401690a7000a41bc02880671ff601d482d823b00ba016c10685a100c501d602d85a90419019e0279095000a41bca4180b480c748ec86e405da1c601440279095000a41bc02d800720b6520c7fd93c50e3e48840314051800a41bc05a80512042013c84a800520de016c01690a70066520c11d8ffb030a420c04587210e3e49a491094331266439c87191d324763e842f390dc80a3013c84a90cf000a41bc40790b700a2001c82d85b10476420c49990e30bae48ec30290dd05764312028d0cf101e42dc002938b20dd013e002906f00b600b4853803300ba013c3b987250f7e37fc04590cf03164084407805080bb00b440290a6809f0014837802d214e00cc0338fc5009e40847039082809f0014837805b005a429c019806700ba42dc044871f0e5e3f14003905b101e01ec867804f1ff608342b687dd2105013e0f2800520de013c0948029017a420c149810080cf017485b800520de118487180639266420a02ec00526b241ba017d269005d014697290b6805f00b442c40078166001601690a7000a08dc7a98805005a429c002823120b600bc0038ffb005a429c00282371ea600cc11a9095210608c482d81e72936196c7e29021115a064c8624007805a429c00282371ea608d484a823120b643142098964800b01440028f53005a429c0038ffb007a37ac862841300ba42544b2905b00ce01d489096a5118a438c031804b26e6047c85b89fd085206d2033d0c5000a017484a8f53000e3fec01690a70826259482d85b100a237ac7e2811d00ae28c44fe81b5035610a446a90b70b12012c32f8e0b1f4101760028f53062a408402c802d214e104c02880071ff600f4043872124d250cc873805d1f42474c8ff905a80bb00b4a0290a680a300147a980071ff606440c287ad212900166f5888320b6) (ReplayFast.packedGroup 6 0xea410d84fb111912d62928e1a89570fccb3e43a98752086c27d88cd13b214e4ac189a9077e0ef46ae927713163ff419a956307450f2627689e88753086c1d484ed09f622e41e489c687530ea429d83bf077a073478c83770d3a550c37144a982a250ecabd819102f20f4604881ac8753086c27d83a886231bb437786b30c8a0c421d4c8b3109e14ec1df83bd0f3a20b4ab084a88437086c1e883a88953580444c43d18a760f42227c549090e113a253cd930aad0f2629d92772b2e03341e4894489071a7448743a984360ea44ec43e3836e4c0cad083b9888e02221d4c53907a1086e1d4820513e608141dc821b2b0622fc19b920b1305086e102899d07c61e84416842f043620fc23bc29f0dd90f8e1df83bd085e1e721dcc205077226744f983e313990ee697d82050772128c846834112410ee610283b912420d0484344578a064342227c501095d0ea610288f5075208141e888f48897081443e4445866a260a217c2050a7614fc4e6417782e605dc0c843c987720ef41e443d1877e0ef482943cf8a7623e492d43a98a7223a2144d2452ac108169f48289040a0ea41cc891907770d046e843a985120814882958307a24eac4554205840a4fa488288e307a223ba144d3e9051226641df83bb220a263c27883ce840b10bc1dd83a909e2081421e43a9a20a0ea44d8442f875210ba21fd289127d0ea69f48541087e11142a280f90a1a22e490583a8888b0efc1de8793107e54e221fd3e9051244144c7899909e210f21d5c3bf077a1f5c1d5443d877e0eec1de86b90fbd10c637684298d661092144c42905120f44217d3e9138d10b678c8dad10fe565a214d105051226c2213d2170e961c244739226884b152c01c4409897a1bb21e6c54307990a26144856a87a313c41e843eb905a55821f0c7a106e10a26274850d09fe0f84144833913d20f8e1df83bd0a7e558c17f43e187a222e21dac6f72ad90a2614483b519f50f461df83bb079f1ae43ec9538879b0dfc3a388e712810f26ab0862f106a1f1422b43ab877e0eec35c84c887530efc1de85410f3a0db43a4816b1b5625f21b8c33925550db61df83bd0a2e1d740ea4367854203ec0eb95150eb61acc42293d706230fa49c892e085ff0dfc1d142fda4261d6c3d0884507461b3437642e7815606b216cc0ab03610aee1f488ee855f188c66c42a187d2268a14fc37f2d6908161029263108254e2144c3bf077605ac2624277840217e412442758d5a0212132c69d2d39098627d966c849f4c447b4424384a20d6416a82812492012c0144231873a0884154885b06d20cc4a18422f8a920224259422d856e36ca10dc3bd077e1e4a108c1e104c2093a106c39d2b21081628a86b9098506fe1bc813d26e206fa0fbc38b24dd07d603b881e80eb3ebc447406380c601d20f9c39d068256420f6c37f267e14ec1d186cd0da6540c37641e99dbe070a0f3d59f03ad0796414855683bf0b3cb1541db872e4bd20e3c7a70f3e1e84907853b123601420cdc4831069002600483aa832b00244564099801202620c9c00910a906460048584802b002400a41898012537a0b1c0090c31055e00487e281eb002432c40bd8012193a05ac0090f7902ce00486de81630024328408f801235fa045c00902ad022600485c4810f00242df408580120faa014c009005101e6032935c80d700ec345405b89ee4cfa009c6ff22f9002603c805b001216342bf806b19d218ec37b81e521be421482e8267002501ae02d8d5d00f2016c00485870afe1644358808700d60214044800106fe1b0478c88a10dda211c3d48e46810f079c4d3898906f20cd4ade885b0f42504c4b392130c8a21940eb408580b601e4004857f0b221ac4035808906fe021c1d2908501160214665408b80b60e5c8b4965281131a9c4b4408780260e24b5980858f46485cab0816280d716342bf81e521024164009826704ba23da00dc5472a4900260048ce900120974009838f2ca63724842801b13b5016e03c81e703ca016c004838f04ba594c0098dc9210a276c1d482430d02335202dc06b010e021402d86f903ca421482e801304ca099c67986a3119614f4439408780f2021446e805b133614f445381e709f634c42ab89690fce0cf401e405b8ea2161c2c893e900b6265a042c0850ea2237403c81e5134e021c06688d70ea620e4923922703b61a741a58ebe810f021c1a58088810f269c2bf859103ca25a435886a7210241647cf82650025021603c80870109022666e8866810f01e42c3857f03ce07941a2824119ba57c4057885306fa221c43d886d0a8625bc27b81db2526234c479835709550216675886680f3249c0f481e5010a247cb348087121a002403c838f019a0a0430d8cf311a203ac42b4087810e240404489b31225022615983c91209021e1bf81e504ba004c4ac83a50c361e8cb298f0d072e2342042c9270b1a15fc0428925010e24343a88ce91202331c31d8e64810f249c0f481e5001201e41c78ce905020334468861b19e50216042890d00121bcc1c795d6810b0214448892706fe3b5c9f48916810b249c1bf87510afe1644a8f8cbb12121ac465c833521020e8c0098267245901e60f481e52736002203ac8851f3101ae44588dc80cf188c1804063886e22144de405d87125584317951680b71b0402cc6b90001015ea81953880a7))) (q (ReplayFast.packedGroup 6 0x1b6403980b48db3121cb3e46d582ca1d52369c2cf0d7e1fca367c45f09cd03b607681ff050505d60bc81748d8b074433ac0e50ce91ab62a7967d265a1372351c5590d4310f43f346998a020c420bac17500511a5613f82830b5653922bac7130ae91a2e87787e68cf70ce419a8ae883d30df40f4467581da00a2330c1ef03e218c20b8c171061b0c34005465b8a7a14e45b84659873a55a232ac37f290a0e8a329c539194d19461c181c28c9f05641c989c0829f0e5c0a7463da4724c7c3f24631886e16fa30cc53b0ab24994ab042318cae08c22f8cf0d0f4517b636e9282842304cc0144205840a0842002c2050009179e102880c8bc70814a1545c9840a1a82005c2050015171610287108b87081438045bf840a1f422bac2050ae916f610287c2886f0814386406380c610da2ddc3931c7e07f497c45618dee15822d4c5431b55169eb5b8c8089071c2491381350905168e1c296b68b4340c43f343b18dea0ec22ced25b16a50f0e924827f07860b5c052459b867616663a687e68b231a9c0fd458d8ade5582121c0b304850eee1cc83ba8b0b0e4c0fe82cf11d915c615b92072a99098619c82608a670ce401244c58cca4a3225cc7f10f5256f2222c38d059e0cecb2c435188e608b214ec05f01fa1d2c90b84b8842b1e843f3882d0746082e49686d32c29057e547815f14ae082c546954d107e485c10a8a65070a161210ac20b151a057c52b8647264a553441f9217108e1ea433a8a7102ca210c3c08445150638ec1a8829d042a23c225cc2050716150c38481c31c76048401a945684172a3c102844502be295c43a820b14e249fc691837f0f421e8c909920f03aa075c37686ef0b960a64324878f024e1a4c541853f2bce4abc2cf857524b61dda105c20b144254645418a8b0a7e560c8198557098a1fa4a888a648417057c52b820b2426483c0eb86ef053212e2105c20b071e1d243f3882d11ae1c242b8922719b2033409a8a650d3a186c19d8f93050912e61c58399096a29949239467105a282c3cc83432bd912d619d858c84171114523820b14e22a3c3ac87a3242e14ca105ca8f148e057c52b838904162a34312954d0ef220fc066921719b213945108f591515082e25a8a65148e12e45109519041512d619d8a4709722884a8c8a8b0a760b3c1cc90ef0fce12d22c6c38d059e347c1e44445888a29940af8a5719c21e842c695bd14e11636547844514ca057c52b8ce1105a1f9c1c285710b0a2a322b8d24714425464ac18a83151614fc8198556888b057c52b8ce1088a291c547882d0a675584541444582be295c5478445151a0adc9058a70888b057c52b8ce1105a1e842228a21150614fc2998a7106fe0e8caf392af146a0cc4791453382be295c67087e72a322a2c25ac5572b0640ca222c15f14ae3384416874911ae3364066861b24be28d20afc15f151e14cc5238445151a0ae425a8a70888b291c2c68a65071215c42228a71146a0cd4110885a888b299428b820b951614ec2224033841653b4019458d946a161e167833d2861161671d8a828aff09441ce82a3259e3a5c4e18227016515c651084b514e214cc5238a830adb34d46c183310e9a1d22299d5cf146914b6909920f2a1910fe90981d5087e075a292c5430e9220b46dd8cd882bf057c25a8a7114ca0de41d287a1241e1bbc322921303ae03ecad18a348a2f1bcc2f24445a4b6485cac1844514151326ae09534874f08141c183a50f461d2c2a1939912b2235c384860b017e531c1d344b5a9b628d20afc4b509922a2c547815f14e249fc3d087a32426483c90b839d03aa1bbc0b286451cc20b445419561148e094469387ae82bf057ca7b44c9951e1324546844b14e2071e0e3927e8993081429d828b10ea197c2648a7112b24e6493f859f0f42483c37686ef0d1a1fd2264c39b249a40cc262ce69077e3332261cd9b1a8112d625a8a208973277c54144b5840a0a2c43a844b14e20df41d287a10f46484c3a581d503ae12d454186ab01aa048400244b5acaa1504541444b8676514a222ca6528ce28843d195bd14e20e441cc83ad068228d221fc2050d4e017ca3392471dde20dc090813f0e3605c446b94150e810f263ab883f0dda07541dfc6b302ca24fa1dec7490fce20b446b92b30ab10eae054811885b3143c16c421b89d212d2102c205043614f41df83bd2b62414c274879b106e1d5c41f86ef03ae0754376864501f6059435984b507921b1491343a98d6612d21b6c38d2a450816102836d133a086c1d588bf06e21e8425c83a8887b121caf443ab840a0db44ce821b07560cc421e43ab840a0eac490443d86fa271495581650f42483c37695390d66521c4ee43ab840a086c1d589610972086c102836d133a0df41df83bd0f3a1e6c28b87a1108a1d7466b83a487570884102836d133a086c1be943110b60b3c222436d840a086c25c821b040a0db445f83ab075220b428183431e2205644c1924713e50eae225843f040a27741b688bf087a0eac27484f102ca26ec0558343036510fe10284b904350db610d82050972086c10283bf077a0ea43cd836d0e9221140b28dab087e260a25cc541139910be36286e28437081410d89f3040a086c47a8d5d130610bca9a83a9877e0ef43ce42bb872e03ac0e8421b875212e410d84e909ee13b447188ef0576121c0bd967c8973) (q (ReplayFast.packedGroup 6 0x1f960d0964d0fe91f2e2ab87f10f521f943e5405b961a016c57e481386f60dfc606480d901a13e4039857d102317cc5bb480d89f201cc3ed962f161a2b6455180270436348c274874b0dc6070434e8135096210f4ad292750f4259347868ac8837f0ccc0df47338ce21cca404c3932aa120161cf8510857b01bc15e48038046057a400c25119791ff61ce88fc8b4b16944af42f5a7ce09441cd96a3071e0bd212fc33504bd1fee1be894083270e4c0c947f38a7a0df4013461795fa11d458545dfa1fa185c2ef881280e701cc23784f90ff61ff429c84fb067217cc2ab87f318711ffe19c87f30aad1ff63fd85390d311fee039846f0a9e13e4ad28b0506fe08542438d4509d24cfa3fcd20f06211fde0118a448feb31a46b98c0c8fdb14ec3f647f38fce1fc467096608fdf0cc4a0947ed86fe00923edc37f06fa2dda299c4fb0a6513e6ad287db185629bc5798c7709f2321c4c9854f2c2612dcad585571cd203ec07f80fd0fd205940b392172b16313c1308ccd0c8a1ad4ad084690882111c82982d1090a00a401585c48fb701ccad2846f0fb629b210dc83f0eae1fa437686ef03aa075c2ab86b30c8a059407d821a8fb711bc5788c7f12621fa490b8cd12ac2562c5ad8bf31ae631323c0d5611589008653b8a41071218bc010469989f6149a30cd20f0d31149ead5928b01f61e02130c4fb251501ce1308619096e1b4c3ed85270ab21fc43d481a100e607b461347cb83da3102039c5590fe21ea403981ed0f962f8a039cd7300e51f6e5708cc10ab21fa43f892170f520a7a293c6d30a4e15643f387e90fe23304909874b242e1ea40ea87db053e2d32314c53d0a722d12293cad911362a6c29c85590e3a1f9c3f487f124261d2c3d481d524065954955812100be149c01a80d1061918661308c2b15aa14e49468cc10ab2172c3f387e924261d2c90b81d502d2059c618861917ae18a403947e3a44e1a3431046299862255435a958b183618846b98b408c43235c66c80d501a2188431486308fb70df49018187074509863ed87e304c213ec6708d528fcb1fc43d487e719c234123f1d6130ab21f7e3f38ce120f11f7602781908fb71b7c2a885590fce1be43eccce122dd1cee090800480a3188c028400b8e76002a3ebca3d0c3229523e8c29725191f3e5798afb0c322b123e5c37b0f8b13ec19c96068f872a6c57082af15bd1f065608d8315351ef614991388f775a545b247b98f5233ba3dbc11b023e042405b47b1810e49023d7c08702351e6e32283e2804701cc3cd952b00e610543cd80230f57026c70f96a28f3701ccb5880730f361eac6bd47adab4a59723d5d6670f3758b4ad280732cba0e64243838f0aae1fa490b928b0c8a56ac3cd83ad10ca0d043ba479b94ba562c52747818c8a43f23bac54f12b60c5c18a84e6836314e40d847738c8e4a2a389c38f2aa5185e1f4911d07d2153c87e871327ea185a3b1c6870d0a119c2d583e907e21812190c175064118ce30885d70c650b5e2d9830a8487404482191eb0ec63e1a087c3990bd904361c789ea8047195c011810d25fd008e1cd8251071e195c97f80230a62043c1ba82d7044e090a3b8c17b05211d9604581b485eb0bd413f47618b56525a3aec369026613ca280c50121751d5618b934e89c3153cb3e84e107e21af40b1469b969a496c59f408586d2095419486bd01091236246869a8ea3485c3a588d72a511c4e1f493d4809f05f4027469b8d7a1a6a123c2470e2609023a1c4171b151d062bb902a8e7f459439991dd0cd24782399c6650cde477a398d4e705051c060fe8ebb24811b7e29d853916191b76135928c8c2f185c32e45b7850a16dc13f45318a624b8406546d38a7614e462043218a12255a039c0732cbe29bcad28a6d08de431a0d8c473257d01ce190850303620c84274807309120e4c16785570fe21ea436981fd067a1f6c18146d3acea0e8c17f86de864306c419083d782b24852190c1b10aa24a7436e965f21a259743808def090e255c35f86bd06421b4c05983d68e03597c86888df2cb91b7624385510dfa1c0436e472b8726392a393c4f716dd1c8e2e187288e3f14ec29e8b648e2716c42ff41b1ab4a01cc0d8848914be286c3888d310aae28143f3870d8a0610f20d8c0730e1a12242a886f921a2155c28187f10f524cfc0d8470d89d201ccb17870d09ee25bc540471189ee29b2386ca6314c211bc3514703808e4ff2380c3e921720fe4994895706464d4c83846e788b2525236fc37d144d1b766d890c68dab1b5436e83ff1add1b7685784191e8d1b5684c909f081a3d12362c34b1c4d16e61cb920487df05fc0be8028815f14242fe80af2b6d087627d8a08836328440d08a6a80e701cc69381b103b71b546d641b18a9201cc2a886f92c5a0e5c12e965d21a23574980920503b6333433a84a5094643a485485a519a61adc361834f21b2088c11d823f20e2417410e8f5480e701cc1cb85491a4e140436e8dad02a63c642dc81d101ca05d40d893170d2e43ecac386748363349c1cb854902a6074407281750a0250ec362809907de43ec03f831703611b7628085510df258b48688d5d09f6280c502892314211b161cb815128761b1205ac51b288101ce0398077072e02d2227d5af262e113a36ad53d1e3101ce03984e901f658b42438ccd0daa1acc49a4073872e) (ReplayFast.packedGroup 6 0x8c29c846f24161864b248d3d0ea107c63f3807f03e2008c9058415075d1f2e1cb80eb249218e42dbc39704a203ac2db45ed84a2163a058c39d036e0e5c12880eb249216dc2f680b3016240d2052c39d036e0e5c12880eb0b1e49241e180a50206041c16a8d2700511f0e0ae87c182961efe081810700510f0e1ce81b7072e094407583c324e101fe015807f0a721e4c4b5479b873a0aacad68795844a02223c9c39d0a92484c90795c112760d6c12b822501121f740e84791965e5ae45ab407f80560e743c8807f0aa21ddc37e87930fce484c9078795059e1f9c31f90df0f360cc4877479b8fe21ea43cd8501167a0bfc598479b8fe21ea43f492170e9656cc6c183a317f60abc5fe4795aa1a0bc23c9c53904251e46015807f0aa24a743bb86fd1bde0a8c1788251126d1e0e085854f2abe1a3e08d811d088e1a3a3bbc02b0eeb042c32b811d02361b74ad195a10eab010405b474f821652c2178c34f0a22425a0bfc6f524d901fe01582f10a720e6c6e88331090e15240e79435044a05fc083813509560fcc274807f0aae02043f5421d84a2087236ec10b21f9073e1c881cf2602064217ac0eb05e91ab61c881cf26020644112810726ad1a6e322858a85e30bc4356802b29b62caa178c69b0d5a00ac1cd853905e21f9c3f49213241e57043a581d50dda09446d58d8302ca1acc49f8bf085e314e42ab85592b4a0bc21dec38b0a720ef2367c10b0cae568c3b141f78c4607da356c02b0aa21a6c37a952b29f60e3431f90df0c4618bc175946716751a6e01586798cf20e6c08586572b5a1a6608d811d0d1f010407b467987360944a8d45bf956e48345734555a9d6496a294c4730cf107662a783e925c243f497e81d88a4f152475396731d550f8e298854907c650d20ecc52b01f6076436745018c4e5412271c0bd0d0912166c180d9274d0dae1c4862f1b0603643a4874f260e1e643be94f28623027c122421d872203ac2c79531288904962378a4280570c44b1681250622282401581250622121454487f7043a155c3f4921706d6562c34e852914c512160158311024a1116544821d143e519c2ab844514c511063df85be886f1abc258435588ea10da188c12500560d5456c8311188110dead28c9a86ab0d540158125086e58bc1dd8bc6886f2c3427d8ccd1cd21acc0b2844116ee24fc21b4355805604941aa4483ab4a2d9a1aac53b06aa086c3a592172b162b9c2418d5d1545120eac5848315cd0d5629d8355088356942a480cb09f650d43cd928a86ab14ec10d9217096e13ec13089312b1656ac6668e690c8a0a643cf80fb0d661ad40b281671c3611043c984850eee0d541c5893f16a110de6988c68862314ec27d85570fce1fa4909920f242e0754376958b02ca1acc49f8c1e85830e24ab0862f105a081c90784e906225972092c4370582049423785390a02138a21bc02b0582049423785390a0210dcad28b0504c213ec32295ab07320eec07d88651ba20be43ba45018a72558427cd21704350b06092846f0a720b040118a430d3227fa271cae10d3230e2160c125005611bc29c82c1086e5804602869915a110de21b95a509f62c1221bc5570fd21d2c66686b30a4e39a45b78b0502ca504449f8c60858310dc237853905820e4427184e9090e073c98086ad07e60642271c5570fd2485cac5852724162f9a21bd60105830b0427d846f086e569455044378a72334410d42c188de14e42ab87e919a214e42ab87e9242e562c2ab87e724264a2c3228ccd0d6639a40eb816501f643f449f8b4e824b049401182c10fae297220ac55b0fd21d2c20a42c1824a1eb416044159b064a5c51343af942a155451f42c18ab61f9c01585392516014c32287e72426075c160831b92b62192160c39906820eba092c1250a720b0427485590ff21f9a160c501024907c6274843c824b14e409284e9086e121c660928d0ab21acc32287e72426075c0ea8d4502ca138c93d8864824b04943ef855a824b00ac0f8865f082a04942ad83991ba21f9c90792130cbe0e7c0eb86ed0dde075407d805f0b9642ec83c811b023a039c15e938d20cd04962ad87e9242e1d2c29c802b073e12dc18d833b0d3613e46c186dd1e1a5aec66c870911ae49d430d80cd089259bc3c982c10d1e04943c887828637156c3f492170e961f9c907802b073214e437690ef007a1acc167831b12b61a6c9a784f90a46146436e96bb1e1a1c2434e92752ba91b765708555184d105620a855a89f3156c3f4874b1b061f042aa8bd4882b0d043f38399075f1f0c1d641f1805614e420a81f10ab61fa490b83990f2a35ec93684f91cd21c740b280fb0a9e0ebc36e895b0ea90ebe2ad87e707320ebc3e1c35921dd1e5620a94cb00551ca64588fdb052a3f5a369d561157d1a8e83c90c1052a419a2e4cacf2ac22c622e2c6230c4e2b4227cc5390f861a6c2aa8c27055e309221bc4fb09ee2b5a178c46f08e613ec58141f189d21a8a06ec7df0aad01ce98693fa80a7483c909854f2b4e0754376852b00a5016e2398a0e8057569406584f900e620340db81bd00b613ec3e585370a761b4cb16930313aa111c19c87e50f421e8c909920f19c21dec3ca81d703aa1bb437780fd01fe059c2e586b50c8a19241f195a1009e06440148e610056349c63485c3086e171460687290b7e172406e81f105e1)))) (q (q (ReplayFast.packedGroup 6 0x16c2938af715e654dc311863f0a65149e0b7805b0a4e2c24a9b8ac90c7e1894299c6f721bd149e1bf853f0c4638ecb578959105a20e415b87a907460cc43a68add2a6e2b020b7c05b16162be458a8a0f16320dfc29f9537159e1724317882d107225643d482b307460edc56f405b82de016c5868afb15560df41d78ad10ae22b84ae78abe8a4b282429f86232d5e25644ff82b71402573c4fe405b80b62bcc54f82af13be20b4562920f2062553456a405b80b62a8c2a196af15920dfc2b88ad92b9e2ada02dc37f0a7e188c71d8959105a20dc41c82b70e361ea41d183310a4a016c54d95cf152d149629f8cf303820354909874d11360e9e0ea873b03ad05be5858b1516322aa44ef8acf15f20dfc2938b1102de2bb416783930a4a2b7c35c95392d92545441f82970fde347a0b7c8c32afe1bb437786bb0a4a2b7c29987a1242633840ea81d702de0e9a299d57f0dde0dfc32a83a50eae5a1a293c6f729e11496ae78abc8a2b12dc55488c3163210fc5764197832e36aa277c53b2bcd120e6a88a62877f0efc29d8515004205fc65384ef02d61ae4383442f83da329a1dfc42f1aba0efa217c02102fe26146538c6309f6129a1dfd62f02fe00841df898516e10efe2be83be832f04f419b8196877f4eac010817f0cb62dc4640802102fe13ec6988ccd1cd20efc631441597e6360c5ad42738efa09ca1aac37b063b11cc15c9294861f0cf4aa24307856e2cea178c33714bd095e12b841484c303ac19e81fd2482205c12981570126088caa3417f8a7226140bf421386d20d6c183417f84c20c3c0bf80210a72084c18e84fb0a72155c3f49217199a1acc17887fd171a55845e642f185e22f7218ec5392c9a582c3ff426182fe0084130831d02bd084e3d3879f04250c762be85f32c022df2187c17f0a7200844c2830e83a31524075839703a10c3e187853906f214ca187c5f318dd0a8e5208d83143505fe0bf8539004226140af417f854605fc0108539061e261423985391982350495f871d251a1acc3f38c2d01f6191490981d502ca53745d7430f930a322a178d561188d074669381d102960bc404484f32a910bc60848095023105fe29c8021054613ec2ab87e902fe26141788bf70042485cab08c8c85e303ac29c85570fce483c2a895ab0dde03ec322811908ce4b2437c8686854705fc01082612c020a8c29c85571052073c0aec10902b90a8e3f4921724160eec5e695612b162faa130c539130905fe29c802102fe26145be8b5f126213ec6668e690fd21acc0b29217127e16720bfc0210a72261415184fb04c234c42ab8ccd1cd2172c3f486b30d6a05940b381690e96485c668817f127e3232151c539130a1564660928d0fce1fa435985cb24261d2c90b81d51b5605940b381690d6a05fc49f89950fc632320bfcc6f12f21882015c7a10a4a1d62010c02100562c3436f817f15e607b61bf933f03da08543d1920f242e10bc376402b890600ac01084fb267e2a22015c48305e20084293802b10260a8c2f9835519590a8e3e28482805705fc2a886ff00560e740db8251072e03ac2f685b70f960a1400f8fd30c220a8c34b92592b920c74187858910dd149e24182f1004200ac058881306720e8c3c987a0890705fc241802b02fe008417887930fce24c464342f185e2008450f857d02fe0bc4241c02114dd120623a8c76888b0dec1be8b3485e305fc22285510dfa00ac010962f04261f9c3f487f12426483c90b87a92062075c0ea86ed0dde03ec0b286b30c8a537417894430662120495588108903321c5fa8c8524722d72222c4450f0600aa222d62f04261f9c818802a82ff05fc010844515460eec55b4445804205fc0158445115e0a2c29e848119be156438e8ac90fce1fa41c392130e9607040e181d5006a1cea240c0212b4a185a0bfc02b088a0e6c2a8817f00560084240844509f60084015852708ea120c29e855b0b36155a241c0210905156e0108d312b4a3162293c4fb16ea14f469885570b36319a240c28b29b613ec2ad87e70fd2484c3a690310e9607540eb833b02ce12045a8897317d214f4b4b80d3000912064fc8b22888b00842228481141110fe923843f105911163bb8445004600ac1c886570a4d111601084812c5e1112240c02b0cae56840e7867887a7189c64943af8572490a160c4810f3907c61bd8379147d057604a811c80ff05743e0879a80b72a64b5c8a9e8043008429c807f075e0b0402d802303e10b0603f802100560b043f3920f0dde19141e9846f08e61b7458143d380fe0ebc2a883d2875f01fc01083af00b6008403f83af004614e42ac87e9242e18fc2e485c5217d0ebe16087e700561fa43a5839b2b820944907921303ae07543c9853905160ebc6c18751a9b62a5a1d7c6ed0d66059444a8a99127e2b0c32896a7027e04e400242c18a7200ac2ac8d410aae11bc2748b0302160a8203fc0210eee01fa0f8c55919821f3c3f487f1242e1ea414f8a1080ff008c4ff82c11421008603f83af0fe21ea43f3920f242601fc011802b03e207540eb86ef0dda059407d86450d6653742a886f900420bc4b02944306620e8a20ac39d25b907c60f8807f072200ac1cd87e72b82095c01185491d5507c603f81f1075f14e43d6855683e301fc01181f10a72588c29941f180fe07c4011802083e301fc0f887e90fce) (q (ReplayFast.packedGroup 6 0x9441ce84c9259e2b8c1128393001215fa0abc15702921eac58695cf05090a7e1608d44850b09441ce95c10f420bfc4028171872615fa0abc1490cae0944508853f073a570415687a1105a03ec14f9514829309441ce951a8073149403e803915b22824a9b8aa315e62c34928854306fe22bc69183cd02e24abc0e088e7160d00e6292807d0292281456a8afb2a6e2a7c29f88a502ae15342a280390e960a1446b850b089253f40ef4039907e1d5ca9c86ed03aa2bd4359816500710a163a58cd11e1a235c93a84552135077e1c582f682af0e2c29f86e519e620b441b80d501a2484c907871b01ae07020a4c07d03be27f41428ae10a7e248c569839303fa0b3c19e8303060a04d434e8eef255e2a6c4168149242600f487781d704460d8c07d86752afa055a142ca110a7e0dfc691925b0dca1b8c501861b0d3a3a0c2dd41df8a4a01f4a9b842b157e2a5c557837f0a7e348c1e686e30d561a7409a82850662077c402428586fe0f3446b80cd0a7e248c15e889f072649441bf83010ff6302c1d1861b0d3e03543d182850e96092c355878f02460b343878140885754dc215853f2a6e166c2ce80cd0b7e1d243a58753241e1e8c41c84768b3b14fc491859d15a60cf4167839303fa212c380459d8a7e248c1bf8d23079a1b8c37286ab0d3a186c09a925f113e05c490c8ae88b37248c1bf8a9b153a348c19e82cf1e4e1b8a215cae111922aac347837d15de0e4c0fe82bd06620b3c18181350d560f363a4874b19c2414215ec5411816035406892ab0e8e1e84909920f01af54e42ce407d8a4a016c06b82bd00fa281215ec07d13fa14b43d095bd0b0e280a03ec07d15e60f346a88ae70b0e2ada03ec07d158a2bec4ef9561153e20b42a39213241e075c49d953901f62bd408d811d0f12088411280e7016d01f603e82bd1532150456889230c210af6568853f1246166a03ec07d057a14fc4ef8923152e161c54e42bd8ada2aaa0adc3951c5605240c892f480fb151c32b810b01f20aac08d8467023a01f407385e908560af4b3d94d3016d035e29280d702b62bcc56c8ac90566179c586415b94022814508816f13fd035e292815b01ae2bcc5648ad90566179e30b927e879b4fa458340d78a4a056c29f80d715aa2b041bf862f0dca25644ef8923105a582454d8ad3067a151c7158395007a052479d82230321035e29f80d7158a22546918923255e2b0c6ae8a9902e22b2c1e684270d8e1aa20b8c37f0d7254e4a8a96c9107e03fc14b828f0f1e179c093932481af0e24317824d02de2294ab0882d106a484c9078ce10f321df40ea81d72a7209c409380ff01fa035c0b8415b8a4a2c3434b8afb15a22b84577837b05660e9492187a11556483c2a383952a721bbc7158f3b162619140ad814901c25684014469795f635449f48b128cab33843a44525941a2c2458b85250caa1a9c1c2853f117a015c92d8b0f087e20b4553805307e6073a2adc0d926fa360a0b7c53f02dd1496584805b141a156c34b8b170a7e2bdc58b892315d602c455386f91be2149234bc55b15ee2b3458b9561105a20e43d483b705fd19e687f86ec8ab72bdc56e8679159a2c5c29f892315d635cc55386f90ab51a3e2a083351aa256f460587470f42035406892130b3919e657b8add05662c5c29f89ae8cab482c575462185724212185c2cf0615145628a964c8c2f1e84909920f03aa54e4376816508522c1a308cac30b0e2ab22e2c6450d1e11a22dfc5412ca916760ea81d7024203fc0b845159dd61e82201c16508510e9e3d09213241e0754a9c86ed05870594214815e80b7016c1d386f480b70e9c5848b17162a188ca2583a716122c5c58a862300b6100c2f28add0c8e0b0a201c3a700b62c5c5848b15154e529c2e243a780b6100c28a863f074e2b245858625071218445518f59019a1de456c839b0b3a20b437085be8c232c2c3128cd9105a1676907859d16150e9e02d8515074e17244169213241e0754a9c86ed02ca10a458843a78806145431f83a68b37357456143a7874e188c2cd9561105a483c2ced07d0dde19ac85f459b87762ab21d3c3a715325584416920f0ea2553454d43a78c460abc4ef8cf301aa20b441b92130e361c242e2889505160e9a28ac515141214542cd8a0e8587437c16190e48b37166c20185150b3a2804b0183851aba280a2cec5c513f5166e1cd8403259e166c7ac94f701ca1e5228ac4032a6e14545858aa30b3a2b64aa6883f108a1d2c3ad81e711ad1676a9b94a715451456201859d2a6e2aa42a68515107e483c90b952f0c211456a9c8b1124161452308d53715521d2446b80cd023e046c9f582830c8653ba2cec4030b3a54dc2e28a9b2c060e149058a9c8b8b188c1c582af19e6580c416883701aa226c909871b03aa075c39d87088b3b54dc2cdc25107365704a53882d2b52112c54e455b871642148638ce10e9220b46614403961a2c64201863f15a2171458c855b15c20ad483e455ba9b62afa201ca11161a54dc55585411632100c570954d107e21143a5875b03ae03ec08d80cd0ca2482c577440396322c342018471220a2c12201c10b1bae375408e840325fd0b5e398836905ad149e09085e28a4b0e4c40d81930f460cc417f416f856626ba02dc05b02de149458b8a11161a54dc31f85c50a6514962938a050a4e14940b7452782de) (ReplayFast.packedGroup 6 0x485c3dd95b31b06070c5fe8cd9077a112414f408589f618b401080510aa209d42de852510061be429c808509d20cfc0bd82cf0726121c0ac93c309c10216ad580fb010a1d8c322928a810b0cfc1678393287607f405482771066025c04287b08a4b00842f9852509d214e427b84390c6a07b4602463582de26dc39345f3ac4614e42a8800f004e13dc37c8fa32b4a34f2292c5392b5639a407d81650a4a14e42ab87f10f5259343f385f306fa2ccc670846f2cce45ba2f9c539004d09d627d802100a216f43ed85030be6200c21e81590f420e8c198864f03fa1cac0548e2104ee3afc31a85f504e9193e10a8bc68be7008428187db0c5a10f43d0964d042a303227dc0212c26140c31685bd0c9e1c2c27d84390be61a8421e83bc8d4313dc5ad44fb8e16140c21c84fb0d42155a385c023143629dc4ef8a408c9f0084b0985030306321c4c98b5d14de18ac27b843918ed18ae1c595ab1cd2155c93385268be7060cad58e690aae03ec0b287e70fd21d2c2f9838b0e32149a2f9c5510a4a2d6c37c846f0fb116f667f80208b4f09342ab8e69199a4a2c10387e70d6e1ad4324862b0f3216f4093870a8afb056491944fb89ee31fa17bd2bf08e6082e222857081bf18941c482f680a3357402884fb01be2dec4f0853d0afa0df41058cb281bf18b46ae805109f60adc2d39629074a1e843d187a724261d2c3bd879f03ae07546a080fd01fe2dc429e857d10925954090803502821cd439c85c30e5a07744f2886301bd169e671806916f913ee6458b5f191a0e2c2d341f7877e2bd2028c62d0c9e35740fb805109f613a42f984f7004210e464c8ca1077a484c5de81d501520594adc45f389d22e0c2f984f7155210e45b644fb8fe608b63258b8280a30adc27d84e900a214f42be837d045a21241d2847308ea1e843d192130e96075c0ea965501f603f407f8165024200d4a0f81410e6a26b42e1405189d20adc01084f708721c9c0288b6689f758bc3b941f783ee324c5b1872309d213ec27b8af9087231f2391c38b0a76268473495ab0aae1fa43a5852708af060c1df41f788ae13a4391802109ee10e42408c7f03ee31da21cc4870a9e0fa4055843907b20c84223810508c91c8e27b95a516b5115e2a886ff08ae0082240c4730901193e0af802326fe15447ea462d8c9e18b4b5887ce8c9f08143dc8c1a8c5b08143168b3f17aa14f43d682050f9e30842818c1f1b0610f43a4462d840a1f3c3ee87cf0c5a08145ea837b184e085490981d701f657f45ca462d840a293a308c66b0ce2233a2c9c2cf072a0544abd84a982ee18b209bc723026d081690582050a7607b43e782050b2613a427684f70c1e30a40ac8c2b09522d044ef8bd710060cfc0bd82d8895312a452845938f9e081429d85570fd2485c67f8b41244e1a743278bd713be30aa105c215242607540eb85270e961d4c3d187e91072082c17f452780be149c0e042058f9e52a4102453783fa1842102c20509da13dc62395a5187108163e78205188e1eb429b853d24522d320f1c03503c508163e78183096e30c467f8b4d0a7a0df467185572b5639a43f387e900be1d2c9019655024200d405f928b040a164a307c4ed1859081630782048f9f1f3c1df8d5d153614f43d6802115b51f8e29c87ac8fbf2cb415c8b4a80d314ec03447ddab06306a2c1c58328ed1f5e27696348a532d8c598852916b91f5629e87ac8f9f0efc56947cb89ee0fd23e2cd8315951f0604f811e8223008403ec1ed162601f4088430785660c1a136c37b056609b20f4c37d0a7a07a44ac845125291ee63258c2689df36ec27747ad83d65aa23b2c4ed02bd1bc6020931a8c9714ec0f643298a061d920f7c24d0702360c3a49213241e1e640ea81d7058e0b2c164816506521acc378864b0c920a5c0f744c78d4e1b5c41088230faa485c2634617ab2e054c30b47ab8a063c42108c09d034608423cdc6f524611e560b9952c8db7150cb57418180f60602192c6db064915fe5d8857f179d1e4e361800081eb042c07a82aa845333940d0408586c60cfc0bd943b12e2021411484f282c7058c05e96ac8f1b02ac08f462d835602a49fb458b907e1d5c66b44858cae162a0a3c2d5028e50020f7c24d070212142ad81d70c5a07bc07f80fd0c611e2691792aa8f070acc5cd45bb815616ea2c4c33b059e58fc30085890bb2225a3bec10b0ef302b408e47778212073a3a8c335174909be126964d0f4a09ba39dd38f065d1cc62a08cda87730ee4403470782120462380c0ab1ded1bf635c95012a711b760bd850303651aa619a8d348d2f022c0d64593a41e1e6437686b50f19053e19f8154828703ac1cb81c90286053c2c9811504a61a3e08480288c2f05dc0d54611859e3b9a2f3c10b1c8907a62a081e88b7f00140eb45bb8a1e06d2051c221299e20041a280a28b3b02440144155859e5172051c1070206028c0144145828a0554014459b868a534a2bfc2b71735094e12995488a4b1424a0f41e3801605020f0c1e103c61e62264c385119d11de353838500ad10ae45a9538860b021c9fc811e85ef191c467405baa9a0de419a805a8583357455542bd81f60472142c1092b39016e3dc88468073016c29288770071055e0fa846880fb1ae4589403980b601f401c815715e60a143d58afb0a7e09441ce84c902e22b8a142cafb0a7e))) (q (ReplayFast.packedGroup 6 0x1d2c0f1d657023104de2be813703c614f4105c53916e9078e1aa855707ea1fa43f8874b0f520cd40f14137826e14e41058628826f060cad583550aae39a409b87e90fe20ebc3a587a90b7915f62be853d0a722dd459a96b90f42484c0ea81650b3659a22bec5570fd21fc43a587a90b7e0d54ade81e38132078c5f743558afa0d522dfc5570fe21ea43f4874b1cd256ac0c196b90b7b56f400545a78a0610e22cecd51168d04de0c195ab1cd2155c02f87e90fe21d2c3d496b900160de42be92932406595415b813f027202fc49481368b33354459b41c186f21f9c3f892130f5207540e083a48017017c04c8791125e480cb2a80350242050405f800a8813313430c8c5084df484c907840903a9033e1be853d2c9a0acc1e687a11092070c909920f03c204fc09c80cf03aa075c37684bd01fe0c349bc426d856609b4228826e86ab02645ab8b5106aa2cba1b4d43106d232f22c9c7e70fe2484c3d481d50eb207060b281c08afb0de494985571cd21fc40b287a9038307042cd8611163514966a88a4089cb28646a88a1a89c34654133914c86d7403c1339002860f09341b54205966a2d14159899083c75ae46c18c6683830c1c3ef417f857245f20b6c8252d39026616d809900a213b40348cff02da138416d8099040a014438f84fb2a3a59320b6c06919fe0b6c04c80510aae1fc43d487e90e960814734816d0fce56ac07f80fd09c201a40c181c12c9a078c5b288db02fd078ead985512ce25a5c4d281e283830b6c034818303822cf499f8b30838356cc2a881c1038625340f144e1a95201a2136d64d0f4a09b2132c4f70aad026604c826509c2192c034810319fe2caa270c26505b601a404c8cff030614f41be8525020613840348099020614942de82652c1e0b6c034818309c9138601585a703c21384274862a89cb14f42ab95ab1cd21fa402f874b240659546c184e48a4b16f41328069013233fc19f81030b39139609080d3019e050439a89d50b850b6605495b884cb01a467f95790afa1c7c1328b3116ca2d7cb5482d90fd109960348cff2af21c7c2be826509ca14944ef85bf00d20264167833f073a1fa4acd8d1e8a4b01a467f95790e3e0cfc2cc852489cb01a4abc8cff0e3e15f41eb434b905a20dc909871b0b250d263a5855085b3485cab08b5c84cb0d2cb348069067e02640ac84e519fe0d2c2de85e30be618443d0921303aa059416c87a3242e0d24274872704ca3b3a308d6b9165117ce16d806919fe0d2c2de84e5067e178cb11828b030614f408085f30aae13a430884e10b4d1846b548cb28be7588c3f4874b0b4e2f4a2f1cb1b0b3b13ecb1182db00d205640c185e30aae13a4767869d0be61b8c270859d105917ceb548c128bc713ecb1187e70fd2484c3a581d51726154410a44e58b7a01a467f9579059e0cfc1ce871f0bc617cc29284e521de20b22f9c069059e0cfc1ce868a8bc71c7c1eb45bfad5232022dec57d00d1169e29d802b0b3b154447544e180d205643a587530f4620e4b1d9615066213822c9c1d50aa3484c0eb81e10a4d0d2e034809902070d2c1678221299e41fca7f8029020638da272d56109ca3212292d6a91919095e1ca834b04ae007c82440998b0e026212bc34b072a0b3ca67825720fe273c01444ef8ab20a840924491867e164a1ebc7ad17ed040629e82b92d7221243d087a324261d2c0ea81d72d2e017c09080d3019e0504080872f0e690d261bd92932b56009473482b901f60cc40b294d316510a8e30881c6853f155c3f4838b0e3218aa0aac5bf03a902666ae84ef02aa01a4248815f28760a7c27b809915010a7e0348159054613bc248815f053e0d242748ecf0d3a0f5c244969d087a20b2248c4ed09dd0f5e27782a302aa0f5c24844fb8a7614f459e449180d213b427b815f17e650ec04cc099001e1242277cd5d05460f5c24485570fd21d2c0f443d7aaf201a2151cd5d00d20a8c27483d70ec9138634e8ece8547588c24492930aae1fa43a592171476284c2778a28853f1c2c537415580d20cfc034922528a6055212bc1bb04ad05560348155059e0e7427485510df23d540ac85030a1e0a7c0d595812152059485c84012cc639a214fc4a1053d07a61518a6e80d307a416d80690aa2112e22586f908964a7473d442f8f022bca0f4c42f09da35740f4442f9aba10ba224d28b199a56aca838e68877f0efc36f8b1915a22bec1aa8b0c885f0efc1608557077e1f9c3f4920f0e9654e401082750f8a2a92160c53d0a722a8a14fcd4f09460c2213bd4710fd107a61df802103d22a9203ec3870a7a0702034d20b0c5a01441df8277096e01a414f807c80d30dfc29d84ed12a65aa43f680692b5639a434e87e906620acc14780ff02da1d2c38c878f0bc60b1c7658a991b4e2a5a14fc53d058109de1df80510fc62bca0f4c275077e2b2c4ef8b12832b149c0ea417f8712169a028d20b00a1044604e859c810b06540d94051810a01443168277053e044429c8cff02fe10bc22481e919c20ef2224c37d0a72009c5e686c52c6510be0f68b7c82ff14e467f817f02de26dc5be417f83da304a088c53902fe044214fc08504ee0a7c6468183132a14e40af8cff16be0ef4909862b03aa05643eb8165067e0b6214fc17f15e909de0428c8104ee196c217427799fe09d61df8b06812f153c29c821b0e96) (q (ReplayFast.packedGroup 6 0x303209bc0ab02a616ec0d68331026d03860a98dad039a4c741ec80e102e907a6118853903d2081404c821106f607acade87a12426075c07d81d502ca483c274833528261bb432283a8842314e41bd831d14d208443d087a724261e7c0ea855902ca11bc1488a60842359343168a2d1cba088453084f7089107360a98503090e073498e81af035a0d640708091042109960c89596846307a40058099040a3c646d69317046225bc531423186f631a419a95d1138908160f4800b02a6140c6d6931d009a03840ed817505cd07ae1bd89ca83d302640f4815f03d6120c29c96a883d30dec0058099040a07a40f68153263a31bc19a812702ee00940c884e907a1081604c87ad0a7614e46a88c6883e313b44e541e98a76194a0f1c05b2ac1034e1bd964d004e09bc3d040cf8c1a1934221881480fb14ec151400b801603ec067807d03d252fc3a4407d801603ec03e853d019e075c3ab874b0e3a034c6c1846f07ae569420a407d819e01f450d41478a1e06ca03ec07d019f033c00580fb03ae14f4ad5837d05f9049e0b98146819f002c07d8099019e075c90987a1024e2852067c00b01f6033a093c37b07460cd450c40cf83ae484c3d080990216033cade8b2e819f5934ade862c812f02a4add400b8016025c067853d03d21d243a5920f0fd2155c27487112a720a840af41018f5a057a067c0970016286a04bc0970a7a002c04c80cf147e12e42ab84e9148a13bc292815e819f040400580970132078c1be853d019e049c6c19619046228ca0f1c53d14c6360c093c7490e96484c90787e90243086c0ea86ed0aae12f40af4101812e002c1be8101149615c451e8121145104060c180990202033c9bf82b9147204861a28368819f0df429e929310920e9406783f482030df453485710201025e0058a1f013207c404b846f143a13940af85090541025e244855908ea1f9c50b852d1425005eac584f70e29002e0058099002e01f429e80d302420f5c2818096824314f41c38d830e921d2c909920f03c21fa410d81d703aa1bb437785570c1e03fc07e85cb0532192414b84bd0f32156c62882c90595034e3d68c810a0610e421e8c770fce099203ecb5d0a721eb45af8503087210f43508d0680b718bc416826f040d002e00b800b00fa02ac287843901a614e402d837d02420f340f141218c5a0ebc6a88bdc80b7143c21c809900b604842cc8b2e824314e41bd82b3049a593494a92930f4209b4909920f03ba07540eb805f01fa1bb437787990b9612f432481270d2619845a940d38a1e10e41fc865f0306026422282050a7a0a3401380d309da301a069c53d056659346d988490f421e8c23c92130e961f240ea96550e6e048406980cf02810a363168d51187508161028b5080fb005c03e8351051a26dc1be8539079a595406683ab08ea11bc5c4428d8c5a0ebc5ec846f05190ebe354862c86a314e41a883af06f21204159964d252a4a4c3d084ed08de13a421e8b6889030ebc1bc8539166611bc23ac71d0fa24a521d7c53901322d3c597846f06f60acc94a43518a722d0c2378cc10d66522c02d407d813211141a8853d00fa009c1aa80cf2c950d5627b8c5880fb18b403e8c3286a3026459a8b4516a259343d0920f0dda1acca458205840a2dc2165c2cb0cc10bdeb1781ed16ed005e0058e45090a195c34c8467002e111c2f49676838325bc602413f89ee2d3a09bc165138901f619a87ca80b71674316400b8016016c5b18bfb190a14f46c1874b0fd2155c2ac84e905ed016e02d800b027e01f409b8bf503622f5a09bc4e90a7a130c61592bf090210e409b407d8a7a1dcc03e8bd6827f14a45a0407d8a7a155c3b9807c80b7002c02d853d027e13a40e08bfb190a360c3a587e90ab20bde2378c7d087213b464541c1827e016c00584e90a7a07045fa84731a8233043f39213087a075425e8bf6838314f414584c300fa156424095a5026f13b4640407d8fce484c0ea87e90e9614f41c3807d2d2e034c09b413f8016016c29e85570fd21d2c3f3828b0132070409f8be483831fa43a587e7242614f4145838700fa5a5c01a815583aa04de0908136827f0e0c32896a7027e04e409bd21303c2055202dc00b16c62d746a087e7242607540b2859b163d002e09b800b00b6070417b8be106fa14f41e69655019a0eac5c842f7826e002c02d81c1013213a417b8c3f1b061d24909920f087a075437684bd18890bde4db80cf18cd07065a58b3b2c9a1e8490981d5241e13a421e86ed097a2dea02dc00b026e13a402d81c109da13dc1aa8bff06a22f620e0c1370016016c1be853d09d20ae41d78db308ea13b40e085df0ae230ea0e0c2f71865016e04c81c1165e016c59641c1ad721e841bd84e909da15c421e8b46801704dc00581c10ada13b4608817b0b362e422b6c4ed09d215b427b84390af915b62b68ca48afb15b464c41c1801604dc2748b3b16ea164c29c855908de2db421c84ed16f5002e09b8183038214f42be800b0afa13a427684f706aa2ffc25c8d4086ab02ac21c8c070a7a35041aa87e8801702645f484731a821c743f387e90fe2484c3a587a9001607522bec37d0a7a0a2c0c1810105725ae442483f58f421e8c09f813924261d2c0ea81d72caa1c6400241c181320fd459a8b2f038235021fac4e92d721e9c3cf8d4109da2dc421c964686ab) (ReplayFast.packedGroup 6 0x22a028c6452d0a1ca2002c0050bce002cb5880dd000a0fe406b80e30faa01442048c57077a313a071c0d701ba1f5402880dd000a14f40f685a718dd035e06e80050156035c29e87ad2b4a32344ca843e81af0cd447040d586921e8a002c00b2d62035c00280d50272002c06e825101960e740519031259e038c3d08227044a11cc00494b718ee56f462c413981ba14f463e81ed1941035600596b1000a0352071c53d1181001600284f701ba14f400585a10aad00160d880d701ba14f40c184f70aae1f9c3f4920f0e9639a4ad5953900a2001431680e30ee63152002d20f242614f41c186512d4e078405f80350272001206bc00b0292002cb5880d701ab037429e87ad00a2035462681ed18c1035629e87ad01aa31fc4c6843e81ab14f40f68c9b01a314f43d6837d066a56f4b488747138a583401287a101a2035409c805f26f2078418640d78016052406b81b1ad62002a071c62d0a7a0df423a802708de13ac028835481af035c27b862d01ba14f42ab87ad0fce01446708ce30e1a314206bc0dd09ee0e0c29e81830aae1f9c3f49213241e1d2c32896a7006a04e40eb81d50e3202fc002c0d700090376005814301ba002c055811f01d2038c103820b1c8a03ec0d8934d16e106c629c80dd001606c4055811f01d2038c103820b02ba052472280fb038e5ac45af9539108a1d6c0e981650429071e10d95ab038e073210dc379066a583210ac50f0d2d037600581b1029203745b385390f5a01445b48b4f0436485cac58b6e81bb002c06e82f72d622d7206ec00b0362052406e846f0a72002c27b85530fce23fc90786ed0d665ac4a458b5e81bb11bc10a846f0a7213dc06e4193867e064a10ac62d2c8a12b20d8c00b2d6206c2108c0330d1d082e2478320838f13b402841b1801649dc0e38b63041606c45a0420b80162d742d08d40836306c45ae41f18a760de438e92950ab20a3c3f487f10f1e485c3d492af05be0e8a0e3c211038e082c1bc833503e200945bd84f70b4e2db2108c1c72c5e0de4108857100fa2d32108c00b042211cc03e8b7684230de438e855901f61fc43d483a306620d7a0e3c22d05ee14e423981c7257e18b20e3cd410fce40c4005407d86fe14ec0e3807d098a49ba103c78d02ba021a0fbc02103ed07a61ce958e83cf0e342c441db82a2095a0bbc02104e904fe17a821c8243343c248410188ae0b02077c6df007102663168c2280a30b6c028403381c6094a00bc549089d002e04c80330016560c27d801701de293408083bd2426483c51f9247106e485c3cf8120820300cc0059583002e2852077c0330016560c00b84fb013230345f483cf24b613e40af401780160844019800b2b0613ec00b8099030603bc0808be712722ccc23b843e820311bc2ac87e9242e496c04c8231165d03be019800b2b0613ec00b8099167a30145f8838308de13dc47f8177040e304a00bc099181a2fa400b8bfe806703bc09f80330a7a5694080413f8066002c04c80ef027e560c29d8a1908ee076a09fc0ef027d07369a68b5281df00cc287800b015607a2019c033039a079c53c80ef1b0613a42768749087a057a0f3c1cd03ce14f40c18215046314f427b829e842b13dc38a924683cf073401984f701de2a220e6c0330016560c50e81cd0a7600cc00595830132079c3f4921724b628620f3c55908de287a0e6c033027f002cac18a2680eb01d48274033801604fc29e8033069a02a4acc82152bf900ce09f853d001602640e6823113be09b401981e70eae1fa42ab84e9248e1a9c41b8eef0e3604d4b4b80cd023603ec0e98165068606ba019c0330a060f3c64a426d827e08c44ef81cd01323162118cbbf039b073409f41e7870e1d2c90b969717421b920e6c53d09ee155c3f387e924261d2c0f39696827f002cac18099039a0d34054813f169e2dbc1e786dd16d104fe00581cd069a04fc118958b105a484c90795fd01f60e64aa9835929c108c600581cd01520d34ac1962f16ee11bc47f828516fa5664afe80c3065107360059583164213dc005813f039a14ecac1958b106e1e7c2a9846f164507360059583165504fe005958301322d641c4813f039a2d4210ac0cd01f65a5c3a4874b24261fa40e9855702ca3bca108c0ab0a1e07a6722811f068607a2103c13506861eaa092c12525d107ae07d8704836b02a4acc95fd010b02140da41e9815602144a1412586b604920e6c62f040d05de13b8556824b042ca7c40ef8a720364077400b824a05dc520812502ee002c0e684ed09ee2fdc0708bf2839b049404c817717ca2ff4ac588370f3e2fd429c855682ef04940bb81cd0e2213b40edd5a502bd07360e6853902ee155c3f3920f2a721c340af41cd813204940e64177824a002c0f48153263a039c0ed81770fad076e07081da83d30264092800b039a584c0a9931d0aae1fa490b9561024e06440488617068a2ed20e6d613189e129c64341c18b661ac20bbc0ab02a64c742878177035904de31783d2824b02640f481eb026e07a429c81c1039a057c25c85590ee204920e6c3790a7207c20e0c13703d2026451f413783d2002c04c81eb039a14e404c8ffd04221e9c3cf85590aae11bc274813703810846ade81cc840b02a430b41cd81323ff45f882152426054c98e81d502ca07345f584ed0fda049c19881910122185a0f5cbe912de))))) (q (q (q (ReplayFast.packedGroup 6 0xf4a002c291020202c419a839d0662001408182cf09da43bc010802b06390016198800505be028c110803d0056062a058c29102020cc405880d3040a0012148c1790071063e38782cc83170cd41f5410182f20a440808d5d004e0b2c15083310b0e123c0c583b7136e11ba0c5c3930a6d05e619c80270df20ce419b83d7030612f40bc818b03b6075499287570c8a485c342861b19b20aba0c5c183097a0ce437c81db066e0f5c167833102ca063c0c581871a2e09b418f8749105a13aa18fd0ef19c200f418f91711ed2401c11b84a510dd05e619c81db066e0f5c0c184bd07ea05e42c3818704da553441f874b242e13ae38482af85ee09841b981abaac210220bcc339066e0fd41eb8587264a191c136417582720c7415c82a282e716bc2da868882ab1c24275414387160abc41d8cf3105a00d49098154810f5ac40ba8143019e05e42778033023a047c0848087028a05cc0d543298dfe13da0bcc033024e04420bac4ef0066035c277803302f205d404e832889df5ac40a184ef067e033a292c25111b113ee399873f0cd619cc8f844f984de188c14644ef82f613ba27bc60704724362277c4ef0066140c0d684f707e6022a27bc5030db113be01980ab012202a40889331009d035e28180d689db040c16044eb8d5611d2002c0050ea11316002857e898700143c14039800a00e200ec005003908e60028238897f001475944bd800a3b0a25cc005120512b60028acc894f00144f74491800a21e2247c00514b112260028bde8907001456e4481800a312a23ec00513d911ee0028a9088f3001465a4475800a32aa239c005170111be0028a8488af001423e444f800a303a224c00516f111160028ca2888700146444439800a32ba217c005196110b60028af6882b00146484409800a320a201c00518f50fd60028c8e87d700145f643d9800a31921ebc00518a50f4e0028c7287a3001458a43cf800a2a9a1dfc005162d0ef60028b00876f001452443af800a305a1d4c00518110dce0028bf886d3001460a435f800a24721aac00515750d460028bc8869300145d24321800a2e6a18ec005171d0c360028bd085fb001459c42f7800a2d8217ac00516d50b9e0028b7285bf00145aa42cb800a288a160c005164d0aee0028bc2854700145e742a1800a28da14fc00517750a66002847a85230014506428f800a2a4a146c005187909de0028b4884eb0014621426f800a3122136c005185d095e0028ca884a700145bf4231800a327a116c0051371089e0028c96843b001453e421b800a317210ac005186d08460028c0083ef00141038aed18e24eac0fb420b884e20fc3ab86ed08060752103c0052a4231c20fbd3e918d907c636886cb0b2d07b637b94f70de907a637b883c8187030c089955c83cb0944aed924883c7151c914801683b7001464881e303b613fc64641db83b64eac57d41e3800a15ac64841db800a548464841d18b6215ca0e6c2470c0d071e03883f68363209c0bbc45b2929033e002814916c2314c6448005293a3242060c5430056277c909920f03aa075c37686ef0d7612fc3ce80c1019d05762eb81e8829f02ac30340d58a860df495589c501aa1e820a4d521029200146a88b7924a232c20a4c005030631ac4bf8c7316aa1ae4a9c883f108a1d2c3ad838b0a860654a8a4089810e047a00bc017011210b40af40178112057c2848153090e005c9944139800a2ec208cc0050ea22ec2080c00514ce0cd453940ef872e13cc33a827e81c700143cd40d383b6053a044cd5d0f2e001453395831aa2001404480051aa23242068c00514cd02261c286a7266a015a03ec6250c462fd2034c0052461009e0028a728047042c013402182e20dcc0c9400b87762ea2002c005001658b43d6400b82be0084011800a80b71774195405182ea56240144025890a042c32b84671c8a209a002c025000a0144010845700d22ba458980ef00b6496c41b81cf0f3e05740f2405b8042115c0348ae9162622dc21f8aa480a3001422b80ef0f59009e10f9362804b001422b8101000a01a4010845700a20014034845700b60094576807d15dd009602d800508ae03bc0138379027202241df807d0b920094416408988ae0014ae790310fce350455e405b800a115c077802700d200840448ae915de0dfc02d802507d62b0a044c00508ae009c01080890e9e2ae2044c02700b60de4002845701de00843a780e3004a20b4369405b8292009a028cae71aa22c1a012c26f076e0092013c00508ae03bc0688069004e2bcc0fb8ae315aa2bec1c28051158a016c21740518a92001422b8af30042349c0e882bb15e2052c237821100a24a32013c00508ae03bc06880690042022456c8ae7160e0de40698027159213ac0e88afc8113034400280690042115c044811915d22c4c0b781f1159611bc0e88afe82330344044800508ae03bc03480d302322bbc561837f08ea11bc0e88ae48233001422b80ef01a20224069802106f2009c07180d1000a00840e888288113001422b80ef004218b456d8ae106f202240f18ac08113152400280eb0576349c0a5803303a2084408c808915ae01c423786e908cd040657987e303ed034600280690042115c0808af5154a2ba406881768203001408087ac8273008422b8b1102ee168c58940e39aa22b2a06ec06d0239035e0d781b30122) (q (ReplayFast.packedGroup 6 0x28e03686b30146002a06ec13d1015028e3768385107e485c71d86e11715008e01182a509fe55d2011c06d0d661bb44208717107e01b415281b707220e6c6e883170146092c19883bb027e482c990800b0d6655d401180dd09d21e3c17686d681bb0e6c6e88331077604fc152839124164c84005806d0d6655d401184e905c61b5a051c39b0552043c9e9400ba416028c06e800b16b10376905806d0d6603741dd813f174616345c340dd814601b4359920b0dda21143ad94d91639028e03686b324160a941cd8377062e0374376920f2a2a03ec153835b014612bc0fb40dd86ee0d0c152920b01ba094456184a9090903760368377062e03721bbc2a5073601b4359920b27ce0eb49ee837706b607dc49b84bd17e21bb441f92171c762fa225ec1f70d661bb49db8ba8895f1d244168d83247231a2254c20b17e112169d58bea854b11dc152806d0d66482c24282df0dda20fc90b94a7064d121623b82a500da1acc242894b05cd121615295df105a483c944806c88ef1ab423b4327864e0faa23bd20b01c50c9eab083d8854b0c34092c341044201b4359955327120d6c0b28cbd01f635d206ec39b2aa901b6092834101ba01b418642a38d7231ba112cabf17a62ea428b8b2b027a1d149f48bcc833719140cd4107a2e6198c8ba40dda20a04941a183410216046c08e8755020e0374112406d824a01b40de83410686482c193418b897e062a036d20b024a0d0c1a082a5163a2a5c03693e9024a0cc41a082a505450c7e5ab8aa927d205ac5bd42a580da0a9437981ed039e4fa43e182251ac60472152c06d024a0d041a183312416179458e94f1152e0a8e592816b82d60c7a036c12500da17941a082c080db01b432f86f480db04941a082a3024a01b41a182a5079e05ac23b42a582ca12a2036c2a501f6121403684a9844a073a036c11d00da073a242c12506860cc490583cf05be0c7c23bc77508910a96092920b054a08940e782df03a61d5c90b8eaf24b50896112810708ed0a9618a8484824b0a940924327861a0b041a4946706a90a969748359071e0e7419382a5095e12a212cc4bd04b25af45e342598c4a096225ec257172218bc5e944af873a0c9c1108dd10a9a047408d86990082031c2328f2d262912a6974838f073a0d6419382211ba21296186831d0582277c15d447b87a60fac16f89df07b111de1ce873a887b173c9e544299936189c6024303868e0c0a213c54526050f86361914486f70a44a2c428986f60a2216bc4c5210909fe1c9828305ae09fa1c3c33d1a21066e0cd8cd882870e2cb01814286db33ec5b8429d8c8e55349929211053a20fa1b3c34f06170e4c1854353a03e0d4c7a640b19ad202c21a9c1851fe90b86285927484d30cfc664425f96c6097c5bd425784e632149058cad04d200e4170825702ca05ac65281f70d4e0cdc1a9836d19310d4e134803904ae05ac1b38ca485c307dc12b8cad04d200e419b831f27d23292139c25704e609a401c93ab09fe3292139c2572aea2dd4134803904e6258c652427384d200e421e83e084d30b84642825704e607dca8f8b750dee09a2170c25704e607dca8f8b75096a32b2139c2db04e6321465681f713a2560c5ba8287a93a10fa139c257002e09cc5ba854704be5494652427383ee4944656426982b20b6c12b850d0a8a0df40c18565069632b212fd3ab00724eaca90825307a211e412f8d0f04ae10ac1b4425f873e1bfc0a9c1f700af11e41bf960102a6565c12b84bf0c7e0da480a80cd2ac2097c41a835305c209ca00bc287141e005c02b95831449015e134805702be527454a405788f6015ca784017850e283c134847b14ea0de400b8a25066a35444e2878902be0594359854b250d005e1438a0f04d20b6c00b4287850e057c0b58269152a0cdc18f4287952a11ec24384ff08f6152c1348d45105a496c29f8a8684d307dc1348a75152a12d4143426983ee0e1c512826915290e1e23d81f72a3e283c54a847b2756261c0af436d89fa10a4ab842879aba2892134c269096a29d2134c38b24a209a41d287a30e961e84909854311020a1c0af819599f606541c3428787160e943d1842708f509a62a1838b03ee0db43a5921711ae1c2491386e5019a09a409a869d0c36292c1438a3886db1d5c3d192ab0662015c23d836d29e2057a1b6c1d503ae150c1c5888119f6149c3a48ce10e9a296a02bca950a860e2c23d86f70416057c02b847727561a740fb836d141d10c62188373056e1222247c415056e12020bfc62502fd10c615a82b904d90ede15a831c872b45fc33891e88287188c0a1434b8a86148c257834b2ab10e1e76d81d6863f1ae427a84c685fb0e1c18f8a9912f60bf2042c11301090c7e18f82fd27562cdc1b3c50506cd0c7e18f93ab166d0c7e18f84ff05f90e1e2a682fc863f2ccc27e838716620c7c59d8b35167a18fc31190ca870f0ce41ca8b2f070e2cec4c08b2d0b0e2c6a1c3d3ab166e0bf427f8386872b0ccc1bc82fd10a206844e28b370f4205949078430870f0c7c59882fd0672588c76983a3166e26ac3d0431f90ee0bf2166c001055f1ae40af4271870e1dfc138418b826a20ea0c3d03f2326061c8064151966a18945bb40d3967614045ba40b19ae233140c28d9e81471bcca7d4021859e55ec0a88d0f072a12a2002c29102020cd4002830d0206) (ReplayFast.packedGroup 6 0x8c40b381af28ce0f2410d410fa94a06543798169021e0754b588c0483ab059c0d784b5028626fc143820682d3059c0d789ad19360a1c25a8c58821f09740b4810f02ce06bc4ef826f1a7e002c61c419582ce06bc11396b10422277c1184167832a059c0f1803904fa4fa40ca416782ce006c63b81952a6e2fcc63f842b0445059e0ca951903aa059c53f41d582ce0654a9b81d5180605a60b48c9883ab54640cac21d044e580414e41679aba059c10d801b0806089c0ea8195105a087423b920f2a9a08520eac623046106560b395670461059e0ca822d1aba059c0f095612b522984a9b8be682cf20b490792132a7207540eb954d0dde1bb40b280fb0c8a1acc0b3422d9502326ca9b8169180907866ae956718b1065608795371502188c53c416fa10a19bc86c410f8852188c3128bfe817f143401c403d874a1e840f0854328fa1e8c3a592130329006e08780bf003605bc521803d14f106d619e8584817f006c0b78a8106fe02fc0da8a0703421e84907833310a21bb416189c4836b02fc00d8a8124ee49440d740bf82de006c53080bf2a3e06bc540833f0b0a28c205fc01b14c22a044358a071aba0ce405f81ae821f006c54040dd92f600e200dc01b27d205ba00dc01b01ba2ee49d58ab481bb006c06e8c9d27562c1206ec01b06fe043c17f94130cf21e8432286b9242614b40eb8c3501f6219414b80dd0239006e0b7850d02de1e5c0b7822d00360a342b18183035e052491a82db067e06d45df815906950a362a2816e803705bc2a595250a0e006c28d8d45035e1d243d0828c845b05bc9f48c950d72545407d95fd176d05be10e816f004208b4118808704220a7cb57416f854a08441cf823106fe05bc10a800507461e8c90b9561044d05be1528211046205bc11342a5810e08b6118837f045a0e7c14880bf074606bc3d18d5d242e086c92d829f8a7e089a14ec16904210a361b886ab255600e409a83311e2109f69d5815e82d305a413e87a304620e244ef81af051a100cb5c816f074600840028214851b0eec14f416984fa1d5c41f8169035e360c3a988392ac207540b295390dda1acc2128c9c82d309f43ab81d502ca20fc6ae8169085600f437686b3084a31e41c89553177105a63d18757107e05a46308ca12b7a546463f427d8e96485c6c181af2ac209f490987a11aba3184ade8c7f0722554c5df427da42e55843a58d83035e08c49f48c9d19f609ce3cb803884474fa463c416983aa05940eb80fb2a9a1bbc37695390c8a1acc1188167884a30d4b4282b0807b00f414440bf86fe0e8c3d0920f0dde484c0eb89c50f46485c3a587090a863364913925111ae167c34f80350f1215440b48167017e1adc3058630821f0ce401c403d866255844ef816f105a043c909803d0a8e1d340eb8b9714a603ec11195fd02b648aa129c54b13cd092e09c8333069106be5b7810f84a62da41258b5b05ea54e49d586b9108a2a843ad834303aa00040b2850d036606bc1968159169e043c35390cd097642d2137c00f0c7e34f47ce4253a7d20bd2125ca1d04a62da41258aa1246a3b5a129c2f50a96092c5509235067225d2125c2f527d22da435c951501f657f45904225adaa0f6a104c24b04ee491c41b871b041216a42414209844a092c13b9247105a483c1cc83431f660d64a4e86ed041209d2125c2250722554c190422584da248c29f828c82770faca3384ac81ab13e4240405f80be12dc165849101aa034421f828e80bf017c165815f044a0344a4e828e81ab092c02fc2cb004e0df4080849125561e24a0989c50f421e8c35a86b724261d2c0eb805f051e494418087fb058a0354384860b0d4a02fc0b3813b0c61092e1658225896a0a3a104c17b24c105e631b82090d5e543a0b6d20b00d1037e2a180df0539054e20a82f70812277c1b9413f871617c41d0412586fe0e241b940dd846641ca02bc061244210f2010c017004207dc06e83f506f2015c09f83d080af049412980dd004207dc1fa86ff00ad049623c80dd07ea008492881f681bb038c010c01701ba0494129802102f1049690583f508f20b3c06e812502da054c1e881d503ae1bb437781650d660f14a3a826f06ae0a5c68f8cbe82f304941e8415388f220fc907815282db11e43ab921302a7347c015839306d104fe1fa833301ba1bec13e9151045209ba06ec0dd07ea11f400b84790df604fc1e8833f03ee054c0a48253096e10fa09fc0dd07ea11e4092813e81bb0d0c06e83d0827f07dc491853f04e5049623c80dd07ea0dfc37f8179212e0cf427b8ed3074610e430c87a081bb03740fb86f51af5037623c86f5073249b4a338252814708fc303406da1ba0e54332866322d9008e2bd88a880170e6c03683ad06b624dc152806d27ba028c011800b27d20372087c583274903765948bcb293a2f4a036c06d062e14941a1834106620a940518023001601b4359920b01ba0bf411286a7248e55cc41b84e90e3615a437985a9159d037600581250d4e0d0c19882a50146008c9058039021e095c06e831e821f002c09286a706820cc4152802300da1acc379856909d255cc0b6853f1645028e15280a30016043c19b865f27ce18fca6d82592121028e05181258046002c03686b306820d0c01c8b2b178e0e0c09e85410dda51c441f40a3824a01b405193e7062e1492087d5210071))) (q (ReplayFast.packedGroup 6 0x127c1898d4d05e60c2a0c9c6f903261afc2ee889683270b3c37c8605071a0cecb1f418facca0cf40a641558562055484f82a5215d055618f82c5213105366bd837a8207053437a8d7b06f6055437a8d7b0206021c0a041639af60174842848f036a10c20aac51f0dea35ec0a68607047246748bc8291098a064c0ba414d86760cf4194414182820082091c231027103061bf92af0dca1a7430d848d0df2138a01ec027073e06f4033804f00560a2c3a7803d01820d4201ec37f073e113ca8e8005074500ae02e80670286013c32f82db06fa00ac24483cd1a461c2446b9227026a033434e803d0912009c67082310f420cf418783a30612084c1ab815505220eac0f587948057017401582b3018209d2015c05d06fa00ac4ef8543074a4e644ac87a30e961c2446b82630f32048c348878b0f8e0a6483c404f804e01740a1854300ce0df40a687490f4220b438488d724fe4aac91386e5026a0334198869d009e084c184954506ae12fc0aad5492a3608c410e82030e0e00a20a6c54f004e484c90781d70dde03ec2e2414380ce01741d78143090226dc23a41438b0e0c3207fc3d3077e0ccc07f4067829a050c04c839d04a2573c01380872a3600e4010824b061a01742a18cdb00cd050e02e80270286573c0da848082870aec186832102860e74128951b0041053602e837d029a11d42a083cd004e05540438135077e336c1e983870619053602e825d0df20f2401380870522302c1808451218d00d6b26824d006a1e8a0a0c4bf0c7e10c48be403587161d2c90b878f0e12235c91380350246050434f818e81ff3b1c95540e99da610ba02ec27d05fa009c019805d05ee11cc1bf82c1029a03a4142835706c60e74014827701fe348c2b880211d5e1b8c372869d0c361234140820102c50536013827d05fa021c02e82c1050a00cc074802905ee11cc1bf82bd01ff09f417e80ff05be05341c342bd85aa0fbc0278291074619e43d086b324261864877832f03ae1b2415e42c98c7e09fe25f917c84fb017413e82df05ee09fc15982770b0e0b0213fc05d221109f602e82f7066a017417b847305120b9a07fc2db00ba0bdc224814910a20f3a07ec00b004d0176013800b01fa017417e40fd8e260b0202ec2e708e655842b7920b05be0e6413b824d08e618bc29f825d072a1ad4ab086b7105a233c909920f0f32192416382c905820d04a7080ff01fa0a5c13e805c83fb033409a81fd04fd0ff6075869487f7456c8b082c31ed10ac6855909b056242f21fcc077045d0fd612682b50c790f9612e838126450f261e4840885ff0e9c17f4369a112422c1658f42841b42f41b4909a839b3df41528f84835f0d1411095bb039a17642eb820c813306bc04c43df87be0bd41378f5e87bf3d8400d915287a33da417a916e87971bfc88543c988ea0ea41e282e7079249441ec43c9875211d41e282e7036a0aea1e2d601004d0ea61d483c500710ea6a9083a8878b4eac60393e90751045e2f0846107ee5a4c08b43bdab0600e21d6d539088500f61b9844f075e0bf4b11803c87370c7418681390db60b021cac38b07120bf2147c507029106a614780168347011c11240b5816a06a42b540b5816a009a0cec023274102d61a1819d0352068c1988091072a0c3409c804f016a077c16040b58f124aac35987a3090e02d21cac33f01220d0c0d18127019e077e0c8931c816b02d40ef439387f2115a1bbc3f907c902361fc808c86e30fe41ef401b882e006a1b4c41900350d2e27e801a865b104c00d431f8822006a181c3cb0035020e041801a85eb107400d42f189e2006a171c40d00350b46205801a8597101c00d42c5880a006a161c40100350ac61ff801a85530ff400d42a587f6006a150c42100350a7e20f801a853b106c00d428f8bde006a060c6db018101ce33f8072851b0e3418140e981d21f02143c1130de10186030843c83a317740e8427d83ba19820efc54303bd09be207801a80cf0f6403382de8463130c18e417d82fa0b42083c4fb0e7e041c39f86670cda45ea117c5db045b05dc1fb422786720bc2111c33914dd087604f8093005108462198210831b06343a1903c843711c400d419784ae097c0fb8541032d08561048211847a181a104c06304ae0824105d07d217e19cc8694209841219b433790788413427c83d90bd0ce2113412b4207a1123ee484584b920e507ce22f811c83c7024497341e1891612ca0eac087004d06be104848082d3150c2a0847482cf122c11740d184960d5202fc43b0daa006a013c0271aba017a013c28f02ce009c06889230a7e11ba0b3c05f07760a82087c4b3045e36f200dc01b021e100c0b381af18fe05a41058c7882d3006c087840318fe26340b381af050e31341c593ab15e215142868159069625ea087c10f03aa059c0d781690b5236ac2a08c9a82d307840b48c610a8a29840058c1d0ace07844b6816902ce06bc37980df18bd078619d839902ce06bc25a8c9b03aa059c0d78d83249e30120eac1e1021e07543a492130e9605a40b381af19f6082c1e48c5a83c307543a583c918c1043e087803883ab07543a988390e92483c0b381af248e328437686ef2a9a1acc3228c3903e62efa0eac167035e524c3a49213021e2c140b486f319f653c464e4195ab8a574a0b4c10f077a059c0d7823128ce086c696810f077a) (q (ReplayFast.packedGroup 6 0x1d2c3a987a3107256a40c541938662056c09b845308aa188c25f80a107a603ac176805d038a1d2c3d1818ba5560d0420a406580ca05620bfc19305de0b0c79a4159805a08d400185b10b5616b42fc85770af616541a086f70d824794313861f02b2411c8c1918522660774236868d0ba615d20acc62303b615dc2bd86c10bf21bdc11a8331000617ec2f58665056e05648f682a306f2216a0acc5790aee19740ac8c4682b7472c1618f8082a70b0c09fd3591eb5028679782c31f5901fe7a482c3215500b61a0802c80db0d2c3538554805b17e41a28039067a07dc19885eb00da01fc0168c8a80ff0084398825f275601fa036c02100cb16bc2d68888800f0a5406d40038b5e16ac2d685f90bf615dc065806d0042095c00b800304de113419682a51bc242c4003823f1f123e442af811d050a08ba003c021002e113415290b1000e222496440079bc20cb413780cb1f123e44123855f03620472001c5fb0b5e001c001823f01b9000e2fd85af000e000c11b80dc800701b42fc82570b6216ac2d78007000616bc2d580628007428483180170482044c83a909920963eec2ea82930142000c06d400780da17e42fd80170042032c2d885af0b5616b409f80a9013e024c11f82370072029c1a590a52592427440784cf000e46248a5918d226a443481d855f04ce019437387e1231504fe2fc806d002e04742fd85f90b5a16bc0368021111207d206ecf4505964262059c32d1e9902063388663039501b60e785fb043616ac2fc806d010210241e486ff02fd020603681d3039e17ec10d85b10b5e16ac04080dd075204fc01c80a9023a066423081f50a0e054c059866b1f1904fe10d85eb06961e1409f82b90672455c8a7832d047e3d9209fcc4f050a056c5ae813f17560fd209fcb5d185633e49ed40dd8102073c2fd821b0b6216bc2d585ad04ba415486d85912141020603681d3039e17ec10d85b10b5e16ac2d686250ce2411c1d4953701022d742a6897b0072519c0fd90748103020401c833906fe54dc1d0813f11121e84909836c810354dc0548a7b051e02ca036c5af0b5a17e403688892aa60e34071406d8bf6086c06e806d07760b9a036c0dd03a617ec10d85ab0aee15ec360883d00da062c35c808083171ae45b840dd839e17ec10d818b088a153406e94672416318a0c5c1cf03a617ec10d85af0b5616b42fc81e903c600e4289946707b212c41a3884d0315078eb5880a903c612fc40f819883d3074c2d585fb0aee15ec360883d0d7201b6036800b00e5074e2d785ad0bf2074c0f4815f0b5617e42bc85770af61b0435c90dd13a60e3c01b865d00d907a6444802683a707a401341cf8bf6086c54485fb043611d40e983bb0e26074c2fd821b181a16c42d785ab129e03149b18c41056a073a062c54d0bf215e42bb809f046e0a1c07b80c5018e11a432e92f3054d074e2fd821b08ea16ac2fc81d30ce214ca0e9c1db0b5e15342fd80dd067241cc83a823f065a3d020e7cf41065a41d20e6c1990ce2198c8ac832d1ecd072e8ac82a522bd06660cc82a505963dca0ccd1ad065a3dea04ac3e70baa3d6c161913a810302043bb854700fe197c0409575286a04740cc8285012a01c4251860702a906660e7808180fe197c1da407f9aba02040cc82730306151c6b0807f2a322fdc628824d0702076c35381cd069e074c41682850f320b1c10081cb03d50806142816503d755d42a68643019607aca0081de83d706dc1dc41d38a8e3584ab28bf6839b0204139819900fe546462881db066e151c6b08bf720e633844169564839735845fb824d261e072c64080cd0a7e18bcab093b1119e20b414b921303a501fe040819900fe5464616407f84e6060c04085471ac2002c5fb81db19020f9431795610a7e233c41686452426483c03f839d240a0d641ad8659055a0d3c07d94e0833332cc1398d5d03ee0cdc2a38d611822066464581cf050a2f2a0ccc28904ad0206b008d5d1ffa020407d87970cf65832040c11d0102046c6ae85450a9a55d44bd84e90cf600e40cc8135138a504c90281650c8a0d64a00846700e206420decff11fe60a7c7994193a0160bbc8e7417d865a427a0bcc2c3065a47320adc54702b5056635c91f523f6008c92b4137826e473c7c282c32375054e19682f523850546827948f007e3dba09bc137235e0b2c7ba4137865a0732069c0d305fa189c0a8407d83b601f45fd8625026e095a0a6c423094608941fb4145841a3d22081d1d7239659ec82040bda152434400d8f54809f151402740b387be45548b1832d1ec5013e01380b3009e52a437c817b28760cfc08182cf0a3a0fc41f980bd0d0e1a1470d85ab020a18140888145005209a441984cf06ae51d205ec0b30206013ca5486f902f6146494386bd099e02f40b98159086d02ce027817b0a32146c28184de809f040c28e85192abe02cc0c7895b029a1be4027414d91e2136c44b404f8166063c081854902fa05346bd868708c20fcc02787af02a505362ed86050b561a1423083f30f5e1292059d665029a063c08185490d1205e435f86bd016612920bcc5190a36137424d8154829b063c0c981030a92146428d814d037a18140f5831902f2137a0f5c18f0206152428c851b09ba05e624f8179094906f60c78193029a040c290851f0a3a146428d86bf0bae13742738685093a) (ReplayFast.packedGroup 6 0x44c3b192f701da031c02880f681db05ec04580b50656032408880bd012202a419283650196153c23284d9009e03b2088c0b5017a02a4043854f059e0b540888447020a119409f955f12b603b209fc6fb020305d416440c9811602d40bd83990192009a05ec10128b1022e281813f02f6032c24384ab0a9e06b404581bb088e126405e413f82f606cc1a186f881e30f448b840c9812202a400580c91f65016e077805b0bfd02d61a280b481df181c001925680db0cdc036403581de298c09f8a8902a6287c1cf80ef14c603c41118a330b0e06d452a80351489054e0778a63004e547c01c8339151203c617f802681df009c07780f114dd03be077803902a6287ca338a8882a70eec51940efab06287c077815f293a2a2209fd20b14dd03ce026811e81e30e9cade40efa7d2009a076c1190df202648a887bd1fc1039607583970bda16dc75081c881930d6419240c586920c340b5835081430ebc159848080f3185412d80c90f9901ce9a0800327f501a62a2850b0946124c2509638807f0de41c28414805b0664077401b8df20464af7400f8d06041c01040038006003c41e400380f216c4001904f001e006c2d585ad0bf2009c8f291eb2336099c01f8291010e00b41d7403fad8601a2007c5ab000642fc2fc86f701e617e41c789d3001e17e42d585b1003603942fd80030dea16b4079838d01da0d742af904f0142032c08f811b27b608dc1fc8073007e1994078400f8bf216ac2d8801b01ca17ec00186f50b5e16b4079838d01da0e3c1c8835d0abe413c05080cb001e03149b1811d00e60fe407881378cca0192079c5f92aa61bda078d1e705d2465a072c0e50bf21bd2076c6f708d60baa050c0a10036000c84540e58b5e16b44a840a18bf216b42d880030036413c05081f705d2430a050c361241a1bda04ac07f213501d60728f82807f16c4001904f003616bc2d585ad00ea1db43b4803f22a501d60018074810703b47ad4075a25e4d648ae406580ca454a01fc03f08da1384a3d806ba2d6099c8f14037a30e463c1618f6a805b17e4010801b0b6216b431286a707d63afc14886f52d85006e03c8235047e000c2d885af0b5617ec827815100d603bc3da875f244201d400d81531eed006e2fd85af000608fc11a80790b62413c00d803700d616b409b81510b5603bc3da875f244201d43b387b30586402c01685a480eb44ec9ac91a680d7006c01b85b10006413c11f85af0b5a203c03a8f6f23764024035903c80eb006c1ee803709d216c4001904f0b5616b42fd8577010601d48f1810300d6403a03ac0030b6208fc2d78151209e01e42ca80748107006c01b85b1000608fc82780790b5616b47c08f851e6a099c177802d03f5006e2d88003047e16bc0a8904f00f208d42d585fb0b2a025400d8f8100eb1ed43b387b307aa00b60168075004d006e04a8083003645048eb87b50ebe488449991d908c2085c7f24095810646cc8db8f6f22761ed4133875f0ece48843928933237211847f18d8729aa174c8de84db0319020e04191b31ede0b448d340838106006c16191c881073ddc1548f7e806f16c4001823f0b5e05448278079046a16ac2fd8595034e028401c80ef0f6a1d9c3d980370a2612dc04183d5005a009a041c0ef0f6a1d7c9548f6f234e020c04a4037814216c4001904f00f208fc2d781510bf616ac07787b50ebe48840658235006e3a6c7b7913b234e24cc6db80e51fc6153422e8806806f16c4001904f00f208fc2d781510bf616ac07787b50ece1ecc2ca803707a903be0ad91b681db44ec161913e81cb05e48dc40a1893e17ec0d380ed0196039405040ed899a3f1a072c0031ba90286001823f0b5e01e411a85ab0bf217ec1fc80a105360aac08e90bf01ca005c33291b881cb08fc08e802700ea2952050c459100d01ae0c2806a80f3000c83c4075805a17ec00185b10b5e16ac2d6904f006e01e43b6876908da097403a80f3014101e62a285fb005a00dc1a082350bf201e43b580ec80f317e40018235005a00dc1a083b50b5603bc40780e522ce44bc81b845500f23ea48b680f12509039611a80030b6216bc2d585ad0bf217ec2f580e50ec201d49bf89d3149a0bf400b819b055503be1a0854d0bf21582076c0cb03ea117c26a83f909ae1bdc12940e581e20286444881e806f000c01685fb047e16ac2fc815b13a617ec001823f046a16c4827825d08da1d7c910806502b200b42d5815b08aa02842fc85790aee03940788397006e1972072c5fb000608fc2d885ab02b6115405085ad0b5e04fc07680ef01ca059a09fc5fb000608fc11a85b1209e0974236875f244216ac016815b08aa02842d685af026e17e409f95c52a1e48240b084f2827f05fc09f8f7682ff1154050801b05864724286819502fe005c3118a6a82b305647bb8f5b281e3e0a0acc2c302f224cc89f40659ec20b0c8ae402d867a00b42fd8303047e000c2d885af0b5616b42fc904f00ca05640c584b10326056c0bf862307a5064e40786f50485062e8b591e3031604da0acc0650bf216c4001904f005a08fc2d785ab0b5a17ec09a819302b245ac8f1818b8cca4b348f341598bf617e42d685ab0b5e000c11f802d0b62413c0328135032605640e58623097e0f4c176818a8397032c6f08f810036475c08e849f02ed062e198876101d6033402e8541038a)))) (q (q (ReplayFast.packedGroup 6 0x14c1aa946724160d22029c01b0682007a027c05d009e014c02880050042009c9b483f480a70c741d78347069a04ea027c321068e026200dc02b000a008403c801b0862421200dc07900560014010801b091e421200dc01f00560cc400280210036186c027805d19b220b490783012a9a09b2027c5ab004e0e5c075804f2906072200dc07900a6001401090df210a0adc00d4053800a008473f84088057007c013802b00a608ec0338d012aad019e002802100ce0ebc07e81db0572442203cc0050dfd019e00f80670662009c005812510b60dca033c01f00560014010862500ce437a029c30d003e0cc42f580050042014c377883f242e019c01e867719b201742f280a080cf001437a402b866217ac0028021004e186c2d5802b061a014c33b86ef107e485c66c805d01ca18e405093a30c2a5632029c69b004d00ae2d5800500564e8c03c863a8057094449b8026803f009c01580530482007c033808b04f609e40ff81150f7e0b54434408b800a20649f280798c2a1962033c01d005618cc00286fb004e014c0339547013201b4043829080db46848a882952271019e00e8005004210c47ea4053801e00aa027c005004e18e412a858e807b0c3400280210c460aea015c005269200ac00284bf004e1bfc029814122fa0a440ba877d035d00ae002802104ba007437f83c9005639fc186402b803a551c12e83c9000a1bfc01080252b9e14fc3118099229245f415b829509920f5a00ec0052691006e00280d4801f00143a09112800b0014905800f0c36001400e801b00560174013800b0132013c23d402b803a0014007861b0036009c005839924da560c1dd867d007200ac416920f007a54e41f1844e807b3744198839101320e241268799058e186c04d80c50a62153c03c837480370ebc00d805d07760c3200dc3d30702009c0058099049a11d406c8541003600e409e81c30caa09c2007c005004e002c04c8399003a003c02e803d009e129c1d7847503de01461a0830c80370e0c0138343003610bca9c883f0e96578c0e2813505ca0b742dd82f10df9013ea3380390686006c0278307293a1112027d49d089d006e00d8026807b0074007847a8037006c028400f800a0e6400e81b71ba2560c1dd803906620d24015882d241e484c18682bb018a14fc37786ed0c8a1acc00785310bd60764036402b861a0c9caef82ba800b007400281db06e600ac41681aa80571be4002920f0dde191434286870bd6186c37686b3075a484c01e81b7005610b414881db0a6207641a5804f1aba0f5a027c6a729d64a7a01ec005005610b4148801d0df2076c013805d28ce425c84293ab07ae0cf422186cf024500ae00e800506e6076c015844308561022015c051000a02bc09c401d800a009c00e8d7300ba00ac0ed86f91bde4214863817104da162c66884088057482c00ec1d5003a0f1402e802700160264389816900720d246d587492426483c0eb86ef01f6191418d8466803b0754002842d000a076c1eb9467078a017200dc17b0e0100161cf80250df20014343864500360a441bf9412803700ac00e801a805700ac1cf802500ba00f40a4402b804e00140288509015656da00ec0270122049c132401b804e047c08e812702120642002c04f00360e7c00e800500ce00ac0a440678662009c090820502310076027801b073e00941bf86f9004e0e8ca0987a30c8a485c342861b06021b9402e853f02420072027c01b073e00941bf802705220e8c3d09213241e075c37780fb0c8a40b4233401b873e00941bf86f90cbe019c7398e7522de006c04580c105220e843d0920f01ae013c070916107e24dbc302809d0b5645c4373868481c30a94165915b1a923da206bc4b707d20e4c8b087c725520dc42e685d10dd50306013805102f60cfc380401b804e03fc1cf801b0071019e1cf80270df21b3c03380c1010e0144057812280cf0e7c01386f90d9e022c0918d7300cd022e2fe808b031d03061cf829100720e7c01386f90d9e0264012837f01ae491406040d784520d22060c39f004e1be43678099056600942fc80c10a7e0f22060c39f0182009200dc02506fe1be4148801b22de0e848a887a1241e035c11f85fd0bea3da407882cb065a45848ad967b0946093a06bd3d70d0d028601386fb02ea0e5c07580e503ca4682029c63f097e467a01fc81f001a3f22012c0ed07a6009c0ed80f301ae00fc0438053085e0094050899080a7009c0708050807f035c0db802701e603b41e9803f03b60efc19980e90df21b3c0d0941309021e84322822900a614c43438549090e006c8a8845f046a09aa074c0ed07a6076c199803f01d1035e07681db00ba035c013814901ff169c02840f383b6008437d80ff00ce03ca07fc6fb01da00841e9803f004e076c2b8809902160f0c079c621075d03b601381db01da0084186814304c2161c1d78515090103b637c802701da0efc0ed814305224eac21786cf1ae602848a8833d061903b601381db0242050a06bc3bf07a6009c07f959f037d032602380f2817b256cb528466816b1dc404540178436005a04ed16f04de456a045c9e300a3022c06480b5017a02a404380510df21b3c09f40518116032408880b5017a02a4048817b064a0d8c04e80512a91027605a817b01ad014604580b5019202f404380a9027e1be4088809d0122) (q (ReplayFast.packedGroup 6 0x47c0248029029603da004c1050212009401980cb00120044014801d00b201fc096845f0066128c02f80ef00561774095809d290634041974087839a021c03a409d80be00ac2bb805a810f00b40e6813680ff00cc0848011003a0414014800900a20094065807708c614aca1340778916117a02cc113050601b410a401180220c1200ec10900120414012803301960054014813108be016403b86071f9201ec00e880880f71824259407782ca58042748033020e017c03680870942543c02781f7007206f40cb813d0e262ca202cc1130506511c03681548067006402c8097006602843a0809d2cf60552019c01900b2025c01987412cf500ce04b8019001e00cc38180b4806742ac7a4807f05c6426c85e806d0942160401585dd209e430c12e85c118ea419a00cc09700261a0400c8155012e008400c80390c36026c340802700b2014401280cb094601b49fe85b5246e1c0c05084a109264c740af85350c2619041858227014a0c541b440198042016404b84d100f6006488893fc8033025c012805900f659ec6a6802109a24ccc06580190066083c03b933b005204a40f083870381006604b802500b2008433e86812cf617a46a695c700310296ae180899426258c517401989a259ec2f48d4d00f64ccc1078181261e4a940988019096622ec0e08e9f1455016604b808b012e004c0658097004a029401386810cfa02bc0c180590c36026c32f8155104e01dc0e3807127b217046a6825d0066022422f811b117609ec10f80ab0432419c834831f20c502ae3b6876f0ed21e1c23682bf20e9022624a848b092e00a410e804506ce0caa03bc61b01360474084845f0156122c0448d4c80b302bc052867d0d02009c04b815500b2004c0af882711760aac05d40598196025c01280a50d02186c04d80af02aa05dc0528681015e025c0aa80770196009430d809b02be117c6898058817729444638a5c815f186c052809b0d02009c04b8051004a032c251806d0b6a48dc38180a1263a013c00984a1092600e40af85350c2619040de830b09ca04f452f88c714d5029604b80a501761c0c050800f015e407205dc0a5016b1d040158154815f01fc7a4909b09463fc40c2808a814b1d0404b80250c36032c052800f005602b60d490bc815701dc11640a5813602ac052811c8157042411640a58026071a050c0c927f9027634087410055026696481f50239025e018805481230a0c031894f0751008601a8020800b0534002406980d20012046c1a30009022e05f8004810f08940024085a5a6001203cc427000901b6170800480cf20f4002405da7d2001202ac0f90009014e321800480a31574002404f8a1a001201ec507000900d62a680048063151400240278de60012012c55f000900864bd8004803f032402f401d868e1bda00dc50b0009005e2b38004802713fc002400f802e00d2002c013001e00140714013804a0074013801b014a004c0128005001e0f5c1c2802104da580c2044013800a0094007802106fe004c2b88098802700941bf8013001e0074ae7903104960f02007c01d004e35cc90580050dfe482c002802100ba007c00e800f210a05bc24784c519e607f441d401f889600760078005004212fc31f820a802700e40138087000a18fc25f801d0026001400e800f0042009c0ba8097086100761de8039003e0d0c00e401f804e021c00f80b5019d007e19f8025000a1bfc02e800f003e05d48a881f122f1007e0078005004e025c0a0401b80ba150c1c5800f000a008403c90d902de421433488ce801f007c007801b046a007200fc00f003608d400f837a8037001437a800f0bba001488981d100360434002800f0bba444c13f801b000a00841db81e7004e002c04c401b803e001400d803101a21bfc84b40318036007c00785dd000a0a4430086ff22a221340ba401b803600c416d8005001e01e418685dd03a2180488985af007a38cc0ba403d800a0084823917d22b6188c31281fa8037003c2ee8315000a4b0c03c830d00425afc115895b098a0c5c02a801b22c2460c81c918503a2180488985d10d1a1304823859522fa0ddc0ee861d088100c61a7801f801e177400280270056007c00582212226021c00286ff02ea09fa015c607000617fa00fc04f001e177400f8343005617dc0a3402b804e007c1a187790f1a143c042401f800a008400f81d50861007e007801f046a001437f81d1009e060c2ee83cb1ed24544018808d0e421da4a3d91830056456c3e99171007a1b348c2403d8006003c013832305b24c62015c00508da09740a0401f800a1bfc00785dd2226131401e917c8037003c2ee8005098a180c2d783fa801f003c00d801f00560014303801d042210d41d994830961007e002802b003616c437f801f105e571c16b401b8056007c028801b003e00141cc838f076101460028027072e0ff2015c00f047a009c05680a9047e000c00f8005004217fc07785d70dea01449f1858f02c6026403680bb0521007e00286f50056007c028c00f000a009c001823f015a17fc077815c803f007c0028100809f001401380a9029d00ae00f80050281007e002816c8037009402e800500420e6cae5800500420d7c06f8320801f007c00d802b06820014010830d0576003c3118d5d061a00141a494991b1100ae00d801f0056013cb58805d00a2) (ReplayFast.packedGroup 6 0x49d412282490d0e05cc2698317203100460098d49012e001c009809f27fa00c404b8029000e024c009808f09261a240658535003a004425184a1013e0f6c93a801f0b2a008c10f8001004e08cc36186cb2331009e2e3802700760dac8008fb12006471c39e403b80764a9c0fc806a804f1d7c910935907c1007685e8011812e004c1628027007a0074008811a803b025c00384a104661a24341864502364e0c0118001003a1b1c847403d858a025c00984a309420f7432f870324ea087c01e90691f7e01247f982930076036a01ed1772262401402b935880270f7401e801302a900f61ee8467004f025c00383dd0226019c01381550d0200de11e8090804f019c065809700520fb401884930a6a007e00c8d4908ba1a0a00ed0e10cfe435200dc007012d004e33f80668023006c91b400f806a014a006c06d0129001e0038013059a003c006804f0036001c05c8013033a051414f817c801f0034027801b000e02e40098f45001e00040ce8f4b063e0512007c013000e0aba006c067001a009c00d80cb0026001c0af80510946124c0278039011200c40db931d0b7214d4026928e801b006c003800f0c0e02b2003c04f0026006c0338033003e001c04c8827001a118408581070d061a8c5ce400d823a046c0388754800f006c003860700c20552003c0610036019c019804f000e047c3db80450121001e0308007001a016c02f400d8036019c014800700e6118a003c067004e018400f801b0066013c01c8063000e00dca61834f078e00fc0898041003a413c8c39195226e3f7c472918e800f004c00d803100c606740338073018e14ac030801f00660b4c003800d00220104025810f007a019403a904f0b5a4cdc13385dd01ea257404140079aba019c03980c70cbe00cc07b806f209e38ccb3f80bd022600f4032815100ea001c041406f818e357407b825d00ce01cc01985b10c0a1774b3f8113007a019403a808308fe3d22031c06100360552030c01f0036019c01980cb009e00e401480130062128424984a324ea03247e483db0f6e002429a80c700f20184013834f078e008c8cc8793211d018600d80670066013c06487b70942128c93a80cb006200a424983db001214d406380791f92007c01c8061023a119c9e7800b069e0f1c103818680c3019c00d807a803f006c0338033019600a402780130062018c00f84a10926128c93a80c907b6002429a80c700de01e4030807700f711740014061804e018203ccd5d2a1e03da030c039069e0f1c03040778036019c019801f01920f6c0319275001201bc23386f7001715e42bb800b0cb901be249801b019600c400281f2803f018c00d8067009e007c0378113016e01c403b967f0c0d01de05b807102a901be00d80670066004c08e806f01321184034406f803601b200fc0630036004c0738041003e0264036c0dd054a0cb47a3401f8036019c019800d0022004c00f811700d31a0c00140638036013c3db80c9023e01140338033012100de1a783c7006d01860648fc907b6008c000908f058a1b0c8c84059a8320164019868280b7044c0424059a5925064343405580e21b9ca0c403f869e14448a6403d807a3d3416590be807b42c401e803f01663e0201fc03d065a42fa01ec03d007e3c2c75485af031100fe850803500aa00f46f0805900f2378401f803123ba14d417a849323dd016693a8055007a116c22c805d104e00fc8ee82f523de128425191291fd247c48a391f32026018402bd22303f1015601e8f731f1616bc1ed8031001a207c0098054807b00f47b980571f120a747c0405780ae134425183530115015e4138f5d19da378493a84a31eae3cdc01884a1092600d422f8f8f0a6a3cc40fc84590ebe015c7c6403d853e00f402c805b00c6209c93a84a300621284249900f030a0a7c15083dd1bc23b948a1904f23c6040c22f81f90bc23f9c3af91e124423672031c05909a2128c1a9405b853e0a848eb4059853e0a8404591d6807b0a7c8db400580e2011c002402980a2019a00ec06f1f9900562eb802a801306dc1ae836f014e0a04b494005a77e0012001c00308ce0474038805108d2046c063804100520be4019800901ee005401c803d034a02a40cf83f7026658743ae857706b223ea00ac11d023601042338071030602dc38986f68013000c233811d00e20144234811b018e0104014814b03d9000e08481050012005400e804f00060554064804303da03da021c039023e010c05b4003800600b60648fc8800700540f6802b0bba181c082810b0012007402884630a560094019800301a600b4066811301ee021c03d804b04ae09041988347181601f2016c11f00c6352c12b894f01021a8c5ed4003802a181c0828009003a0144231852b006600b46a5821d000604bc30380250966182414686f680874c74019810702aa02340218049a1a642fc16290b0808701b412b80d30a82253c6088c1926c2231c175807d068e01a200ec015001204140848051004a032c22d801d08be06e41f6809b05f600a4024803d104e055c0214049816200e200ec01500120094065852f00ee0094065852f03620fe408484cb020a00cc014804f03be00e4107801d0186012c1a980438622096200ec0c90066082200ac4a3001204140848033003a010c08993b3002a0824001c0a30006016a00ec1050212))) (q (ReplayFast.packedGroup 3 0x11a2002c0050002047423080970062005c0198068800b000402e809880030014004802b0e82005400d800108ce001c11e8113012100260008154800b00040aa801b0002019c3408005006e047a002c067000a001e000800c800b044cb3f4001812e001c93a802d000a0924000956f00cd00160008097094600b401a802100ce011c0028093004a0f6c249808f019614d400e800b25f61c4cb4c8042800300240238097005a128c04684a1000a0f6c0118001002242d436190ae801349d40168035012e004c01280190196032408f811d0d060f6c249845d001214d2009c097094200b40178013000d007637b80668027) (q (ReplayFast.packedGroup 1 0x4eac01c4001801e025c00d8001000a019c04980250196001c10e81b900aa017404c80590005001e00280670196025c0128001006a06ec082844700aa) (ReplayFast.packedGroup 0 0x402e815f0042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40272 : (runProg 6 (evenMask 217) (s40272,get4 s40272 0) p40272).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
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
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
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
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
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
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h20 h60 h63 h64 h80 h88 h91 h102 h103 h104 h106 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u15 Z1569 15) 29) 63)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s40272 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3795,(R Z7219 u104 104),(R u1 Z3 1)⟩,⟨Z922,(R Z4737 u8 8),Z922,Z922⟩,⟨Z1822,Z5468,Z1822,Z1822⟩,⟨(R Z2676 u124 124),Z6364,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z141,(R Z4033 u8 8),(R (R (R Z7431 u16 16) u80 80) u88 88),Z141⟩,⟨(R Z1143 u88 88),(R (R Z4866 u8 8) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2083,(R Z5719 u102 102),Z2083,Z2083⟩,⟨Z2877,(R Z6504 u104 104),Z2877,Z2877⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4254 u20 20),(R Z7506 u88 88),(R (R Z323 u8 8) u39 39)⟩,⟨Z1353,Z5016,Z1353,Z1353⟩,⟨(R u106 Z2270 106),Z6034,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3317,Z6644,Z3317,Z3317⟩⟩,⟨⟨(R Z560 u79 79),Z4450,(R (R Z7684 u64 64) u88 88),(R Z560 u79 79)⟩,⟨(R u29 Z1505 29),(R Z5185 u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2511 113),Z6192,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3540,(R Z6858 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3858,(R (R Z7305 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u91 Z967 91),(R Z4762 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1838,Z5515,Z1838,Z1838⟩,⟨Z2742,(R Z6402 u88 88),Z2742,Z2742⟩⟩,⟨⟨Z180,Z4070,(R (R Z7448 u16 16) u80 80),Z180⟩,⟨Z1187,Z4911,Z1187,Z1187⟩,⟨(R u106 Z2176 106),(R Z5784 u126 126),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u60 Z2950 60),Z6544,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4295 u20 20),Z7536,(R u1 Z408 1)⟩,⟨(R u91 Z1405 91),(R Z5078 u20 20),(R u91 Z1405 91),(R u91 Z1405 91)⟩,⟨(R u109 Z2317 109),Z6068,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3352,Z6692,Z3352,Z3352⟩⟩,⟨⟨Z601,Z4537,(R Z7729 u64 64),Z601⟩,⟨(R (R Z1628 u31 31) u64 64),(R Z5342 u20 20),(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩,⟨(R u49 Z2528 49),(R (R Z6236 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3614,(R (R Z6944 u16 16) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,(R Z7372 u104 104),(R u65 Z62 65)⟩,⟨(R Z1036 u88 88),(R Z4802 u8 8),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1871,(R (R Z5557 u102 102) u126 126),Z1871,Z1871⟩,⟨(R (R Z2785 u102 102) u126 126),Z6436,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u1 Z207 1),Z4104,(R (R (R Z7464 u16 16) u80 80) u104 104),(R u1 Z207 1)⟩,⟨(R Z1225 u8 8),Z4952,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2209,Z5966,Z2209,Z2209⟩,⟨(R (R Z3046 u124 124) u127 127),Z6576,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4334 u102 102),(R Z7605 u104 104),(R Z483 u42 42)⟩,⟨(R u91 Z1444 91),Z5104,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u45 Z2338 45),(R (R Z6110 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3424,(R (R (R Z6781 u16 16) u80 80) u88 88),Z3424,Z3424⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4574,Z7748,(R (R Z694 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5384 u20 20) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2575,(R (R Z6296 u16 16) u80 80),Z2575,Z2575⟩,⟨Z3651,(R (R Z7077 u16 16) u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3994 u8 8),(R (R Z7412 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1098,(R Z4828 u8 8),Z1098,Z1098⟩,⟨(R u103 Z2022 103),(R Z5615 u126 126),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2841,(R Z6470 u88 88),Z2841,Z2841⟩⟩,⟨⟨Z275,Z4150,(R (R Z7483 u16 16) u80 80),Z275⟩,⟨Z1315,(R Z4977 u126 126),Z1315,Z1315⟩,⟨Z2238,(R Z6000 u104 104),Z2238,Z2238⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6608 u104 104),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u106 Z505 106),Z4403,(R (R Z7659 u64 64) u88 88),(R u106 Z505 106)⟩,⟨(R u93 Z1489 93),Z5143,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2482 u104 104),Z6154,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3489,(R (R Z6821 u88 88) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4677,(R Z7808 u104 104),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1787 u39 39),Z5427,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2613 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3739,(R Z7127 u64 64),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3813,(R Z7249 u104 104),(R u1 Z11 1)⟩,⟨Z927,(R (R Z4742 u8 8) u102 102),Z927,Z927⟩,⟨Z1826,(R Z5476 u102 102),Z1826,Z1826⟩,⟨(R Z2680 u124 124),Z6376,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4044 u8 8) u126 126),(R (R Z7435 u16 16) u80 80),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1147 u88 88),(R (R (R Z4874 u8 8) u102 102) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5738,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R (R Z2892 u88 88) u104 104),Z6518,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4262 u20 20),(R Z7510 u88 88),(R u103 Z333 103)⟩,⟨Z1357,(R Z5024 u102 102),Z1357,Z1357⟩,⟨Z2277,(R (R Z6044 u16 16) u80 80),Z2277,Z2277⟩,⟨Z3321,Z6654,Z3321,Z3321⟩⟩,⟨⟨Z569,(R Z4462 u126 126),Z7692,Z569⟩,⟨(R u29 Z1509 29),(R Z5317 u20 20),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2515 113),Z6200,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3550,Z6864,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,Z7309,(R u65 Z34 65)⟩,⟨(R u91 Z982 91),(R (R Z4784 u8 8) u20 20),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1852,Z5532,Z1852,Z1852⟩,⟨Z2751,Z6412,Z2751,Z2751⟩⟩,⟨⟨Z184,Z4080,(R (R (R Z7452 u16 16) u64 64) u80 80),Z184⟩,⟨(R Z1196 u88 88),Z4917,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u106 Z2182 106),(R Z5807 u102 102),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u60 Z2961 60),Z6552,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4313,Z7552,(R u65 Z434 65)⟩,⟨(R u91 Z1409 91),(R Z5084 u20 20),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u109 Z2321 109),Z6078,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3372,Z6704,Z3372,Z3372⟩⟩,⟨⟨Z611,(R Z4547 u126 126),Z7734,Z611⟩,⟨Z1639,(R (R Z5350 u20 20) u126 126),Z1639,Z1639⟩,⟨(R u49 Z2532 49),(R Z6248 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3619,(R (R Z6974 u88 88) u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3923,(R (R Z7400 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R Z1041 u88 88),(R Z4808 u8 8),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1934,Z5577,Z1934,Z1934⟩,⟨(R u63 Z2802 63),Z6444,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4113 u126 126),(R (R Z7468 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R u29 Z1260 29),(R Z4957 u102 102),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2215 u47 47),Z5974,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u60 Z3060 60),Z6584,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z491,Z4355,(R Z7626 u64 64),Z491⟩,⟨Z1451,Z5110,Z1451,Z1451⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6118,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3451,(R (R (R Z6785 u16 16) u80 80) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R Z718 u80 80),(R Z4600 u102 102),(R Z7769 u104 104),(R Z718 u80 80)⟩,⟨Z1712,(R Z5403 u20 20),Z1712,Z1712⟩,⟨(R u49 Z2579 49),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3690,(R Z7083 u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4008 u8 8),(R (R Z7417 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z1111,(R Z4834 u8 8),Z1111,Z1111⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z5623 u102 102) u126 126),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2847,(R Z6478 u88 88),Z2847,Z2847⟩⟩,⟨⟨Z285,(R Z4155 u102 102),(R (R (R Z7487 u16 16) u64 64) u80 80),Z285⟩,⟨Z1322,Z4985,Z1322,Z1322⟩,⟨Z2242,Z6008,Z2242,Z2242⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z6616 u104 104),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u15 Z517 15),Z4426,(R (R Z7663 u88 88) u104 104),(R u15 Z517 15)⟩,⟨(R u93 Z1493 93),Z5151,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6162,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3496,(R (R Z6828 u64 64) u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4687 u126 126),(R Z7813 u104 104),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z1796 103),(R Z5434 u102 102),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2617 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3759,Z7158,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3821,(R (R Z7271 u64 64) u104 104),(R u65 Z21 65)⟩,⟨Z933,(R (R Z4749 u8 8) u126 126),Z933,Z933⟩,⟨Z1830,Z5495,Z1830,Z1830⟩,⟨(R u113 Z2708 113),Z6384,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z172,(R Z4058 u20 20),(R (R Z7439 u16 16) u80 80),Z172⟩,⟨Z1152,(R Z4894 u8 8),Z1152,Z1152⟩,⟨(R u109 Z2128 109),(R Z5745 u126 126),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u49 Z2902 49),Z6528,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z4277 u20 20) u102 102),Z7515,(R Z347 u79 79)⟩,⟨(R u91 Z1391 91),Z5043,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2286,Z6052,Z2286,Z2286⟩,⟨Z3327,Z6662,Z3327,Z3327⟩⟩,⟨⟨Z579,Z4516,Z7702,Z579⟩,⟨(R u93 Z1529 93),(R Z5323 u20 20),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2519 113),Z6210,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3560,(R Z6877 u64 64),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,Z7314,(R u1 Z38 1)⟩,⟨Z1019,(R (R Z4789 u8 8) u20 20),Z1019,Z1019⟩,⟨Z1859,(R Z5540 u126 126),Z1859,Z1859⟩,⟨Z2755,(R Z6420 u104 104),Z2755,Z2755⟩⟩,⟨⟨Z188,(R Z4086 u102 102),(R (R Z7456 u16 16) u80 80),Z188⟩,⟨Z1200,(R Z4939 u20 20),Z1200,Z1200⟩,⟨(R u106 Z2186 106),(R Z5855 u126 126),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R (R Z2994 u124 124) u126 126),Z6560,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z447 65),Z4318,(R Z7572 u88 88),(R u65 Z447 65)⟩,⟨Z1413,Z5091,Z1413,Z1413⟩,⟨(R u109 Z2325 109),Z6086,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3384,Z6743,Z3384,Z3384⟩⟩,⟨⟨Z615,(R Z4555 u102 102),(R Z7740 u64 64),Z615⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5368 u20 20),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),(R Z6262 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3635,(R Z7045 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3976 u8 8),(R (R Z7404 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u93 Z1070 93),(R Z4815 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1940,Z5602,Z1940,Z1940⟩,⟨Z2817,(R Z6454 u88 88),Z2817,Z2817⟩⟩,⟨⟨Z256,(R Z4126 u20 20),(R (R (R Z7473 u16 16) u64 64) u80 80),Z256⟩,⟨(R u93 Z1286 93),(R Z4964 u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2224,(R Z5982 u88 88),Z2224,Z2224⟩,⟨(R u60 Z3067 60),Z6592,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z497,(R Z4364 u126 126),(R (R Z7642 u64 64) u88 88),Z497⟩,⟨(R u29 Z1470 29),(R Z5118 u102 102),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2435,Z6132,Z2435,Z2435⟩,⟨Z3456,(R (R Z6790 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨Z722,(R Z4605 u102 102),(R (R Z7775 u64 64) u104 104),Z722⟩,⟨Z1735,(R (R Z5410 u20 20) u126 126),Z1735,Z1735⟩,⟨(R u49 Z2589 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3697,Z7089,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4014 u8 8) u102 102),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z118 65)⟩,⟨Z1119,(R Z4853 u8 8),Z1119,Z1119⟩,⟨Z2042,Z5643,Z2042,Z2042⟩,⟨Z2856,(R Z6488 u88 88),Z2856,Z2856⟩⟩,⟨⟨(R Z295 u102 102),Z4168,Z7491,(R Z295 u102 102)⟩,⟨Z1329,Z5002,Z1329,Z1329⟩,⟨(R u60 Z2250 60),Z6016,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R Z6624 u104 104),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63)⟩⟩,⟨⟨(R Z536 u27 27),Z4432,(R (R Z7672 u64 64) u88 88),(R Z536 u27 27)⟩,⟨(R u93 Z1497 93),(R Z5159 u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2493 49),(R (R Z6174 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3503,Z6841,Z3503,Z3503⟩⟩,⟨⟨Z901,(R Z4702 u126 126),Z7833,Z901⟩,⟨(R u103 Z1808 103),(R Z5441 u126 126),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2651 u20 20),(R (R (R Z6348 u16 16) u64 64) u80 80),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3764,(R (R (R Z7194 u16 16) u80 80) u104 104),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R (R Z7293 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R (R Z958 u20 20) u27 27),(R Z4755 u8 8),(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨Z1834,(R Z5504 u126 126),Z1834,Z1834⟩,⟨Z2731,Z6392,Z2731,Z2731⟩⟩,⟨⟨Z176,Z4063,(R (R Z7444 u16 16) u80 80),Z176⟩,⟨Z1164,Z4906,Z1164,Z1164⟩,⟨(R u106 Z2171 106),(R Z5757 u102 102),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u113 Z2933 113),Z6536,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4291 u20 20),Z7524,(R (R Z402 u88 88) u104 104)⟩,⟨(R u91 Z1396 91),(R Z5052 u126 126),(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u109 Z2313 109),Z6060,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3335,Z6674,Z3335,Z3335⟩⟩,⟨⟨(R Z591 u16 16),Z4531,(R Z7709 u104 104),(R Z591 u16 16)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R (R Z5331 u20 20) u102 102),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u49 Z2524 49),Z6224,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3589,(R (R Z6936 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R (R Z7342 u64 64) u88 88),(R u1 Z42 1)⟩,⟨Z1029,(R (R Z4795 u8 8) u20 20),Z1029,Z1029⟩,⟨(R Z1866 u104 104),(R Z5549 u126 126),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z2781 u102 102) u126 126),Z6428,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z192,Z4099,(R (R (R Z7460 u16 16) u64 64) u80 80),Z192⟩,⟨Z1216,(R Z4946 u20 20),Z1216,Z1216⟩,⟨Z2197,Z5956,Z2197,Z2197⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z6568 u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z465,Z4329,(R Z7587 u64 64),Z465⟩,⟨(R u60 Z1432 60),Z5097,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2331 45),Z6094,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3415,Z6766,Z3415,Z3415⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4569,(R Z7744 u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5376 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2556 113),Z6278,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3644,(R (R Z7071 u16 16) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3988 u8 8) u20 20),(R (R Z7408 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u93 Z1083 93),(R Z4821 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2015 103),(R Z5608 u102 102),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2829 103),(R (R Z6462 u88 88) u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z267,Z4138,(R (R (R Z7478 u16 16) u64 64) u80 80),Z267⟩,⟨(R u93 Z1299 93),(R Z4970 u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2232,Z5990,Z2232,Z2232⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z6600 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u106 Z501 106),Z4384,(R Z7648 u88 88),(R u106 Z501 106)⟩,⟨(R u93 Z1485 93),(R Z5125 u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6142,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3463,Z6809,Z3463,Z3463⟩⟩,⟨⟨(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),(R (R Z4615 u102 102) u126 126),(R Z7799 u104 104),(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47)⟩,⟨(R u106 Z1753 106),Z5421,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2603 113),(R (R Z6322 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3722,(R Z7106 u64 64),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4029 u8 8),(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),(R u65 Z128 65)⟩,⟨Z1139,(R (R Z4859 u8 8) u102 102),Z1139,Z1139⟩,⟨(R (R Z2053 u8 8) u39 39),Z5711,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R Z2864 u64 64),Z6496,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z299 u102 102),Z4174,(R Z7500 u64 64),(R Z299 u102 102)⟩,⟨Z1346,Z5008,Z1346,Z1346⟩,⟨Z2260,Z6024,Z2260,Z2260⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),Z6632,(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z547,Z4445,(R (R Z7677 u64 64) u88 88),Z547⟩,⟨(R u29 Z1501 29),Z5178,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2507 113),Z6182,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3527,Z6849,Z3527,Z3527⟩⟩,⟨⟨(R Z907 u20 20),(R Z4716 u126 126),(R Z7842 u64 64),(R Z907 u20 20)⟩,⟨Z1818,Z5459,Z1818,Z1818⟩,⟨Z2667,(R Z6356 u88 88),Z2667,Z2667⟩,⟨Z3773,(R (R Z7199 u16 16) u80 80),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3799,(R (R Z7230 u88 88) u104 104),(R u1 Z4 1)⟩,⟨Z923,(R Z4738 u8 8),Z923,Z923⟩,⟨Z1823,Z5469,Z1823,Z1823⟩,⟨Z2677,Z6366,Z2677,Z2677⟩⟩,⟨⟨Z150,(R Z4034 u8 8),(R (R (R Z7432 u16 16) u80 80) u88 88),Z150⟩,⟨(R Z1144 u88 88),(R (R Z4870 u8 8) u102 102),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z2096 45),(R Z5720 u102 102),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6506,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z329,(R Z4256 u20 20),(R Z7507 u88 88),Z329⟩,⟨Z1354,Z5017,Z1354,Z1354⟩,⟨(R u106 Z2272 106),Z6036,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3318,Z6646,Z3318,Z3318⟩⟩,⟨⟨Z565,Z4451,(R (R Z7686 u64 64) u88 88),Z565⟩,⟨(R u29 Z1506 29),(R Z5188 u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2512 113),Z6194,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3545,(R Z6859 u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3859,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z30 65)⟩,⟨(R u91 Z970 91),(R Z4763 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1846,Z5516,Z1846,Z1846⟩,⟨Z2748,(R Z6404 u88 88),Z2748,Z2748⟩⟩,⟨⟨Z181,Z4072,(R (R Z7449 u16 16) u80 80),Z181⟩,⟨Z1192,(R Z4912 u102 102),Z1192,Z1192⟩,⟨(R u106 Z2177 106),(R Z5802 u102 102),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2953,Z6546,Z2953,Z2953⟩⟩,⟨⟨(R u1 Z414 1),(R Z4296 u20 20),Z7537,(R u1 Z414 1)⟩,⟨(R u91 Z1406 91),(R (R Z5079 u20 20) u102 102),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u109 Z2318 109),(R Z6070 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3353,Z6694,Z3353,Z3353⟩⟩,⟨⟨Z605,Z4540,(R Z7731 u64 64),Z605⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z5343 u20 20) u102 102),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2529 49),Z6238,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3615,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,(R (R Z7376 u64 64) u104 104),(R u65 Z63 65)⟩,⟨(R Z1037 u88 88),(R Z4803 u8 8),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1894 u39 39),Z5572,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R Z2786 u102 102) u126 126),Z6438,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z221 65),Z4105,(R (R (R Z7465 u16 16) u80 80) u104 104),(R u65 Z221 65)⟩,⟨(R (R Z1226 u8 8) u20 20),Z4953,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R Z2210 u47 47),Z5968,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u60 Z3054 60),Z6578,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z486,(R Z4336 u102 102),(R Z7607 u104 104),Z486⟩,⟨(R u91 Z1445 91),Z5105,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u45 Z2339 45),(R (R Z6112 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3427,(R (R Z6782 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4576,Z7749,(R (R Z695 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5385 u20 20) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2576 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3668,(R (R Z7078 u16 16) u80 80),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3998 u8 8),(R (R Z7413 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z1105,(R (R Z4829 u8 8) u102 102),Z1105,Z1105⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z5619 u102 102),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2843,(R Z6472 u88 88),Z2843,Z2843⟩⟩,⟨⟨Z276,Z4151,(R (R Z7484 u16 16) u80 80),Z276⟩,⟨Z1316,Z4980,Z1316,Z1316⟩,⟨Z2239,Z6002,Z2239,Z2239⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z6610 u104 104),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z506,Z4406,(R (R Z7660 u88 88) u104 104),Z506⟩,⟨(R u93 Z1490 93),Z5144,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6156,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3491,(R Z6822 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4680,(R Z7809 u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1788 u39 39),(R Z5429 u126 126),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2614 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3741,(R Z7129 u104 104),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3816,(R Z7257 u104 104),(R u1 Z18 1)⟩,⟨Z930,(R Z4745 u8 8),Z930,Z930⟩,⟨Z1827,(R Z5477 u102 102),Z1827,Z1827⟩,⟨(R u49 Z2682 49),Z6378,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z165 u20 20),Z4050,(R (R (R Z7436 u16 16) u80 80) u104 104),(R Z165 u20 20)⟩,⟨Z1148,(R Z4889 u8 8),Z1148,Z1148⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5739,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2893,Z6520,Z2893,Z2893⟩⟩,⟨⟨(R u103 Z336 103),(R Z4263 u20 20),(R (R Z7511 u64 64) u88 88),(R u103 Z336 103)⟩,⟨Z1358,(R Z5025 u102 102),Z1358,Z1358⟩,⟨(R u106 Z2279 106),Z6046,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3323,Z6656,Z3323,Z3323⟩⟩,⟨⟨Z573,(R Z4463 u126 126),Z7693,Z573⟩,⟨(R u29 Z1510 29),(R (R Z5318 u20 20) u102 102),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2516 113),(R Z6202 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3553,Z6869,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z35,Z3868,Z7310,Z35⟩,⟨Z985,(R (R Z4785 u8 8) u20 20),Z985,Z985⟩,⟨Z1853,(R Z5533 u102 102),Z1853,Z1853⟩,⟨Z2752,Z6414,Z2752,Z2752⟩⟩,⟨⟨Z185,Z4083,(R (R (R Z7453 u16 16) u80 80) u104 104),Z185⟩,⟨(R Z1197 u88 88),(R Z4919 u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u106 Z2183 106),(R (R Z5809 u102 102) u126 126),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2964,Z6554,Z2964,Z2964⟩⟩,⟨⟨(R u65 Z440 65),Z4314,Z7553,(R u65 Z440 65)⟩,⟨(R u91 Z1410 91),(R (R Z5086 u20 20) u126 126),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u109 Z2322 109),Z6080,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3373,(R Z6708 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R Z612 u80 80),(R Z4548 u126 126),Z7735,(R Z612 u80 80)⟩,⟨Z1645,(R Z5363 u20 20),Z1645,Z1645⟩,⟨(R u113 Z2549 113),Z6254,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3620,(R Z6979 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3934,(R (R Z7401 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z1042,(R Z4809 u8 8),Z1042,Z1042⟩,⟨Z1935,(R Z5579 u126 126),Z1935,Z1935⟩,⟨(R u63 Z2805 63),(R Z6446 u64 64),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z244,(R Z4114 u126 126),(R (R Z7469 u16 16) u80 80),Z244⟩,⟨(R u29 Z1261 29),Z4960,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2217,Z5976,Z2217,Z2217⟩,⟨(R u60 Z3061 60),Z6586,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u106 Z492 106),Z4356,(R Z7633 u88 88),(R u106 Z492 106)⟩,⟨Z1453,Z5111,Z1453,Z1453⟩,⟨(R u109 Z2409 109),(R Z6122 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3452,(R (R Z6787 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R Z719 u80 80),(R Z4602 u102 102),(R Z7771 u104 104),(R Z719 u80 80)⟩,⟨Z1725,(R Z5404 u20 20),Z1725,Z1725⟩,⟨(R u49 Z2586 49),(R (R Z6308 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3691,Z7084,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4009 u8 8),(R (R Z7418 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1114,(R (R Z4836 u8 8) u126 126),Z1114,Z1114⟩,⟨(R (R u103 Z2028 103) u104 104),Z5638,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2850,(R Z6480 u88 88),Z2850,Z2850⟩⟩,⟨⟨Z287,(R Z4156 u102 102),(R (R (R Z7488 u16 16) u64 64) u80 80),Z287⟩,⟨Z1323,Z4986,Z1323,Z1323⟩,⟨Z2247,Z6010,Z2247,Z2247⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z6618 u104 104),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u15 Z519 15),Z4428,(R (R Z7664 u88 88) u104 104),(R u15 Z519 15)⟩,⟨(R u93 Z1494 93),Z5152,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6164,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3498,(R Z6831 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4688 u126 126),(R (R Z7816 u64 64) u104 104),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z1797 103),Z5437,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2628,(R (R Z6342 u16 16) u80 80),Z2628,Z2628⟩,⟨Z3760,(R (R Z7188 u16 16) u80 80),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,Z7278,(R u65 Z22 65)⟩,⟨Z934,(R (R Z4752 u8 8) u20 20),Z934,Z934⟩,⟨Z1831,(R Z5497 u126 126),Z1831,Z1831⟩,⟨(R u113 Z2713 113),Z6386,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z173,(R Z4060 u20 20),(R (R Z7440 u16 16) u80 80),Z173⟩,⟨Z1154,(R (R Z4896 u8 8) u126 126),Z1154,Z1154⟩,⟨(R u106 Z2164 106),(R Z5748 u126 126),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u49 Z2908 49),(R Z6530 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z380,(R (R Z4278 u20 20) u102 102),Z7516,Z380⟩,⟨(R u91 Z1392 91),(R Z5045 u126 126),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2293 u124 124),(R Z6054 u88 88),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3328,Z6664,Z3328,Z3328⟩⟩,⟨⟨Z580,(R Z4517 u102 102),(R Z7706 u104 104),Z580⟩,⟨(R u93 Z1531 93),(R (R Z5325 u20 20) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2521 113),Z6212,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3561,Z6918,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,Z7316,(R u1 Z39 1)⟩,⟨Z1023,(R (R (R Z4790 u8 8) u20 20) u102 102),Z1023,Z1023⟩,⟨Z1860,(R Z5542 u102 102),Z1860,Z1860⟩,⟨Z2757,Z6422,Z2757,Z2757⟩⟩,⟨⟨Z189,(R Z4087 u102 102),(R (R Z7457 u16 16) u80 80),Z189⟩,⟨Z1203,(R Z4941 u20 20),Z1203,Z1203⟩,⟨(R u106 Z2187 106),(R Z5858 u126 126),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2999,Z6562,Z2999,Z2999⟩⟩,⟨⟨Z455,Z4319,(R (R Z7577 u64 64) u88 88),Z455⟩,⟨Z1425,Z5092,Z1425,Z1425⟩,⟨(R u109 Z2326 109),Z6088,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3385,(R (R Z6749 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R Z616 u80 80),(R Z4556 u102 102),(R Z7741 u104 104),(R Z616 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5369 u20 20),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),(R Z6264 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3639,(R (R Z7068 u16 16) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3978 u8 8),(R (R Z7405 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u93 Z1076 93),(R Z4816 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1941,Z5603,Z1941,Z1941⟩,⟨(R u103 Z2819 103),(R Z6456 u88 88),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z264,Z4130,(R (R Z7474 u16 16) u80 80),Z264⟩,⟨(R u93 Z1287 93),Z4966,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2225,(R Z5984 u88 88),Z2225,Z2225⟩,⟨(R u60 Z3068 60),Z6594,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u106 Z498 106),Z4370,(R (R Z7644 u88 88) u104 104),(R u106 Z498 106)⟩,⟨(R u29 Z1477 29),Z5121,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2456 u47 47) u64 64),Z6134,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3458,(R (R Z6791 u16 16) u80 80),Z3458,Z3458⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R Z4608 u102 102),(R Z7781 u64 64),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R Z1736 u42 42),(R (R Z5413 u20 20) u126 126),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2590 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3706,Z7092,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4016 u8 8) u102 102),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u65 Z125 65)⟩,⟨Z1120,(R Z4854 u8 8),Z1120,Z1120⟩,⟨Z2044,(R Z5645 u126 126),Z2044,Z2044⟩,⟨Z2859,(R (R Z6490 u64 64) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R Z296 u102 102),Z4170,Z7492,(R Z296 u102 102)⟩,⟨Z1335,(R Z5003 u102 102),Z1335,Z1335⟩,⟨Z2251,Z6018,Z2251,Z2251⟩,⟨Z3310,(R (R Z6626 u64 64) u104 104),Z3310,Z3310⟩⟩,⟨⟨(R u91 Z541 91),(R Z4433 u102 102),(R Z7673 u88 88),(R u91 Z541 91)⟩,⟨(R u93 Z1498 93),(R Z5160 u102 102),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2494 49),(R (R Z6176 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3505,Z6843,Z3505,Z3505⟩⟩,⟨⟨(R Z904 u20 20),(R Z4703 u126 126),Z7834,(R Z904 u20 20)⟩,⟨(R u103 Z1809 103),Z5454,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2660,Z6350,Z2660,Z2660⟩,⟨Z3765,(R (R Z7196 u16 16) u80 80),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R (R Z7298 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z959 u20 20),(R Z4757 u8 8),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1835,Z5510,Z1835,Z1835⟩,⟨Z2734,Z6394,Z2734,Z2734⟩⟩,⟨⟨Z177,Z4065,(R (R (R Z7445 u16 16) u80 80) u104 104),Z177⟩,⟨Z1167,Z4907,Z1167,Z1167⟩,⟨(R u106 Z2173 106),(R (R Z5759 u102 102) u126 126),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2942,(R Z6538 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4292 u20 20),Z7529,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1400 91),(R Z5073 u20 20),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u109 Z2314 109),Z6062,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3337,Z6676,Z3337,Z3337⟩⟩,⟨⟨Z593,Z4534,(R (R Z7711 u64 64) u104 104),Z593⟩,⟨(R u93 Z1581 93),(R Z5335 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2525 49),Z6228,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3591,(R (R (R Z6938 u16 16) u80 80) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,Z7343,(R u1 Z43 1)⟩,⟨Z1030,(R (R (R Z4797 u8 8) u20 20) u126 126),Z1030,Z1030⟩,⟨(R Z1867 u104 104),(R Z5553 u102 102),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2782 u126 126),Z6430,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z193,Z4100,(R (R (R Z7461 u16 16) u80 80) u104 104),Z193⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z4947 u20 20),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2198,Z5958,Z2198,Z2198⟩,⟨(R u63 Z3016 63),(R Z6570 u104 104),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z470,Z4330,(R Z7589 u104 104),Z470⟩,⟨(R u91 Z1440 91),Z5098,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u45 Z2332 45),Z6096,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3417,Z6770,Z3417,Z3417⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4571,(R Z7745 u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5377 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2557 113),Z6284,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3645,(R (R Z7072 u16 16) u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3990 u8 8),(R (R Z7409 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z1091,(R Z4822 u8 8),Z1091,Z1091⟩,⟨(R u103 Z2016 103),Z5611,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2832 103),(R (R Z6464 u88 88) u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z268 u8 8),Z4145,(R (R Z7480 u16 16) u80 80),(R Z268 u8 8)⟩,⟨Z1307,Z4973,Z1307,Z1307⟩,⟨Z2235,Z5992,Z2235,Z2235⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6602 u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z502,(R Z4386 u102 102),(R (R Z7651 u64 64) u88 88),Z502⟩,⟨(R u93 Z1486 93),Z5138,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6144,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3465,(R Z6810 u104 104),Z3465,Z3465⟩⟩,⟨⟨Z830,(R (R Z4616 u102 102) u126 126),(R (R Z7802 u64 64) u104 104),Z830⟩,⟨(R Z1761 u102 102),(R Z5422 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2604 113),(R (R Z6324 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3733,(R (R Z7110 u88 88) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4030 u8 8),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u65 Z129 65)⟩,⟨Z1140,(R Z4862 u8 8),Z1140,Z1140⟩,⟨(R (R Z2054 u8 8) u39 39),Z5712,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2867,Z6498,Z2867,Z2867⟩⟩,⟨⟨Z300,Z4176,(R Z7501 u88 88),Z300⟩,⟨Z1347,(R Z5010 u126 126),Z1347,Z1347⟩,⟨(R u60 Z2261 60),(R Z6026 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R Z3314 u126 126) u127 127),Z6636,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R u91 Z548 91),Z4446,(R Z7678 u88 88),(R u91 Z548 91)⟩,⟨(R u29 Z1502 29),Z5179,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2508 113),Z6184,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3528,Z6851,Z3528,Z3528⟩⟩,⟨⟨Z908,(R Z4733 u8 8),(R Z7851 u64 64),Z908⟩,⟨Z1819,Z5460,Z1819,Z1819⟩,⟨Z2670,Z6358,Z2670,Z2670⟩,⟨Z3774,(R (R Z7200 u16 16) u80 80),Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3800,(R Z7232 u88 88),(R u1 Z8 1)⟩,⟨Z925,(R Z4740 u8 8),Z925,Z925⟩,⟨Z1824,(R Z5471 u126 126),Z1824,Z1824⟩,⟨(R Z2678 u124 124),Z6368,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),(R Z4036 u8 8),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R (R Z162 u8 8) u20 20)⟩,⟨(R Z1145 u88 88),(R (R Z4871 u8 8) u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2107 u42 42),(R Z5721 u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6508,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4258 u20 20),(R Z7508 u88 88),(R u103 Z330 103)⟩,⟨Z1355,(R Z5019 u126 126),Z1355,Z1355⟩,⟨Z2273,Z6038,Z2273,Z2273⟩,⟨Z3319,Z6648,Z3319,Z3319⟩⟩,⟨⟨Z567,Z4452,(R (R Z7687 u64 64) u88 88),Z567⟩,⟨(R u29 Z1507 29),(R Z5313 u20 20),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2513 113),Z6196,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3546,(R Z6860 u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,Z7307,(R u65 Z31 65)⟩,⟨(R u91 Z979 91),(R Z4764 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1847,Z5517,Z1847,Z1847⟩,⟨Z2749,Z6408,Z2749,Z2749⟩⟩,⟨⟨Z182,Z4077,(R (R Z7450 u16 16) u80 80),Z182⟩,⟨Z1193,Z4915,Z1193,Z1193⟩,⟨(R u106 Z2178 106),(R Z5803 u102 102),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u60 Z2957 60),Z6548,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4298 u20 20),(R Z7538 u64 64),(R u1 Z415 1)⟩,⟨(R u91 Z1407 91),(R Z5082 u20 20),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u109 Z2319 109),(R Z6072 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3357,Z6696,Z3357,Z3357⟩⟩,⟨⟨Z606,(R Z4545 u126 126),(R Z7732 u64 64),Z606⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),(R Z5347 u20 20),(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2530 49),Z6242,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3617,(R Z6951 u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R (R Z7398 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R Z1038 u88 88),(R (R Z4804 u8 8) u102 102),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5573,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2787,Z6440,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z226 65),Z4106,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u65 Z226 65)⟩,⟨(R (R Z1227 u8 8) u20 20),Z4955,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R Z2211 u47 47),(R (R Z5970 u16 16) u80 80),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u60 Z3055 60),Z6580,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z488,Z4347,(R Z7609 u104 104),Z488⟩,⟨(R u91 Z1447 91),(R Z5106 u102 102),(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6114,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3434,(R (R Z6783 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R Z696 u13 13),(R Z4584 u126 126),Z7750,(R Z696 u13 13)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5386 u20 20) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2577 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3675,(R (R Z7080 u16 16) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4000 u8 8),(R (R Z7414 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z1107,(R Z4832 u8 8),Z1107,Z1107⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z5620 u102 102),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2844,(R Z6474 u88 88),Z2844,Z2844⟩⟩,⟨⟨Z281,Z4152,(R (R (R Z7485 u16 16) u64 64) u80 80),Z281⟩,⟨Z1317,Z4981,Z1317,Z1317⟩,⟨Z2240,Z6004,Z2240,Z2240⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z6612 u104 104),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z512,Z4408,(R (R Z7661 u88 88) u104 104),Z512⟩,⟨(R u93 Z1491 93),(R Z5146 u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2484 u80 80),Z6158,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3493,(R Z6824 u88 88),Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4685 u126 126),(R (R Z7811 u64 64) u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1789,Z5432,Z1789,Z1789⟩,⟨(R u113 Z2615 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3756,(R Z7145 u104 104),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3818,(R Z7266 u104 104),(R u65 Z19 65)⟩,⟨Z931,(R Z4746 u8 8),Z931,Z931⟩,⟨Z1828,(R (R Z5479 u102 102) u126 126),Z1828,Z1828⟩,⟨(R u49 Z2693 49),Z6380,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z4051,(R (R Z7437 u16 16) u80 80),(R (R Z166 u8 8) u20 20)⟩,⟨Z1149,(R Z4890 u8 8),Z1149,Z1149⟩,⟨(R u109 Z2121 109),(R Z5741 u126 126),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2895 49),Z6522,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4270 u20 20),Z7512,(R u103 Z342 103)⟩,⟨Z1359,(R (R Z5027 u102 102) u126 126),Z1359,Z1359⟩,⟨(R u106 Z2281 106),Z6048,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3325,Z6658,Z3325,Z3325⟩⟩,⟨⟨Z574,Z4513,(R Z7696 u64 64),Z574⟩,⟨(R u93 Z1527 93),(R Z5321 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2517 113),(R Z6204 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3555,Z6874,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,Z7311,(R u1 Z36 1)⟩,⟨Z1017,(R (R Z4786 u8 8) u20 20),Z1017,Z1017⟩,⟨Z1854,Z5536,Z1854,Z1854⟩,⟨Z2753,Z6416,Z2753,Z2753⟩⟩,⟨⟨Z186,Z4084,(R (R Z7454 u16 16) u80 80),Z186⟩,⟨(R Z1198 u88 88),(R Z4937 u20 20),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u106 Z2184 106),(R (R Z5812 u102 102) u126 126),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u106 Z2982 106),Z6556,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u65 Z441 65),Z4316,(R Z7565 u64 64),(R u65 Z441 65)⟩,⟨(R u91 Z1411 91),Z5088,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u109 Z2323 109),Z6082,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3375,(R Z6712 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R Z613 u80 80),(R Z4553 u102 102),Z7736,(R Z613 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5364 u20 20) u102 102),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2550 113),Z6258,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3632,(R Z7001 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3974 u8 8),(R (R Z7402 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u29 Z1044 29),(R (R Z4811 u8 8) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1936,Z5598,Z1936,Z1936⟩,⟨(R Z2810 u39 39),(R Z6448 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z247,(R Z4115 u126 126),(R (R Z7471 u16 16) u80 80),Z247⟩,⟨(R Z1278 u27 27),Z4961,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2220,Z5978,Z2220,Z2220⟩,⟨(R u60 Z3062 60),Z6588,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4361 u126 126),(R (R Z7635 u88 88) u104 104),(R u106 Z495 106)⟩,⟨Z1456,(R Z5113 u126 126),Z1456,Z1456⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6126,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3454,(R (R Z6788 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨(R Z720 u80 80),(R Z4603 u102 102),(R Z7772 u104 104),(R Z720 u80 80)⟩,⟨(R Z1733 u42 42),(R (R Z5406 u20 20) u126 126),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2587 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3694,Z7085,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4010 u8 8),(R (R Z7419 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1116,(R Z4849 u8 8),Z1116,Z1116⟩,⟨(R u103 Z2029 103),Z5639,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2852,(R Z6482 u88 88),Z2852,Z2852⟩⟩,⟨⟨Z290,Z4166,(R Z7489 u88 88),Z290⟩,⟨Z1325,Z4987,Z1325,Z1325⟩,⟨(R u60 Z2248 60),Z6012,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R Z6620 u104 104),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u15 Z525 15),Z4429,(R (R Z7665 u88 88) u104 104),(R u15 Z525 15)⟩,⟨(R u93 Z1495 93),Z5153,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2490 49),Z6170,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3500,Z6839,Z3500,Z3500⟩⟩,⟨⟨Z883,Z4693,(R (R Z7817 u64 64) u104 104),Z883⟩,⟨(R u103 Z1798 103),Z5438,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u60 Z2633 60),(R (R Z6344 u16 16) u80 80),(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3762,(R (R Z7189 u16 16) u80 80),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3824,(R Z7286 u64 64),(R u65 Z23 65)⟩,⟨Z936,(R Z4753 u8 8),Z936,Z936⟩,⟨Z1832,Z5499,Z1832,Z1832⟩,⟨(R u113 Z2714 113),Z6388,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z174,Z4061,(R (R Z7442 u16 16) u80 80),Z174⟩,⟨Z1155,(R (R Z4899 u8 8) u126 126),Z1155,Z1155⟩,⟨(R u106 Z2165 106),(R Z5755 u102 102),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u113 Z2921 113),(R Z6532 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4280 u20 20) u102 102),Z7520,(R (R Z400 u80 80) u88 88)⟩,⟨(R u91 Z1394 91),Z5047,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u45 Z2298 45),(R Z6056 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3331,Z6668,Z3331,Z3331⟩⟩,⟨⟨Z585,Z4529,(R Z7707 u104 104),Z585⟩,⟨(R u93 Z1532 93),(R Z5327 u20 20),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2522,Z6216,Z2522,Z2522⟩,⟨Z3564,(R (R Z6932 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3877,Z7323,(R u1 Z40 1)⟩,⟨Z1024,(R (R Z4793 u8 8) u20 20),Z1024,Z1024⟩,⟨Z1864,Z5545,Z1864,Z1864⟩,⟨Z2764,Z6424,Z2764,Z2764⟩⟩,⟨⟨Z190,(R Z4088 u102 102),(R (R Z7458 u16 16) u80 80),Z190⟩,⟨Z1205,(R Z4942 u20 20),Z1205,Z1205⟩,⟨(R u106 Z2188 106),(R Z5864 u126 126),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6564,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z459,Z4320,Z7578,Z459⟩,⟨(R u60 Z1426 60),(R Z5093 u102 102),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2328 109),Z6090,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3412,(R Z6756 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R Z617 u80 80),Z4567,(R Z7742 u104 104),(R Z617 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5371 u20 20) u126 126),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2554 113),Z6266,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3641,(R (R Z7069 u16 16) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,(R Z3980 u8 8),(R (R Z7406 u16 16) u80 80),Z88⟩,⟨(R u93 Z1077 93),(R (R Z4817 u8 8) u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1943,Z5604,Z1943,Z1943⟩,⟨Z2820,(R Z6458 u88 88),Z2820,Z2820⟩⟩,⟨⟨Z265,Z4134,(R (R Z7476 u16 16) u80 80),Z265⟩,⟨(R u93 (R u91 Z1292 91) 93),Z4968,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2229,Z5986,Z2229,Z2229⟩,⟨(R u60 Z3072 60),Z6596,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z499,Z4377,(R Z7645 u88 88),Z499⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),Z5122,(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z6138 u104 104),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3460,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3460,Z3460⟩⟩,⟨⟨(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47),(R (R Z4613 u102 102) u126 126),(R Z7797 u104 104),(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47)⟩,⟨(R Z1737 u42 42),Z5418,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2591 49),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3716,Z7093,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4025 u8 8),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u65 Z126 65)⟩,⟨Z1128,(R Z4855 u8 8),Z1128,Z1128⟩,⟨Z2047,(R Z5648 u126 126),Z2047,Z2047⟩,⟨(R Z2861 u64 64),(R (R Z6492 u64 64) u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z297 u102 102),Z4171,Z7495,(R Z297 u102 102)⟩,⟨Z1344,Z5006,Z1344,Z1344⟩,⟨(R u60 Z2252 60),Z6020,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R Z6628 u64 64) u104 104),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z542,(R Z4434 u102 102),(R Z7674 u88 88),Z542⟩,⟨(R u93 Z1499 93),(R Z5161 u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2505 49),Z6178,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3506,Z6845,Z3506,Z3506⟩⟩,⟨⟨(R Z905 u20 20),(R Z4704 u126 126),(R Z7839 u64 64),(R Z905 u20 20)⟩,⟨(R u103 Z1810 103),(R Z5455 u102 102),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2661,Z6352,Z2661,Z2661⟩,⟨Z3767,(R (R Z7197 u16 16) u80 80),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R (R (R Z7299 u16 16) u80 80) u104 104),(R u65 Z27 65)⟩,⟨(R (R Z960 u20 20) u27 27),(R Z4758 u8 8),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1836,Z5511,Z1836,Z1836⟩,⟨Z2736,Z6396,Z2736,Z2736⟩⟩,⟨⟨Z178,Z4066,(R (R Z7446 u16 16) u80 80),Z178⟩,⟨(R Z1170 u31 31),Z4908,(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨(R u106 Z2174 106),(R Z5777 u126 126),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2946,(R Z6540 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4293 u20 20),Z7532,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1401 91),(R Z5075 u20 20),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u109 Z2315 109),Z6064,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3339,Z6680,Z3339,Z3339⟩⟩,⟨⟨Z599,Z4535,(R Z7722 u64 64),Z599⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z5336 u20 20),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u49 Z2526 49),(R Z6230 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3595,(R (R Z6941 u16 16) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R Z7354 u104 104),(R u1 Z44 1)⟩,⟨Z1031,(R Z4799 u8 8),Z1031,Z1031⟩,⟨(R Z1869 u104 104),(R Z5554 u102 102),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2783 u102 102),Z6432,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z194,Z4101,(R (R (R Z7462 u16 16) u80 80) u104 104),Z194⟩,⟨(R Z1223 u20 20),(R Z4948 u20 20),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2199,Z5962,Z2199,Z2199⟩,⟨(R u91 Z3041 91),(R Z6572 u104 104),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨Z471,Z4331,Z7590,Z471⟩,⟨(R u91 Z1441 91),(R Z5100 u126 126),(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u45 Z2333 45),(R Z6098 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3418,(R (R Z6779 u16 16) u80 80),Z3418,Z3418⟩⟩,⟨⟨Z671,Z4572,(R Z7746 u104 104),Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5378 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2558 113),Z6286,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3647,(R (R (R Z7074 u16 16) u80 80) u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3991 u8 8),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z92 1)⟩,⟨Z1095,(R (R Z4824 u8 8) u126 126),Z1095,Z1095⟩,⟨(R u103 Z2019 103),Z5612,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2835 u127 127),(R Z6466 u88 88),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z269 u8 8),Z4146,(R (R Z7481 u16 16) u80 80),(R Z269 u8 8)⟩,⟨Z1310,Z4974,Z1310,Z1310⟩,⟨Z2236,Z5996,Z2236,Z2236⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6604 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4388 u102 102),(R (R Z7652 u88 88) u104 104),(R u106 Z503 106)⟩,⟨(R u93 Z1487 93),(R Z5139 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2467,Z6146,Z2467,Z2467⟩,⟨Z3467,Z6813,Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4675,(R Z7803 u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1765,Z5425,Z1765,Z1765⟩,⟨(R u113 Z2605 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3735,(R (R Z7117 u64 64) u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4031 u8 8),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u65 Z130 65)⟩,⟨Z1141,(R Z4863 u8 8),Z1141,Z1141⟩,⟨(R (R Z2055 u8 8) u39 39),Z5713,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2868,Z6500,Z2868,Z2868⟩⟩,⟨⟨(R u15 Z314 15),(R Z4182 u126 126),(R Z7502 u88 88),(R u15 Z314 15)⟩,⟨Z1348,(R Z5012 u102 102),Z1348,Z1348⟩,⟨(R u60 Z2262 60),(R Z6028 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R Z3315 u124 124) u127 127),Z6638,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u91 Z554 91),Z4447,(R (R Z7681 u64 64) u88 88),(R u91 Z554 91)⟩,⟨(R u29 Z1503 29),(R Z5181 u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2509 113),(R Z6188 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3531,Z6853,Z3531,Z3531⟩⟩,⟨⟨Z920,(R (R Z4735 u8 8) u20 20),(R Z7852 u64 64),Z920⟩,⟨Z1820,(R Z5462 u126 126),Z1820,Z1820⟩,⟨Z2673,Z6360,Z2673,Z2673⟩,⟨Z3793,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3811,(R (R Z7237 u64 64) u88 88),(R u1 Z9 1)⟩,⟨Z926,(R Z4741 u8 8),Z926,Z926⟩,⟨Z1825,(R Z5475 u102 102),Z1825,Z1825⟩,⟨(R Z2679 u124 124),Z6374,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z163 u8 8),(R (R Z4042 u8 8) u126 126),(R (R Z7434 u16 16) u80 80),(R Z163 u8 8)⟩,⟨Z1146,(R (R Z4872 u8 8) u102 102),Z1146,Z1146⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z5723 u102 102) u126 126),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R (R Z2891 u88 88) u104 104),Z6516,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z332,(R Z4261 u20 20),(R Z7509 u88 88),Z332⟩,⟨Z1356,(R Z5023 u102 102),Z1356,Z1356⟩,⟨Z2275,(R (R Z6042 u16 16) u80 80),Z2275,Z2275⟩,⟨Z3320,(R Z6650 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z568,Z4454,(R Z7689 u104 104),Z568⟩,⟨(R u29 Z1508 29),(R Z5314 u20 20),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2514 113),Z6198,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3547,(R (R Z6862 u64 64) u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R Z7308 u88 88),(R u65 Z32 65)⟩,⟨(R u91 Z980 91),(R (R Z4766 u8 8) u126 126),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1848,(R Z5519 u126 126),Z1848,Z1848⟩,⟨Z2750,Z6410,Z2750,Z2750⟩⟩,⟨⟨Z183,Z4078,(R (R Z7451 u16 16) u80 80),Z183⟩,⟨(R Z1195 u88 88),Z4916,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u106 Z2180 106),(R (R Z5805 u102 102) u126 126),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u60 Z2959 60),Z6550,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4306 u20 20) u126 126),Z7546,(R u1 Z420 1)⟩,⟨(R u91 Z1408 91),(R Z5083 u20 20),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u109 Z2320 109),Z6074,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3359,(R Z6698 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z607,(R Z4546 u126 126),(R Z7733 u104 104),Z607⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),(R Z5348 u20 20),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2531 49),(R Z6246 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3618,Z6956,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u65 Z65 65)⟩,⟨(R Z1040 u88 88),(R Z4807 u8 8),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5575 u126 126),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u63 Z2796 63),Z6442,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4108,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u65 Z227 65)⟩,⟨Z1254,Z4956,Z1254,Z1254⟩,⟨(R Z2212 u47 47),(R (R Z5972 u16 16) u80 80),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u60 Z3056 60),Z6582,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u106 Z489 106),Z4354,Z7618,(R u106 Z489 106)⟩,⟨Z1450,Z5109,Z1450,Z1450⟩,⟨(R u109 Z2359 109),Z6116,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3437,(R (R Z6784 u16 16) u80 80),Z3437,Z3437⟩⟩,⟨⟨Z714,(R Z4599 u102 102),(R Z7753 u64 64),Z714⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5388 u20 20) u102 102) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2578 49),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3689,Z7082,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4006 u8 8),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u1 Z103 1)⟩,⟨Z1108,(R Z4833 u8 8),Z1108,Z1108⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z5621 u102 102),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2846,(R Z6476 u88 88),Z2846,Z2846⟩⟩,⟨⟨Z284,(R Z4154 u102 102),(R (R Z7486 u16 16) u80 80),Z284⟩,⟨Z1321,(R Z4982 u102 102),Z1321,Z1321⟩,⟨Z2241,Z6006,Z2241,Z2241⟩,⟨(R Z3183 u61 61),(R Z6614 u104 104),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4414 u126 126),(R (R Z7662 u88 88) u104 104),(R u15 Z513 15)⟩,⟨(R u93 Z1492 93),(R Z5148 u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6160,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3495,(R Z6825 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4686 u126 126),(R Z7812 u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1791 u39 39),Z5433,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2616 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3758,(R Z7147 u104 104),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3820,(R Z7267 u104 104),(R u65 Z20 65)⟩,⟨Z932,(R Z4747 u8 8),Z932,Z932⟩,⟨Z1829,Z5494,Z1829,Z1829⟩,⟨(R u49 Z2694 49),Z6382,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z4052,(R (R Z7438 u16 16) u80 80),(R (R Z167 u8 8) u20 20)⟩,⟨Z1151,(R (R Z4892 u8 8) u126 126),Z1151,Z1151⟩,⟨(R u109 Z2122 109),Z5743,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2901 49),Z6524,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4276 u20 20),Z7513,(R u103 Z345 103)⟩,⟨(R u91 Z1388 91),Z5042,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u106 Z2283 106),Z6050,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3326,Z6660,Z3326,Z3326⟩⟩,⟨⟨Z575,Z4515,(R Z7697 u104 104),Z575⟩,⟨(R u93 Z1528 93),(R Z5322 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2518 113),Z6206,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3559,Z6875,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,Z7313,(R u1 Z37 1)⟩,⟨Z1018,(R (R Z4788 u8 8) u20 20),Z1018,Z1018⟩,⟨Z1858,Z5537,Z1858,Z1858⟩,⟨Z2754,(R Z6418 u104 104),Z2754,Z2754⟩⟩,⟨⟨Z187,(R Z4085 u102 102),(R (R Z7455 u16 16) u80 80),Z187⟩,⟨(R Z1199 u88 88),(R Z4938 u20 20),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u106 Z2185 106),Z5853,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u106 Z2992 106),Z6558,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u65 Z446 65),Z4317,(R (R Z7570 u88 88) u104 104),(R u65 Z446 65)⟩,⟨(R u91 Z1412 91),Z5089,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u109 Z2324 109),Z6084,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3382,(R Z6723 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R Z614 u80 80),(R Z4554 u102 102),Z7738,(R Z614 u80 80)⟩,⟨(R Z1654 u88 88),(R Z5367 u20 20),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2551 113),Z6260,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3633,(R Z7011 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3975 u8 8),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u65 Z69 65)⟩,⟨Z1065,(R Z4813 u8 8),Z1065,Z1065⟩,⟨Z1937,(R Z5599 u102 102),Z1937,Z1937⟩,⟨(R u103 Z2816 103),(R Z6452 u88 88),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z255,(R Z4116 u126 126),(R (R Z7472 u16 16) u80 80),Z255⟩,⟨(R u93 (R u91 Z1281 91) 93),Z4962,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2223,Z5980,Z2223,Z2223⟩,⟨(R u60 Z3066 60),Z6590,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z496,(R Z4362 u126 126),(R Z7638 u88 88),Z496⟩,⟨(R Z1465 u124 124),Z5117,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6130,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3455,(R (R Z6789 u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨(R Z721 u80 80),(R Z4604 u102 102),(R Z7773 u104 104),(R Z721 u80 80)⟩,⟨(R Z1734 u42 42),(R Z5408 u20 20),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2588 49),(R (R Z6312 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3696,Z7086,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4012 u8 8),(R (R Z7421 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1117,(R (R Z4850 u8 8) u102 102),Z1117,Z1117⟩,⟨Z2041,(R Z5641 u126 126),Z2041,Z2041⟩,⟨Z2853,(R Z6484 u88 88),Z2853,Z2853⟩⟩,⟨⟨Z294,Z4167,Z7490,Z294⟩,⟨Z1327,(R Z4989 u126 126),Z1327,Z1327⟩,⟨Z2249,Z6014,Z2249,Z2249⟩,⟨(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R Z6622 u104 104),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u15 Z530 15),Z4430,(R (R (R Z7666 u64 64) u88 88) u104 104),(R u15 Z530 15)⟩,⟨(R u93 Z1496 93),(R Z5155 u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2491 49),Z6172,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3501,(R Z6840 u104 104),Z3501,Z3501⟩⟩,⟨⟨Z900,(R Z4701 u126 126),Z7818,Z900⟩,⟨Z1800,Z5439,Z1800,Z1800⟩,⟨(R u60 Z2645 60),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3763,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3825,(R Z7291 u64 64),(R u65 Z24 65)⟩,⟨(R (R Z957 u20 20) u27 27),(R Z4754 u8 8),(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨Z1833,(R Z5501 u126 126),Z1833,Z1833⟩,⟨(R u113 Z2719 113),Z6390,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z175,Z4062,(R (R (R Z7443 u16 16) u64 64) u80 80),Z175⟩,⟨Z1158,(R Z4905 u20 20),Z1158,Z1158⟩,⟨(R u106 Z2166 106),(R Z5756 u102 102),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u113 Z2928 113),Z6534,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4290 u20 20),Z7522,(R (R Z401 u80 80) u104 104)⟩,⟨(R u91 Z1395 91),(R Z5049 u126 126),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z6058,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,⟨Z3333,(R Z6672 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R Z588 u16 16),Z4530,(R Z7708 u104 104),(R Z588 u16 16)⟩,⟨(R u93 Z1534 93),(R Z5330 u20 20),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2523 49),Z6218,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3566,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R (R Z7335 u88 88) u104 104),(R u1 Z41 1)⟩,⟨Z1025,(R (R Z4794 u8 8) u20 20),Z1025,Z1025⟩,⟨(R Z1865 u104 104),Z5546,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2773,Z6426,Z2773,Z2773⟩⟩,⟨⟨Z191,Z4097,(R (R Z7459 u16 16) u80 80),Z191⟩,⟨Z1210,(R (R Z4943 u20 20) u102 102),Z1210,Z1210⟩,⟨Z2189,Z5954,Z2189,Z2189⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z6566 u64 64),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z460,Z4326,(R Z7580 u104 104),Z460⟩,⟨(R u60 Z1429 60),Z5096,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2329,Z6092,Z2329,Z2329⟩,⟨Z3413,Z6759,Z3413,Z3413⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4568,(R Z7743 u104 104),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1659,(R (R Z5373 u20 20) u102 102),Z1659,Z1659⟩,⟨(R u113 Z2555 113),Z6270,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3642,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3986 u8 8) u20 20),(R (R Z7407 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u93 Z1082 93),(R Z4820 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1949,(R Z5606 u126 126),Z1949,Z1949⟩,⟨(R u103 Z2823 103),(R Z6460 u88 88),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z266,Z4136,(R (R Z7477 u16 16) u80 80),Z266⟩,⟨(R u93 (R u91 Z1293 91) 93),Z4969,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2230,Z5988,Z2230,Z2230⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6598 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u106 Z500 106),Z4382,(R Z7647 u88 88),(R u106 Z500 106)⟩,⟨(R u93 Z1484 93),Z5123,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z6140 u104 104),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3462,Z6801,Z3462,Z3462⟩⟩,⟨⟨(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47),(R (R Z4614 u102 102) u126 126),(R Z7798 u104 104),(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47)⟩,⟨(R u106 Z1752 106),Z5420,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2602 113),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3719,(R Z7099 u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4028 u8 8),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u65 Z127 65)⟩,⟨Z1138,(R (R Z4857 u8 8) u126 126),Z1138,Z1138⟩,⟨(R Z2051 u39 39),(R Z5708 u102 102),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2862 u64 64),Z6494,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z298 u102 102),Z4172,Z7497,(R Z298 u102 102)⟩,⟨Z1345,Z5007,Z1345,Z1345⟩,⟨(R u60 Z2259 60),Z6022,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),Z6630,(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4436 u102 102),(R Z7675 u88 88),(R u91 Z546 91)⟩,⟨Z1500,(R (R Z5163 u102 102) u126 126),Z1500,Z1500⟩,⟨(R u113 Z2506 113),Z6180,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3521,(R Z6848 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R Z906 u20 20),(R Z4714 u126 126),(R Z7841 u64 64),(R Z906 u20 20)⟩,⟨Z1815,Z5458,Z1815,Z1815⟩,⟨Z2666,(R Z6354 u88 88),Z2666,Z2666⟩,⟨Z3771,(R (R Z7198 u16 16) u80 80),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3854,(R (R Z7302 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z962 u27 27),(R (R Z4759 u8 8) u102 102),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1837,(R Z5512 u102 102),Z1837,Z1837⟩,⟨Z2737,(R Z6398 u64 64),Z2737,Z2737⟩⟩,⟨⟨Z179,Z4069,(R (R Z7447 u16 16) u80 80),Z179⟩,⟨Z1186,Z4910,Z1186,Z1186⟩,⟨(R u106 Z2175 106),(R Z5781 u126 126),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u60 Z2947 60),Z6542,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4294 u20 20),Z7533,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1404 91),(R Z5077 u20 20),(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u109 Z2316 109),Z6066,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3351,(R Z6688 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z600,Z4536,(R Z7726 u64 64),Z600⟩,⟨Z1606,(R Z5341 u20 20),Z1606,Z1606⟩,⟨(R u49 Z2527 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3613,(R (R Z6943 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R Z7371 u104 104),(R u1 Z45 1)⟩,⟨Z1035,(R Z4800 u8 8),Z1035,Z1035⟩,⟨(R Z1870 u104 104),(R Z5555 u102 102),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R (R Z2784 u102 102) u126 126),Z6434,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R u1 Z195 1),Z4103,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u1 Z195 1)⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z4950 u20 20) u126 126),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2205,Z5964,Z2205,Z2205⟩,⟨(R u91 Z3045 91),Z6574,(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨Z476,Z4332,(R Z7597 u104 104),Z476⟩,⟨(R u91 Z1442 91),Z5102,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u45 Z2337 45),Z6106,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3422,(R (R Z6780 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4573,(R (R Z7747 u64 64) u104 104),(R (R Z692 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5380 u20 20) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2574,(R (R Z6294 u16 16) u80 80),Z2574,Z2574⟩,⟨Z3649,(R (R Z7076 u16 16) u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3992 u8 8),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u1 Z99 1)⟩,⟨Z1096,(R Z4827 u8 8),Z1096,Z1096⟩,⟨(R u103 Z2021 103),Z5613,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2840,(R Z6468 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R Z270 u8 8),Z4148,(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z270 u8 8)⟩,⟨Z1311,Z4975,Z1311,Z1311⟩,⟨Z2237,(R Z5998 u104 104),Z2237,Z2237⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6606 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u106 Z504 106),Z4402,(R Z7656 u88 88),(R u106 Z504 106)⟩,⟨(R u93 Z1488 93),Z5142,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2473,Z6148,Z2473,Z2473⟩,⟨Z3488,(R Z6819 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4676,(R Z7804 u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1786 u39 39),Z5426,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2612 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3737,(R Z7120 u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z139,(R Z4032 u8 8),(R (R (R Z7430 u16 16) u80 80) u88 88),Z139⟩,⟨(R Z1142 u88 88),(R Z4864 u8 8),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2056 u8 8),(R Z5715 u126 126),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2871,(R Z6502 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z317 15),(R Z4184 u126 126),(R Z7503 u88 88),(R u15 Z317 15)⟩,⟨Z1349,Z5015,Z1349,Z1349⟩,⟨(R u106 Z2269 106),Z6030,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R Z3316 u124 124) u126 126),Z6640,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u91 Z558 91),Z4449,(R Z7683 u88 88),(R u91 Z558 91)⟩,⟨(R u29 Z1504 29),Z5183,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2510 113),Z6190,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3533,(R Z6856 u104 104),Z3533,Z3533⟩⟩,⟨⟨Z921,(R Z4736 u8 8),Z921,Z921⟩,⟨Z1821,(R Z5464 u102 102),Z1821,Z1821⟩,⟨(R Z2675 u124 124),Z6362,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3794,(R Z7203 u88 88),Z3794,Z3794⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40272 ok40272)
