import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s28393 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195245) (lf 155653) (lf 155653)) (node (lf 3154436103) (lf 131953073193006) (lf 3154436103) (lf 3154436103)) (node (lf 1728707) (lf 891803996086911014) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 972885277557686304) (lf 1908841) (lf 1908841))) (node (node (lf 79791760533807327459983364) (lf 1597518) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1062952877763674252) (lf 100059853537310) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12249124504285601153036) (lf 6789068426640514777096) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 131957436235950) (lf 9003056033251550101540) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 26940249612297) (lf 95667175669776) (lf 26940249612297) (lf 26940249612297)) (node (lf 101716973740181) (lf 100060793143350) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287332425) (lf 747674507178983436) (lf 53332287332425) (lf 53332287332425)) (node (lf 1693418338862825528) (lf 8560181064089500958776) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 31337759285257) (lf 6641602569237720039448) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717040857240) (lf 85221681004558) (lf 101717040857240) (lf 101717040857240)) (node (lf 1843297) (lf 101165002326036) (lf 1843297) (lf 1843297)) (lf 3424553))) (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 3825606695) (lf 123157516910646) (lf 3825606695) (lf 3825606695)) (node (lf 8412670170696942895236) (lf 130852286480432) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9224444023324234301610) (lf 1044953867785797664) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476770955) (lf 107214597963806) (lf 11476770955) (lf 11476770955)) (node (lf 131404458745999) (lf 131948912164894) (lf 131404458745999) (lf 131404458745999)) (node (lf 12322920488879339945998) (lf 6789140484234552836104) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 140753663541480) (lf 108862791794726) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 7748434236364146507923) (lf 1080943082922557456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508503) (lf 131948912164928) (lf 65424767508503) (lf 65424767508503)) (node (lf 14564270233) (lf 78068547059726) (lf 14564270233) (lf 14564270233)) (node (lf 141304224653533) (lf 108864805060676) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 119309428007049) (lf 819738699360550936) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564843) (lf 1130537656821645332) (lf 1564843) (lf 1564843)) (node (lf 106994141370981130044981282) (lf 90170020102166) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359035))) (node (node (node (lf 11074117765) (lf 774708755769425936) (lf 11074117765) (lf 11074117765)) (node (lf 10920724719606016802824) (lf 13690847308) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 57729259986953) (lf 1130522266879852612) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127639757) (lf 1153012775078117412) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 918813498284261508) (lf 107214463828020) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4362477613) (lf 900814488709169196) (lf 4362477613) (lf 4362477613)) (node (lf 64327135043605) (lf 972852292208689160) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852564533) (lf 882806686598234160) (lf 7852564533) (lf 7852564533))) (node (node (lf 954862087250813074) (lf 918813493921579024) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 135802505322663) (lf 85221278220296) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810587) (lf 1062927584633159694) (lf 1810587) (lf 1810587)) (node (lf 3195139) (lf 8560262136579375169606) (lf 3195139) (lf 3195139))) (node (node (lf 18144022437905) (lf 9298113859841822457880) (lf 18144022437905) (lf 18144022437905)) (node (lf 8389107757) (lf 138001057775648) (lf 8389107757) (lf 8389107757)) (node (lf 1876069) (lf 11006148640) (lf 1876069) (lf 1876069)) (lf 3211591))) (node (node (node (lf 9597689991) (lf 11678277678) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416811) (lf 819749693805658142) (lf 59926672416811) (lf 59926672416811)) (node (lf 1044953874296258756) (lf 16510050422) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1957999) (lf 107763145932836) (lf 1957999) (lf 1957999))) (node (node (lf 96216999387275) (lf 138549404860480) (lf 96216999387275) (lf 96216999387275)) (node (lf 12282405043) (lf 9298077843139431333934) (lf 12282405043) (lf 12282405043)) (node (lf 14564352151) (lf 130851011411976) (lf 14564352151) (lf 14564352151)) (node (lf 974963) (lf 2097200) (lf 974963) (lf 974963))) (node (node (lf 12282159239) (lf 109961363914776) (lf 12282159239) (lf 12282159239)) (node (lf 3825655833) (lf 1130537656016338952) (lf 3825655833) (lf 3825655833)) (node (lf 8389369941) (lf 135249460641806) (lf 8389369941) (lf 8389369941)) (node (lf 3326231) (lf 17181884534) (lf 3326231) (lf 3326231))) (node (node (lf 1400995) (lf 11543248940) (lf 1400995) (lf 1400995)) (node (lf 12819292335) (lf 1130504672546062372) (lf 12819292335) (lf 12819292335)) (node (lf 1892455) (lf 127550328537120) (lf 1892455) (lf 1892455)) (lf 3359067)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 109963242962996) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734412128261) (lf 1130531060959739942) (lf 46734412128261) (lf 46734412128261)) (node (lf 132506789404873) (lf 13288128544) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 84122371432581) (lf 15033172003) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941189316623) (lf 5235015710) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960629957) (lf 6789077433839769534472) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856946225) (lf 828753594659766310) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 79724123619464) (lf 109960827043856) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702591025301) (lf 8265060179407863906358) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972287513) (lf 1044912086343614476) (lf 48933972287513) (lf 48933972287513)) (node (lf 2072827) (lf 129754720993336) (lf 2072827) (lf 2072827))) (node (node (lf 48930482233353) (lf 9297933715856727310360) (lf 48930482233353) (lf 48930482233353)) (node (lf 499763) (lf 1044920335231418382) (lf 499763) (lf 499763)) (node (lf 1585320401457315872) (lf 107762072190996) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3457325))) (node (node (node (lf 1409359877) (lf 3506557) (lf 1409359877) (lf 1409359877)) (node (lf 7046897703) (lf 13690830912) (lf 7046897703) (lf 7046897703)) (node (lf 98531217785703672605851654) (lf 1130511270958104632) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68727060930637) (lf 140753058463776) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1155085) (lf 10939383838) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260750) (lf 1135030259721961502) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5704933395) (lf 8707601867903835865096) (lf 5704933395) (lf 5704933395)) (node (lf 7986896979) (lf 127554489745446) (lf 7986896979) (lf 7986896979))) (node (node (lf 46732801122309) (lf 774698305979777040) (lf 46732801122309) (lf 46732801122309)) (node (lf 93696104730989123407855654) (lf 1080987063388209216) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622395033) (lf 1071934784021987342) (lf 123709622395033) (lf 123709622395033)) (node (lf 9335178535360133824700) (lf 129755526299716) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7969822186296669536392) (lf 918817891968090136) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1466523) (lf 85222217875478) (lf 1466523) (lf 1466523)) (node (lf 1876163) (lf 9002839852772854530070) (lf 1876163) (lf 1876163)) (lf 3350935))) (node (node (node (lf 13221798021) (lf 13087473688) (lf 13221798021) (lf 13221798021)) (node (lf 3154485291) (lf 138552156323916) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745161) (lf 13288824902) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507057823949) (lf 972867685371478052) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 918828891648401540) (lf 900819991971561526) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 62126769446957) (lf 1008900880974069804) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307530437) (lf 140746615554056) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664576181) (lf 1062950674377408560) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1237015) (lf 7822320286348798918672) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 1130494775062216712) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826971) (lf 7305793436785970806798) (lf 1826971) (lf 1826971)) (node (lf 3482023) (lf 130856380121176) (lf 3482023) (lf 3482023))) (node (node (lf 53328528793617) (lf 12214255646) (lf 53328528793617) (lf 53328528793617)) (node (lf 138551150149804) (lf 1269792) (lf 138551150149804) (lf 138551150149804)) (node (lf 7852564549) (lf 1098968476816801824) (lf 7852564549) (lf 7852564549)) (lf 3342663))) (node (node (node (lf 10134610055) (lf 12215148598) (lf 10134610055) (lf 10134610055)) (node (lf 59926672416781) (lf 954857684640038942) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044953874296258696) (lf 1130538760896692312) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7449960527) (lf 9002902910864219226148) (lf 7449960527) (lf 7449960527))) (node (node (lf 95667176464518) (lf 1135023667417153620) (lf 95667176464518) (lf 95667176464518)) (node (lf 16308953267) (lf 8855446057362144362542) (lf 16308953267) (lf 16308953267)) (node (lf 14564253847) (lf 1153049057083326472) (lf 14564253847) (lf 14564253847)) (node (lf 16577781943) (lf 140751984590896) (lf 16577781943) (lf 16577781943))) (node (node (lf 13745439023113) (lf 123155503644696) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953542169) (lf 85221546655756) (lf 35737953542169) (lf 35737953542169)) (node (lf 16980386013) (lf 675621310113693716) (lf 16980386013) (lf 16980386013)) (node (lf 3440927) (lf 1153055659521900632) (lf 3440927) (lf 3440927))) (node (node (lf 29140078338053) (lf 116559775957036) (lf 29140078338053) (lf 29140078338053)) (node (lf 11806208975238779568176) (lf 11007123492) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986798663) (lf 17180262432) (lf 7986798663) (lf 7986798663)) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652258) (lf 123157382692916) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 117111747322053) (lf 101165472088112) (lf 117111747322053) (lf 117111747322053)) (node (lf 1080992019110461640) (lf 140750776483872) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 684626317392527492) (lf 16107462768) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 91276186993368266130636814) (lf 138546787123230) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 990904631520952460) (lf 828737101985218568) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1657386792662138928) (lf 1098969576328527910) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 9731932296) (lf 123154966773776) (lf 9731932296) (lf 9731932296)) (node (lf 9002857885867424759972) (lf 109956397858880) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288921) (lf 118756651761676) (lf 6510288921) (lf 6510288921)) (node (lf 1711436585663037532) (lf 17181376568) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 84122774184073) (lf 7822203197156533583896) (lf 84122774184073) (lf 84122774184073)) (node (lf 417835) (lf 85222083526676) (lf 417835) (lf 417835)) (node (lf 1153045214564942040) (lf 127553281785876) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3522863))) (node (node (node (lf 2483200005) (lf 3408255) (lf 2483200005) (lf 2483200005)) (node (lf 7046832165) (lf 16107044928) (lf 7046832165) (lf 7046832165)) (node (lf 13490512007) (lf 1130522266074546232) (lf 13490512007) (lf 13490512007)) (node (lf 68726792233005) (lf 6789149506826970382372) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95117487743115) (lf 878300894926897196) (lf 95117487743115) (lf 95117487743115)) (node (lf 35737416622125) (lf 810742495222071340) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916691) (lf 6789149491433807593480) (lf 14295916691) (lf 14295916691)) (node (lf 16577880243) (lf 17181229094) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516071190675) (lf 7822203192758487072784) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107957927) (lf 954875276826361932) (lf 101717107957927) (lf 101717107957927)) (node (lf 761931) (lf 8560027918612425900046) (lf 761931) (lf 761931)) (node (lf 141304224686305) (lf 9002983993249698086980) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 221203) (lf 1080947480969347096) (lf 221203) (lf 221203)) (node (lf 2056347) (lf 1044920335768289302) (lf 2056347) (lf 2056347)) (node (lf 1892547) (lf 8560181045397803286550) (lf 1892547) (lf 1892547)) (lf 3473729))) (node (node (node (lf 1543577607) (lf 107212584779800) (lf 1543577607) (lf 1543577607)) (node (lf 11611234443) (lf 16912449614) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 15570526312) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057627309) (lf 1107975676205858852) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 43433863553039) (lf 112161125400640) (lf 43433863553039) (lf 43433863553039)) (node (lf 7583703057) (lf 8264961095818015064110) (lf 7583703057) (lf 7583703057)) (node (lf 134705007206549) (lf 7969822176946659196936) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664330421) (lf 13153894448) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10256524826167014998022) (lf 1134986279256702992) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9076653868811560468630) (lf 882790748243132424) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 108861181181966) (lf 2056395) (lf 2056395)) (node (lf 3326217) (lf 129757942218856) (lf 3326217) (lf 3326217))) (node (node (lf 53330676293657) (lf 639006) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592287) (lf 138004279394336) (lf 4362592287) (lf 4362592287)) (node (lf 15638241477) (lf 1044926379994693664) (lf 15638241477) (lf 15638241477)) (lf 3359055))) (node (node (node (lf 13355901063) (lf 548928) (lf 13355901063) (lf 13355901063)) (node (lf 95119232770189) (lf 95661806960670) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772262603) (lf 639585916024897544) (lf 15772262603) (lf 15772262603)) (node (lf 7449731119) (lf 130852890460196) (lf 7449731119) (lf 7449731119))) (node (node (lf 18143082831885) (lf 6420151563962208682000) (lf 18143082831885) (lf 18143082831885)) (node (lf 31339638464533) (lf 1008905279020466228) (lf 31339638464533) (lf 31339638464533)) (node (lf 16577519767) (lf 738667307118886924) (lf 16577519767) (lf 16577519767)) (node (lf 7986913337) (lf 140753863868464) (lf 7986913337) (lf 7986913337))) (node (node (lf 31338296188951) (lf 783709901133430808) (lf 31338296188951) (lf 31338296188951)) (node (lf 3825639449) (lf 137998104920076) (lf 3825639449) (lf 3825639449)) (node (lf 1826911) (lf 828743699054985236) (lf 1826911) (lf 1826911)) (lf 3178789)) (node (node (lf 125906229502117) (lf 98967723868206) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806208974138999439392) (lf 1130533259848810532) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 15638257863) (lf 972878680487821344) (lf 15638257863) (lf 15638257863)) (lf 3490145)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 3288653861) (lf 109963377180726) (lf 3288653861) (lf 3288653861)) (node (lf 117111747289221) (lf 2056240) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449976939) (lf 15972810784) (lf 7449976939) (lf 7449976939))) (node (node (lf 900803498022609030) (lf 16912449603) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 91277957943850287122137102) (lf 1080976068271767582) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1062970472097415308) (lf 1044909887320227848) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 141303419363561) (lf 8560118003799113007142) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 5570224147) (lf 783705503086919696) (lf 5570224147) (lf 5570224147)) (node (lf 9002857885867424645268) (lf 1008918473160097856) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564368585) (lf 135249326424076) (lf 14564368585) (lf 14564368585)) (node (lf 14020088509751603462204) (lf 1153040264211398712) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 119309428007063) (lf 810731500105793560) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548459) (lf 882790749048438804) (lf 1548459) (lf 1548459)) (node (lf 140752589668568) (lf 828744798566613014) (lf 140752589668568) (lf 140752589668568)) (lf 3375413))) (node (node (node (lf 10000343173) (lf 3539327) (lf 10000343173) (lf 10000343173)) (node (lf 3825606665) (lf 116561655005256) (lf 3825606665) (lf 3825606665)) (node (lf 57729259987013) (lf 1130538758749208632) (lf 57729259987013) (lf 57729259987013)) (node (lf 110016824881924623227781164) (lf 8560036937906308562980) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 112709673787525) (lf 95668450885678) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288719377) (lf 8264952087519248678956) (lf 3288719377) (lf 3288719377)) (node (lf 48933972369477) (lf 9002758780282980319240) (lf 48933972369477) (lf 48933972369477)) (node (lf 7852679221) (lf 9076843010646034153510) (lf 7852679221) (lf 7852679221))) (node (node (lf 117108257235077) (lf 7822230214356251344912) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107859607) (lf 1130481580922486792) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827037) (lf 8560036925811680657422) (lf 1827037) (lf 1827037)) (node (lf 141304157569248) (lf 130855172161606) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 86441664234464075638292494) (lf 954846689524039704) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 4362575917) (lf 91269867290656) (lf 4362575917) (lf 4362575917)) (node (lf 1925283) (lf 1153049058022850582) (lf 1925283) (lf 1925283)) (lf 3178821))) (node (node (node (lf 4764852231) (lf 11544059948) (lf 4764852231) (lf 4764852231)) (node (lf 15771984011) (lf 131956428636256) (lf 15771984011) (lf 15771984011)) (node (lf 128107668906181) (lf 15973179502) (lf 128107668906181) (lf 128107668906181)) (node (lf 9298240007368016167116) (lf 8707691955289546227748) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 43432789794823) (lf 116559171977280) (lf 43432789794823) (lf 43432789794823)) (node (lf 3691421747) (lf 1080959575597252654) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406036) (lf 108860778528776) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1135041812513849524) (lf 14496235568) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 100615582834823) (lf 95667712540696) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825655861) (lf 1044920334828765192) (lf 3825655861) (lf 3825655861)) (node (lf 6510321749) (lf 127552879132686) (lf 6510321749) (lf 6510321749)) (node (lf 3195157) (lf 17181769832) (lf 3195157) (lf 3195157))) (node (node (lf 352291) (lf 16912449566) (lf 352291) (lf 352291)) (node (lf 516151) (lf 17181925408) (lf 516151) (lf 516151)) (node (lf 15906676901) (lf 107756703318048) (lf 15906676901) (lf 15906676901)) (lf 3195219))) (node (node (node (lf 1677860873) (lf 13690830915) (lf 1677860873) (lf 1677860873)) (node (lf 130304812884109) (lf 1135002771930857502) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679437) (lf 78074452492296) (lf 1679437) (lf 1679437)) (node (lf 131957436268774) (lf 8560262117887677497380) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 26940249612303) (lf 684626313432203280) (lf 26940249612303) (lf 26940249612303)) (node (lf 93089501971846011145191444) (lf 1008905279020580916) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1108004269683425430) (lf 1062926485121400844) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 7852597337) (lf 7969876246530466807864) (lf 7852597337) (lf 7852597337))) (node (node (lf 48932092846103) (lf 83568118448152) (lf 48932092846103) (lf 48932092846103)) (node (lf 466969) (lf 1130533258238197772) (lf 466969) (lf 466969)) (node (lf 778319) (lf 1098959680723746836) (lf 778319) (lf 778319)) (lf 3260711)) (node (node (lf 1026919682161262724) (lf 112161863598126) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 680003) (lf 137999849750566) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 1107986671322202144) (lf 16040911015) (lf 16040911015)) (lf 3195235))))) (node (node (node (node (node (lf 155659) (lf 3244397) (lf 155659) (lf 155659)) (node (lf 6912598055) (lf 138550143057966) (lf 6912598055) (lf 6912598055)) (node (lf 1613893) (lf 11141341222) (lf 1613893) (lf 1613893)) (node (lf 7584161865) (lf 1044942872669356064) (lf 7584161865) (lf 7584161865))) (node (node (lf 84122371432583) (lf 14228414548) (lf 84122371432583) (lf 84122371432583)) (node (lf 8707709974640019669132) (lf 1008906378532012062) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871749) (lf 81372987424776) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407344877742) (lf 9076843009546522525732) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10035244966473436856328) (lf 98965710602256) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 103916265447573) (lf 954863182198341686) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510288981) (lf 828739301008605196) (lf 6510288981) (lf 6510288981)) (node (lf 1693418338862694456) (lf 9002902921859335503928) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 48929945329673) (lf 774702703086764056) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416630936) (lf 828747553117241358) (lf 12416630936) (lf 12416630936)) (node (lf 1585320401457348696) (lf 7969822183543728963604) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3457321))) (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 3288653833) (lf 131953610063926) (lf 3288653833) (lf 3288653833)) (node (lf 8412670172895966150788) (lf 17181138992) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1941613) (lf 1098997064119549984) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 10939269150) (lf 13624254603) (lf 13624254603)) (node (lf 855780147877691534) (lf 138546787237918) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100949364644899552838074382) (lf 90169080578056) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140753663525096) (lf 7969885243834116915238) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1220629) (lf 1134986279256309776) (lf 1220629) (lf 1220629)) (node (lf 65424633258007) (lf 138546787237952) (lf 65424633258007) (lf 65424633258007)) (node (lf 123709622493385) (lf 828740400520101902) (lf 123709622493385) (lf 123709622493385)) (node (lf 9445872513900345131196) (lf 8560181070686570725444) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 828746454143238280) (lf 819738700300075032) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564827) (lf 85222217744406) (lf 1564827) (lf 1564827)) (node (lf 1892581) (lf 1044917583901753366) (lf 1892581) (lf 1892581)) (lf 3391803))) (node (node (node (lf 13221601413) (lf 89619861864464) (lf 13221601413) (lf 13221601413)) (node (lf 10920940896786848202760) (lf 116561923440716) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 57730333745221) (lf 1044942876092203076) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104127639725) (lf 828752495148138532) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7527046280383705464964) (lf 107214463942708) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288702993) (lf 8265060173910305767468) (lf 3288702993) (lf 3288702993)) (node (lf 102762974726248130400632900) (lf 1044909887320358920) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852433461) (lf 12348489776) (lf 7852433461) (lf 7852433461))) (node (node (lf 7822230218758660702340) (lf 79170072215568) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802505322647) (lf 738675560167014408) (lf 135802505322647) (lf 135802505322647)) (node (lf 1827027) (lf 1098956382188994574) (lf 1827027) (lf 1827027)) (node (lf 3293443) (lf 9002983994349209714758) (lf 3293443) (lf 3293443))) (node (node (lf 35736342749209) (lf 11543085086) (lf 35736342749209) (lf 35736342749209)) (node (lf 12685058221) (lf 107762541953056) (lf 12685058221) (lf 12685058221)) (node (lf 7047258181) (lf 972867685371379744) (lf 7047258181) (lf 7047258181)) (lf 3227975))) (node (node (node (lf 10134560903) (lf 13087653934) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964965) (lf 94562295316510) (lf 59926403964965) (lf 59926403964965)) (node (lf 972888033719779464) (lf 16846340214) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584211023) (lf 108862657576996) (lf 7584211023) (lf 7584211023))) (node (node (lf 96216999387271) (lf 954875284275494988) (lf 96216999387271) (lf 96216999387271)) (node (lf 12148170899) (lf 954858784151945262) (lf 12148170899) (lf 12148170899)) (node (lf 14967054535) (lf 134149546344456) (lf 14967054535) (lf 14967054535)) (node (lf 974951) (lf 1044953867785797680) (lf 974951) (lf 974951))) (node (node (lf 819738705199775878) (lf 112160387203096) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 466999) (lf 1130538755527983112) (lf 466999) (lf 466999)) (node (lf 8389369933) (lf 8560262105793049591822) (lf 8389369933) (lf 8389369933)) (node (lf 3424537) (lf 9003056061838852423768) (lf 3424537) (lf 3424537))) (node (node (lf 1466531) (lf 109962706092076) (lf 1466531) (lf 1466531)) (node (lf 12819284142) (lf 882795697320525860) (lf 12819284142) (lf 12819284142)) (node (lf 7047274535) (lf 129749620228128) (lf 7047274535) (lf 7047274535)) (lf 3391835)))) (node (node (node (node (lf 1138821) (lf 3309935) (lf 1138821) (lf 1138821)) (node (lf 127005338427527) (lf 112162266251316) (lf 127005338427527) (lf 127005338427527)) (node (lf 97926681079912863791333380) (lf 1062940781927301158) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789388489) (lf 972886377069330464) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 110510650499205) (lf 15033720928) (lf 110510650499205) (lf 110510650499205)) (node (lf 61026184060967) (lf 116553870213150) (lf 61026184060967) (lf 61026184060967)) (node (lf 121509793800333) (lf 82472499068936) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856913457) (lf 11140464678) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 79724123619464) (lf 112159850332176) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702859460757) (lf 1008906378532208694) (lf 134702859460757) (lf 134702859460757)) (node (lf 5973385241) (lf 101164465455116) (lf 5973385241) (lf 5973385241)) (node (lf 2056435) (lf 130854232637496) (lf 2056435) (lf 2056435))) (node (node (lf 48932092911641) (lf 783709902341521432) (lf 48932092911641) (lf 48932092911641)) (node (lf 499755) (lf 1071941932995690510) (lf 499755) (lf 499755)) (node (lf 1585320401323098144) (lf 108861583835156) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3359023))) (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (node (lf 7046750217) (lf 639040) (lf 7046750217) (lf 7046750217)) (node (lf 12027736542807803314182) (lf 891813891691561016) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 68727060930605) (lf 140753461166112) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 42334217674763) (lf 13086867486) (lf 42334217674763) (lf 42334217674763)) (node (lf 1071961176664227982) (lf 783720897457799212) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12470512450370236071954) (lf 9002749773083725561864) (lf 12470512450370236071954) (lf 12470512450370236071954)) (node (lf 16577896691) (lf 129753513033766) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981044251920580612) (lf 7822194185559232315408) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93696104730989123407855638) (lf 918844280381472840) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008925627771322520) (lf 6125057700878335901710) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 210014640652382) (lf 130855037943876) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 972878684850667656) (lf 83568118726680) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 2056371) (lf 882790749182656534) (lf 2056371) (lf 2056371)) (node (lf 1876131) (lf 107762206408726) (lf 1876131) (lf 1876131)) (lf 3375425))) (node (node (node (lf 7231862348606289805445) (lf 878300893584719896) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3154468875) (lf 14227767374) (lf 3154468875) (lf 3154468875)) (node (lf 12101532535098123534404) (lf 16845946950) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 132507057823917) (lf 1044925280483147812) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1171471) (lf 954863187500105782) (lf 1171471) (lf 1171471)) (node (lf 62125695672337) (lf 1135001672419491884) (lf 62125695672337) (lf 62125695672337)) (node (lf 134704738771141) (lf 7231952413996934955016) (lf 134704738771141) (lf 134704738771141)) (node (lf 134706483601589) (lf 1098979471933243440) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 17044108140563) (lf 8265042144118633463824) (lf 17044108140563) (lf 17044108140563)) (node (lf 9076653869361651925142) (lf 85221278351368) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728715) (lf 107761669537806) (lf 1728715) (lf 1728715)) (node (lf 3547567) (lf 134154915053656) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293663) (lf 524318) (lf 53330676293663) (lf 53330676293663)) (node (lf 1564735) (lf 2056224) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 91262686642208) (lf 6778560549) (lf 6778560549)) (lf 3457353))) (node (node (node (lf 11208351879) (lf 13087719478) (lf 11208351879) (lf 11208351879)) (node (lf 59926403915789) (lf 1008900880973791262) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044953874296242312) (lf 1130538762775740532) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449960495) (lf 118758262374436) (lf 7449960495) (lf 7449960495))) (node (node (lf 95667109314694) (lf 83572547584016) (lf 95667109314694) (lf 95667109314694)) (node (lf 16308920467) (lf 819754092523339828) (lf 16308920467) (lf 16308920467)) (node (lf 16577667223) (lf 1153051256106614792) (lf 16577667223) (lf 16577667223)) (node (lf 135805928259766) (lf 1108013059601662000) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 31337759301653) (lf 131951596797976) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362543157) (lf 738675560435449868) (lf 4362543157) (lf 4362543157)) (node (lf 14832804045) (lf 6789077440436839301140) (lf 14832804045) (lf 14832804045)) (node (lf 3473695) (lf 9076897090125446414440) (lf 3473695) (lf 3473695))) (node (node (lf 55528894341157) (lf 123156845821996) (lf 55528894341157) (lf 55528894341157)) (node (lf 11806208975238779568160) (lf 16845668388) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6912794663) (lf 882806686598234144) (lf 6912794663) (lf 6912794663)) (lf 3408225)))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (node (lf 1035923583015338118) (lf 131953475846196) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713432342661) (lf 138001057775664) (lf 112713432342661) (lf 112713432342661)) (node (lf 128108541542600) (lf 14496235552) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7379382255801213173892) (lf 16107044931) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 91277957943850287122169894) (lf 109956397858846) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062962225558880396) (lf 882780298318970888) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657386792527921200) (lf 1107976775717486630) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1204243) (lf 131951059927056) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 954873077803057216) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973286937) (lf 127552744914956) (lf 5973286937) (lf 5973286937)) (node (lf 1711436585663037500) (lf 8560262128882793775160) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 119307280507029) (lf 8264925054926368129048) (lf 119307280507029) (lf 119307280507029)) (node (lf 11584834534455200006170) (lf 1130493676355878932) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 123709958095064) (lf 129752305074196) (lf 123709958095064) (lf 123709958095064)) (lf 3309873))) (node (node (node (lf 4630683653) (lf 3441023) (lf 4630683653) (lf 4630683653)) (node (lf 3825508361) (lf 16912449600) (lf 3825508361) (lf 3825508361)) (node (lf 1035937878814244998) (lf 1130531062167699512) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 110016824881924623630630956) (lf 7305658340891777351716) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 112709673787531) (lf 94568939257900) (lf 112709673787531) (lf 112709673787531)) (node (lf 26941189365777) (lf 7527082324569524437036) (lf 26941189365777) (lf 26941189365777)) (node (lf 1990867) (lf 91268592222216) (lf 1990867) (lf 1990867)) (node (lf 9224480056519836713138) (lf 8560262118987189125158) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108257235091) (lf 8855220860888101011472) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802102669491) (lf 1135023662652096590) (lf 135802102669491) (lf 135802102669491)) (node (lf 761883) (lf 9002749776382260445198) (lf 761883) (lf 761883)) (node (lf 141304157569248) (lf 118760544075846) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 1269907) (lf 1134990677303099416) (lf 1269907) (lf 1269907)) (node (lf 9224227824150015983770) (lf 1071941933532561430) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892515) (lf 127553416003606) (lf 1892515) (lf 1892515)) (lf 3506497))) (node (node (node (lf 2617319431) (lf 1335326) (lf 2617319431) (lf 2617319431)) (node (lf 15772000427) (lf 123159530176596) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906183) (lf 16846225512) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104127590605) (lf 140748494602276) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 25840603750411) (lf 112163272884288) (lf 25840603750411) (lf 25840603750411)) (node (lf 62126769446929) (lf 95662746632238) (lf 62126769446929) (lf 62126769446929)) (node (lf 134704470204565) (lf 8560117987306438590472) (lf 134704470204565) (lf 134704470204565)) (node (lf 134705544077493) (lf 140750642249776) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10256632912558071889926) (lf 9298113855443775946768) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1515577) (lf 10402988040) (lf 1515577) (lf 1515577)) (node (lf 1663131) (lf 7969885230639977381902) (lf 1663131) (lf 1663131)) (node (lf 3195149) (lf 130857453863016) (lf 3195149) (lf 3195149))) (node (node (lf 53330676293649) (lf 14227767326) (lf 53330676293649) (lf 53330676293649)) (node (lf 532543) (lf 134150821412896) (lf 532543) (lf 532543)) (node (lf 15638241445) (lf 1071947978161569824) (lf 15638241445) (lf 15638241445)) (lf 3408207))) (node (node (node (lf 13356032135) (lf 1597504) (lf 13356032135) (lf 13356032135)) (node (lf 130303739125925) (lf 95662746484766) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 6051171642093026263048) (lf 13758980235) (lf 13758980235)) (node (lf 110620845065368920025317422) (lf 134151425392676) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 26939175854093) (lf 684626312492679184) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325255864357) (lf 1135006070465888308) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568621060294) (lf 76969035431948) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 7986815065) (lf 140753998102576) (lf 7986815065) (lf 7986815065))) (node (node (lf 48930482233367) (lf 83567178924056) (lf 48930482233367) (lf 48930482233367)) (node (lf 4362543129) (lf 10403020812) (lf 4362543129) (lf 4362543129)) (node (lf 6510338127) (lf 882786895388737556) (lf 6510338127) (lf 6510338127)) (lf 3227941)) (node (node (lf 810742502000967812) (lf 100067235512366) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 565315) (lf 1130537657895387172) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 1044936275599491104) (lf 15638257831) (lf 15638257831)) (lf 3514795)))) (node (node (node (node (lf 1204363) (lf 3506553) (lf 1204363) (lf 1204363)) (node (lf 3825524773) (lf 112162400469046) (lf 3825524773) (lf 3825524773)) (node (lf 8412670172896167502018) (lf 127553751547952) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040960235) (lf 16375513120) (lf 16040960235) (lf 16040960235))) (node (node (lf 900803498022609028) (lf 16913031292) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 96218744414351) (lf 1135019264605519902) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028197523471) (lf 140746615422984) (lf 61028197523471) (lf 61028197523471)) (node (lf 141303419347177) (lf 1153022670817132582) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10134659219) (lf 819734300642754576) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 1080976068271767616) (lf 1499191) (lf 1499191)) (node (lf 14564368537) (lf 8560262104693537964044) (lf 14564368537) (lf 14564368537)) (node (lf 141304224719085) (lf 9003056044246666379320) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 101715094446217) (lf 7527082313574408159256) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548443) (lf 10403086356) (lf 1548443) (lf 1548443)) (node (lf 140752589652184) (lf 10066591766) (lf 140752589652184) (lf 140752589652184)) (lf 3391797))) (node (node (node (lf 11074084997) (lf 116561319460899) (lf 11074084997) (lf 11074084997)) (node (lf 7046897713) (lf 123158724870216) (lf 7046897713) (lf 7046897713)) (node (lf 40136939708425) (lf 140754334187576) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104396091627) (lf 8781397866791225835556) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 112711552868493) (lf 1080959579020197934) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703087) (lf 9297969755648862617644) (lf 7583703087) (lf 7583703087)) (node (lf 64327403610181) (lf 1153012773199069192) (lf 64327403610181) (lf 64327403610181)) (node (lf 8389566565) (lf 1153049059096592422) (lf 8389566565) (lf 8389566565))) (node (node (lf 117110136316053) (lf 9297969740255699828752) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669479) (lf 698139315229851656) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810643) (lf 1153012773601722382) (lf 1810643) (lf 1810643)) (node (lf 17248944352) (lf 134153707094086) (lf 17248944352) (lf 17248944352))) (node (node (lf 86441664369572614550798358) (lf 1008889885857792024) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8389140541) (lf 10402267168) (lf 8389140541) (lf 8389140541)) (node (lf 1990851) (lf 747687700647411744) (lf 1990851) (lf 1990851)) (lf 3195205))) (node (node (node (lf 2617434119) (lf 11543273516) (lf 2617434119) (lf 2617434119)) (node (lf 1417261) (lf 138553498501216) (lf 1417261) (lf 1417261)) (node (lf 119310502109321) (lf 16846274670) (lf 119310502109321) (lf 119310502109321)) (node (lf 9298240007368016167084) (lf 9076626836764408348708) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 43433863667727) (lf 123156241842240) (lf 43433863667727) (lf 43433863667727)) (node (lf 3557187603) (lf 9298059828740921819182) (lf 3557187603) (lf 3557187603)) (node (lf 9002984002601856041108) (lf 118756383326216) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1103514964915290292) (lf 15570108464) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10268893319) (lf 98966247473176) (lf 10268893319) (lf 10268893319)) (node (lf 4362543159) (lf 1130531058946473992) (lf 4362543159) (lf 4362543159)) (node (lf 6510321741) (lf 129751902421006) (lf 6510321741) (lf 6510321741)) (node (lf 3162391) (lf 130857722298476) (lf 3162391) (lf 3162391))) (node (node (lf 417827) (lf 95669054717996) (lf 417827) (lf 417827)) (node (lf 4228243487) (lf 747687708499165220) (lf 4228243487) (lf 4228243487)) (node (lf 16443547845) (lf 108856349163552) (lf 16443547845) (lf 16443547845)) (lf 3293523))) (node (node (node (lf 40133852274697) (lf 13691805772) (lf 40133852274697) (lf 40133852274697)) (node (lf 846771849111306380) (lf 954862082686615582) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928551661581) (lf 8559928836122088685576) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080995317913796782) (lf 8707836070477622345764) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 18143082815497) (lf 7822104113566684741648) (lf 18143082815497) (lf 18143082815497)) (node (lf 93091568025198314593337380) (lf 1135006070466002996) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568620961942) (lf 738667307924226060) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 7852597305) (lf 8560172056890246201400) (lf 7852597305) (lf 7852597305))) (node (node (lf 18143619751945) (lf 954846689523646488) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107974297) (lf 698140415144149006) (lf 101717107974297) (lf 101717107974297)) (node (lf 6375989279) (lf 90169885884436) (lf 6375989279) (lf 6375989279)) (lf 3309863)) (node (node (lf 8412526040113556504708) (lf 11677581358) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1614019) (lf 828753601303609382) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 140749836845088) (lf 16577781959) (lf 16577781959)) (lf 3260771))))) (node (node (node (node (node (lf 286739) (lf 3309933) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 100067638165556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 46734412161093) (lf 16845684774) (lf 46734412161093) (lf 46734412161093)) (node (lf 925801) (lf 1098986069003108384) (lf 925801) (lf 925801))) (node (node (lf 110510650499207) (lf 14227767363) (lf 110510650499207) (lf 110510650499207)) (node (lf 1062952877763625100) (lf 109955995140126) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 112713566560397) (lf 7969660047360073564168) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 1153049058962374692) (lf 1974385) (lf 1974385))) (node (node (lf 79724190736521) (lf 100065222246416) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973625493) (lf 1008906378532094006) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287332377) (lf 9395634188) (lf 53332287332377) (lf 53332287332377)) (node (lf 1693418338057388088) (lf 118759604551736) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 48932092846101) (lf 7822194189957278826520) (lf 48932092846101) (lf 48932092846101)) (node (lf 12416614552) (lf 10403037198) (lf 12416614552) (lf 12416614552)) (node (lf 12986944728738600517664) (lf 9002839851673342902292) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3391789))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046832167) (lf 138550679928886) (lf 7046832167) (lf 7046832167)) (node (lf 1630279) (lf 17181925424) (lf 1630279) (lf 1630279)) (node (lf 68726792478765) (lf 140751984590880) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13624270987) (lf 13086752798) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260774) (lf 1135023662652096542) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728595) (lf 7969732104954111623176) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 8560181054193896308774) (lf 7986913395) (lf 7986913395))) (node (node (lf 46732801122323) (lf 6420241635954756255760) (lf 46732801122323) (lf 46732801122323)) (node (lf 65424633159703) (lf 1008922871206674496) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622493337) (lf 9529720846) (lf 123709622493337) (lf 123709622493337)) (node (lf 9445872513900345000124) (lf 118760409858116) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 972861642219094152) (lf 8264961083723387158552) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 2056383) (lf 738675561106538518) (lf 2056383) (lf 2056383)) (node (lf 1925349) (lf 101165136543766) (lf 1925349) (lf 1925349)) (lf 3506491))) (node (node (node (lf 11074183301) (lf 107212048023568) (lf 11074183301) (lf 11074183301)) (node (lf 10920940896786848186376) (lf 123158993305676) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 48933166948361) (lf 1130537660042870852) (lf 48933166948361) (lf 48933166948361)) (node (lf 130307900154029) (lf 891802890870849572) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 918828891648401546) (lf 954870335466537012) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7583703085) (lf 9298077842039919706156) (lf 7583703085) (lf 7583703085)) (node (lf 102762974708232082422267924) (lf 1062924286098276360) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 68727329169461) (lf 972878680487821360) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954862087049461892) (lf 954842291477413904) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135801968320663) (lf 1130493675550572552) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827019) (lf 140747018207246) (lf 1827019) (lf 1827019)) (node (lf 3416479) (lf 127557845188696) (lf 3416479) (lf 3416479))) (node (node (lf 53328528793625) (lf 11677319198) (lf 53328528793625) (lf 53328528793625)) (node (lf 16980091061) (lf 108862053597216) (lf 16980091061) (lf 16980091061)) (node (lf 7315693637) (lf 1044925280483049504) (lf 7315693637) (lf 7315693637)) (lf 3260743))) (node (node (node (lf 11208302727) (lf 12080930868) (lf 11208302727) (lf 11208302727)) (node (lf 26941055082509) (lf 900814488306286622) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044945627757707400) (lf 2097307) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584210991) (lf 7969885242734605287460) (lf 7584210991) (lf 7584210991))) (node (node (lf 79174434898054) (lf 116561319460942) (lf 79174434898054) (lf 79174434898054)) (node (lf 16308936883) (lf 1008901980485697582) (lf 16308936883) (lf 16308936883)) (node (lf 14967054487) (lf 17180983304) (lf 14967054487) (lf 14967054487)) (node (lf 974903) (lf 1062968266563715120) (lf 974903) (lf 974903))) (node (node (lf 1253401) (lf 10201186328) (lf 1253401) (lf 1253401)) (node (lf 3825655833) (lf 140747891343368) (lf 3825655833) (lf 3825655833)) (node (lf 15101305045) (lf 1153049057485979662) (lf 15101305045) (lf 15101305045)) (node (lf 3359007) (lf 9076843038133824847960) (lf 3359007) (lf 3359007))) (node (node (lf 1351717) (lf 112161729380396) (lf 1351717) (lf 1351717)) (node (lf 35737953509409) (lf 891802896575283236) (lf 35737953509409) (lf 35737953509409)) (node (lf 7986864231) (lf 130849266073632) (lf 7986864231) (lf 7986864231)) (lf 3440987)))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 1204357) (lf 1204357)) (node (lf 127005875298439) (lf 12080234548) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681115941660810297348) (lf 1071947981182058534) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1080992019110461640) (lf 1044943972181000224) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 110511187370117) (lf 15033172035) (lf 110511187370117) (lf 110511187370117)) (node (lf 61026184060943) (lf 123151745286174) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886822541) (lf 7969669054559328321544) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722695729) (lf 972868784883105830) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9731948684) (lf 9664315408) (lf 9731948684) (lf 9731948684)) (node (lf 134702322458773) (lf 8265096208204882935862) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288969) (lf 7969876222341210996748) (lf 6510288969) (lf 6510288969)) (node (lf 2056427) (lf 134152767569976) (lf 2056427) (lf 2056427))) (node (node (lf 48932092846089) (lf 7379481339386699038744) (lf 48932092846089) (lf 48932092846089)) (node (lf 516147) (lf 1130534357884059662) (lf 516147) (lf 516147)) (node (lf 141302345490649) (lf 8560181044298291658772) (lf 141302345490649) (lf 141302345490649)) (lf 3457327))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 3825606693) (lf 14227767360) (lf 3825606693) (lf 3825606693)) (node (lf 12027736546106338197510) (lf 12349300792) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129722466349) (lf 140753863868448) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 42334217707533) (lf 116561319460894) (lf 42334217707533) (lf 42334217707533)) (node (lf 8781505959233624260750) (lf 783720898397323308) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1745107) (lf 1153011673687425032) (lf 1745107) (lf 1745107)) (node (lf 16443662547) (lf 130853024677926) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981059645284720658) (lf 783705504295010320) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 93696104703966975552176150) (lf 1135017065582280776) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 778333) (lf 738668407435853838) (lf 778333) (lf 778333)) (node (lf 210014640521278) (lf 134153572876356) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 972878684850651272) (lf 954846689523925016) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1400987) (lf 891797948437413910) (lf 1400987) (lf 1400987)) (node (lf 1925351) (lf 7969876227838769135638) (lf 1925351) (lf 1925351)) (lf 3408193))) (node (node (node (lf 1105927) (lf 819744752580083736) (lf 1105927) (lf 1105927)) (node (lf 7181033515) (lf 15033172046) (lf 7181033515) (lf 7181033515)) (node (lf 12101532535098123517960) (lf 14496784472) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 139104396091597) (lf 1062939679261065252) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 25840603766799) (lf 1008906383028650038) (lf 25840603766799) (lf 25840603766799)) (node (lf 4362477585) (lf 9298113870836938735660) (lf 4362477585) (lf 4362477585)) (node (lf 119311307415701) (lf 7305739390291907379208) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664461525) (lf 1107986671322202160) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 17044108140551) (lf 954842291477528592) (lf 17044108140551) (lf 17044108140551)) (node (lf 9076626847213796245654) (lf 137997836484616) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056403) (lf 7969876223440722624526) (lf 2056403) (lf 2056403)) (node (lf 3178761) (lf 135254426697816) (lf 3178761) (lf 3178761))) (node (node (lf 35736342700049) (lf 13422362654) (lf 35736342700049) (lf 35736342700049)) (node (lf 4362592311) (lf 118757658394656) (lf 4362592311) (lf 4362592311)) (node (lf 15906709733) (lf 828753594659684384) (lf 15906709733) (lf 15906709733)) (lf 3391821))) (node (node (node (lf 13355835527) (lf 524323) (lf 13355835527) (lf 13355835527)) (node (lf 90671650296583557193433100) (lf 1080958476085461022) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1663051) (lf 630578717843881992) (lf 1663051) (lf 1663051)) (node (lf 7449927759) (lf 127554355527716) (lf 7449927759) (lf 7449927759))) (node (node (lf 1187857) (lf 684626310210977808) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 8264961099116549947444) (lf 1482805) (lf 1482805)) (node (lf 16577618119) (lf 1153055654153191432) (lf 16577618119) (lf 16577618119)) (node (lf 7986913385) (lf 140753058463792) (lf 7986913385) (lf 7986913385))) (node (node (lf 48929945346069) (lf 138548666662936) (lf 48929945346069) (lf 48929945346069)) (node (lf 3825639449) (lf 1130493675819008012) (lf 3825639449) (lf 3825639449)) (node (lf 16980353237) (lf 7969669061156398088212) (lf 16980353237) (lf 16980353237)) (lf 3490079)) (node (node (lf 88255274414894044026257412) (lf 131952938975276) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11806208975238779502624) (lf 1044925283906158628) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16040927463) (lf 891813885987192864) (lf 16040927463) (lf 16040927463)) (lf 3440993)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 1035927981061849222) (lf 138550545711156) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111478853765) (lf 108862053597232) (lf 117111478853765) (lf 117111478853765)) (node (lf 131957033582792) (lf 15570108448) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 900799099506311300) (lf 16107724912) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 91277957880799342247591950) (lf 1008916274136809502) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1062970472097464460) (lf 9127067656) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507192107241) (lf 140748628820006) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1543675923) (lf 138548129792016) (lf 1543675923) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 112155421147200) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691792317210304249880) (lf 129751768203276) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1711436585662906428) (lf 9002983986652628320312) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 101715094462601) (lf 9297942723055982067736) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564861) (lf 747682760227078164) (lf 1564861) (lf 1564861)) (node (lf 1153045214564942040) (lf 17181081620) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3195187))) (node (node (node (lf 4630814725) (lf 3473791) (lf 4630814725) (lf 4630814725)) (node (lf 7046897701) (lf 112163608428616) (lf 7046897701) (lf 7046897701)) (node (lf 1646665) (lf 1071957876786708536) (lf 1646665) (lf 1646665)) (node (lf 110016382146554406048989228) (lf 91270471270436) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112711552835723) (lf 918841537910636588) (lf 112711552835723) (lf 112711552835723)) (node (lf 62125695688749) (lf 810742496161595436) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728659) (lf 7969741112153366380552) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 8781695105466144456742) (lf 2007157) (lf 2007157))) (node (node (lf 117110136283283) (lf 9297942718657935556624) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015777091735) (lf 9298167936022699835476) (lf 105015777091735) (lf 105015777091735)) (node (lf 778315) (lf 747675606690611214) (lf 778315) (lf 778315)) (node (lf 17249042672) (lf 127556637229126) (lf 17249042672) (lf 17249042672))) (node (node (lf 1269899) (lf 8265042148516679974936) (lf 1269899) (lf 1269899)) (node (lf 1548349) (lf 1098963531296833558) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 129752439291926) (lf 1990891) (lf 1990891)) (lf 3522881))) (node (node (node (lf 4764803079) (lf 548894) (lf 4764803079) (lf 4764803079)) (node (lf 11745452171) (lf 131955623329876) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125705) (lf 15838961772) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104127590573) (lf 101166076067876) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 43432789794827) (lf 10939383872) (lf 43432789794827) (lf 43432789794827)) (node (lf 91882494649641645491191824) (lf 954858784151830574) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9003002018649834406084) (lf 8707691939896383438856) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135041812513980628) (lf 13288128560) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 100615582834835) (lf 10200793112) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953558581) (lf 16845438984) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956932425629850) (lf 8560181040999756775438) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3244303) (lf 134155988795496) (lf 3244303) (lf 3244303))) (node (node (lf 303139) (lf 15033171998) (lf 303139) (lf 303139)) (node (lf 4228309039) (lf 138005084799008) (lf 4228309039) (lf 4228309039)) (node (lf 16443613413) (lf 1098969576328445984) (lf 16443613413) (lf 16443613413)) (lf 3457359))) (node (node (node (lf 7305658333200028598407) (lf 13422362691) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812884133) (lf 1008901980485435422) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772246155) (lf 6124958618387998687240) (lf 15772246155) (lf 15772246155)) (node (lf 132507192090799) (lf 135250937036836) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 18143082831881) (lf 7379382255796850196496) (lf 18143082831881) (lf 18143082831881)) (node (lf 64325255864341) (lf 8265042163909842763828) (lf 64325255864341) (lf 64325255864341)) (node (lf 999917878626533526) (lf 828739301008474124) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 7986815033) (lf 7305793459875714990136) (lf 7986815033) (lf 7986815033))) (node (node (lf 31337759301641) (lf 900803493189894168) (lf 31337759301641) (lf 31337759301641)) (node (lf 532537) (lf 16845471756) (lf 532537) (lf 532537)) (node (lf 794719) (lf 9932374036) (lf 794719) (lf 794719)) (lf 3309861)) (node (node (lf 1026919682631049378) (lf 11677466670) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 581699) (lf 140748495478820) (lf 581699) (lf 581699)) (node (lf 16577847527) (lf 1062950674377408544) (lf 16577847527) (lf 16577847527)) (lf 3539297)))) (node (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (node (lf 2617548809) (lf 12214452278) (lf 2617548809) (lf 2617548809)) (node (lf 7822338331541218279556) (lf 138004279394352) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906726091) (lf 16509747232) (lf 15906726091) (lf 15906726091))) (node (node (lf 1006739467) (lf 107214061027358) (lf 1006739467) (lf 1006739467)) (node (lf 131403384971431) (lf 116553870327838) (lf 131403384971431) (lf 131403384971431)) (node (lf 12322920488879339946054) (lf 6125057697579801018376) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 132507124990184) (lf 7305793449980110340134) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14161191059) (lf 79169132412944) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796967) (lf 116553870327872) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101272265) (lf 8707836057283482812428) (lf 15101272265) (lf 15101272265)) (node (lf 141304224719069) (lf 9076843020541638803512) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 119307280490633) (lf 810731501045317656) (lf 119307280490633) (lf 119307280490633)) (node (lf 2056381) (lf 16845537300) (lf 2056381) (lf 2056381)) (node (lf 876645) (lf 972859988789952534) (lf 876645) (lf 876645)) (lf 3424565))) (node (node (node (lf 13221568645) (lf 10939924496) (lf 13221568645) (lf 13221568645)) (node (lf 7046832137) (lf 131954818023496) (lf 7046832137) (lf 7046832137)) (node (lf 57730333745223) (lf 13154607172) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507057873101) (lf 9002758795676143108132) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 112711552835717) (lf 878301994975412276) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416622097) (lf 94563235004460) (lf 35737416622097) (lf 35737416622097)) (node (lf 48933972254741) (lf 828737101985349640) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566549) (lf 1153052357631524902) (lf 8389566549) (lf 8389566549))) (node (node (lf 810731505810817156) (lf 819734301314039824) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135802102669463) (lf 698140414741495816) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810635) (lf 9529851918) (lf 1810635) (lf 1810635)) (node (lf 141304157569248) (lf 135253218738246) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 86441664369572614550798350) (lf 1080947480969461784) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4094074925) (lf 16844718112) (lf 4094074925) (lf 4094074925)) (node (lf 1990819) (lf 90163174998048) (lf 1990819) (lf 1990819)) (lf 3293509))) (node (node (node (lf 4764917767) (lf 13087637548) (lf 4764917767) (lf 4764917767)) (node (lf 26941055131685) (lf 138554572243056) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595131529) (lf 16375832692) (lf 128106595131529) (lf 128106595131529)) (node (lf 8855504637150434525356) (lf 1153022670682914852) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 81604190059559036492267526) (lf 123158389325888) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 7717953587) (lf 7822338317239982850094) (lf 7717953587) (lf 7717953587)) (node (lf 9003002017000365523092) (lf 127552476479496) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041811574325428) (lf 15838576688) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12282175639) (lf 100065759117336) (lf 12282175639) (lf 12282175639)) (node (lf 35737953558553) (lf 1130533257969762312) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389402717) (lf 130851414065166) (lf 8389402717) (lf 8389402717)) (node (lf 3211543) (lf 134156257230956) (lf 3211543) (lf 3211543))) (node (node (lf 1351843) (lf 98967589650476) (lf 1351843) (lf 1351843)) (node (lf 516143) (lf 90170355744804) (lf 516143) (lf 516143)) (node (lf 16443547813) (lf 393248) (lf 16443547813) (lf 16443547813)) (lf 3424597))) (node (node (node (lf 4899086345) (lf 639011) (lf 4899086345) (lf 4899086345)) (node (lf 1062952877763674276) (lf 1008905279020367902) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12249124504285601153092) (lf 5534689829625983565832) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1080995317913796782) (lf 9002983975657512042532) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 26939175837705) (lf 9663922192) (lf 26939175837705) (lf 26939175837705)) (node (lf 93091568025198314593222676) (lf 8265096207105371308084) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1108007568218308758) (lf 90169349013516) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 7852466233) (lf 108863999754296) (lf 7852466233) (lf 7852466233))) (node (node (lf 31338296188949) (lf 1134990677302820888) (lf 31338296188949) (lf 31338296188949)) (node (lf 12416630964) (lf 85221680873486) (lf 12416630964) (lf 12416630964)) (node (lf 778271) (lf 828743699055116308) (lf 778271) (lf 778271)) (lf 3326247)) (node (node (lf 1368103) (lf 116559910174766) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 1130504672680280102) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 891820483057057824) (lf 16577781927) (lf 16577781927)) (lf 3309923))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244399) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 12080119860) (lf 100617059360903) (lf 100617059360903)) (node (lf 55531042086981) (lf 1044926383417786406) (lf 55531042086981) (lf 55531042086981)) (node (lf 860233) (lf 140750642249760) (lf 860233) (lf 860233))) (node (node (lf 110511187370119) (lf 14228676692) (lf 110511187370119) (lf 110511187370119)) (node (lf 1433647) (lf 112155286831134) (lf 1433647) (lf 1433647)) (node (lf 130305886871693) (lf 675614713043927048) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856946281) (lf 1153055656032239652) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79724123619464) (lf 9664200720) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702591025317) (lf 8265042165009354391606) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973385289) (lf 972854491231944716) (lf 5973385289) (lf 5973385289)) (node (lf 1693417238545760312) (lf 127555697705016) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 31338296188937) (lf 8855211858086892765208) (lf 31338296188937) (lf 31338296188937)) (node (lf 516157) (lf 16845488142) (lf 516157) (lf 516157)) (node (lf 1585320401457348640) (lf 9076626827968315326484) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3440941))) (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (node (lf 3825524745) (lf 13422362688) (lf 3825524745) (lf 3825524745)) (node (lf 12027628456416746422278) (lf 882806692436803640) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 59930564993069) (lf 1099005860212703264) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 7453250302387237781643) (lf 109964249595934) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071952929991475342) (lf 1080987063388209182) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7718215763) (lf 8560027915313891016712) (lf 7718215763) (lf 7718215763)) (node (lf 7852679251) (lf 118758396592166) (lf 7852679251) (lf 7852679251))) (node (node (lf 46732801155093) (lf 774698305040252944) (lf 46732801155093) (lf 46732801155093)) (node (lf 93694038668630720082395158) (lf 1135023662652096576) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311307448473) (lf 972855590743441422) (lf 119311307448473) (lf 119311307448473)) (node (lf 9445872513899808129212) (lf 127556503011396) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 972878684850667668) (lf 9297978751853001097240) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1466539) (lf 747682760361295894) (lf 1466539) (lf 1466539)) (node (lf 1990885) (lf 7969822184643240591382) (lf 1990885) (lf 1990885)) (lf 3522875))) (node (node (node (lf 13221666949) (lf 10939990040) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 131955086458956) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 1130538759554515012) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104396091621) (lf 11006246948) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 918828891447050372) (lf 100066497396790) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737416605713) (lf 954857684640317484) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974726248130400518164) (lf 1098953083654111240) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664576213) (lf 1044936275599491120) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 954862087250813060) (lf 1008885487811166224) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 7010591510958326464662) (lf 747682759421771784) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056415) (lf 101164599672846) (lf 2056415) (lf 2056415)) (node (lf 3449251) (lf 129756868477016) (lf 3449251) (lf 3449251))) (node (node (lf 35736342749201) (lf 12080021534) (lf 35736342749201) (lf 35736342749201)) (node (lf 16980091053) (lf 138001997414432) (lf 16980091053) (lf 16980091053)) (node (lf 7315693605) (lf 1062939679260966944) (lf 7315693605) (lf 7315693605)) (lf 3293511))) (node (node (node (lf 13355786375) (lf 12080144436) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416805) (lf 94563234840606) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262138234951729288) (lf 2097403) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129856700463) (lf 8560181053094384680996) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 95667176464522) (lf 123156241842254) (lf 95667176464522) (lf 95667176464522)) (node (lf 12282388627) (lf 1135002771931119662) (lf 12282388627) (lf 12282388627)) (node (lf 16577667271) (lf 8560262102494514708488) (lf 16577667271) (lf 16577667271)) (node (lf 16577880247) (lf 1108004263508508720) (lf 16577880247) (lf 16577880247))) (node (node (lf 18143619768341) (lf 116558433779736) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362543157) (lf 698136016963354636) (lf 4362543157) (lf 4362543157)) (node (lf 15101305037) (lf 1153052356020912142) (lf 15101305037) (lf 15101305037)) (node (lf 3408159) (lf 9076897081329353392216) (lf 3408159) (lf 3408159))) (node (node (lf 3557138469) (lf 11543363628) (lf 3557138469) (lf 3557138469)) (node (lf 96716463925156082222497824) (lf 1130512369127571492) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7449927751) (lf 134148203610144) (lf 7449927751) (lf 7449927751)) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3408241) (lf 1335429) (lf 1335429)) (node (lf 819750800901554310) (lf 116560312827956) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 97926681115943859833552900) (lf 140748629696550) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 131957033582820) (lf 1098987168514752544) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 110511187435657) (lf 15033983072) (lf 110511187435657) (lf 110511187435657)) (node (lf 61026049777679) (lf 131948912050206) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097464516) (lf 74770012176392) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1657386792662171696) (lf 1044926379994775590) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 9731948680) (lf 116557896908816) (lf 9731948680) (lf 9731948680)) (node (lf 6936804533563976614036) (lf 9298167919530025418806) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287234073) (lf 8560172032700990390284) (lf 53332287234073) (lf 53332287234073)) (node (lf 2072701) (lf 135252279214136) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252200188107194376) (lf 783709903281045528) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516139) (lf 698140415546802196) (lf 516139) (lf 516139)) (node (lf 141302345474265) (lf 9002902902068126203924) (lf 141302345474265) (lf 141302345474265)) (lf 3506479))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 3288637449) (lf 15033172032) (lf 3288637449) (lf 3288637449)) (node (lf 15503794375) (lf 16845832248) (lf 15503794375) (lf 15503794375)) (node (lf 59930162339885) (lf 747687701318516772) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 9887797121270329483268) (lf 123158389325854) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3288719405) (lf 8264925065921484406828) (lf 3288719405) (lf 3288719405)) (node (lf 16309199059) (lf 747672308155727880) (lf 16309199059) (lf 16309199059)) (node (lf 16577880275) (lf 134151559610406) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182981059645284720644) (lf 783705505234534416) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 93696104730989123407757334) (lf 8855446071655795523656) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761939) (lf 90169483231246) (lf 761939) (lf 761939)) (node (lf 210014103650366) (lf 17181474884) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 253979) (lf 1008889885857677336) (lf 253979) (lf 253979)) (node (lf 2056363) (lf 10403102742) (lf 2056363) (lf 2056363)) (node (lf 1990887) (lf 108861718052886) (lf 1990887) (lf 1990887)) (lf 3440961))) (node (node (node (lf 1006706695) (lf 89620398735384) (lf 1006706695) (lf 1006706695)) (node (lf 11745468587) (lf 16107044942) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 16846094424) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104396091565) (lf 1098968476816900132) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 43432789811215) (lf 109964249595968) (lf 43432789811215) (lf 43432789811215)) (node (lf 7583834161) (lf 819750793988456494) (lf 7583834161) (lf 7583834161)) (node (lf 134704738771093) (lf 101164197019656) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664461493) (lf 140749836845104) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 30238650343447) (lf 1080943082922950672) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651826838) (lf 1130504670667014152) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728667) (lf 8560172033800502018062) (lf 1728667) (lf 1728667)) (node (lf 3211529) (lf 17181638744) (lf 3211529) (lf 3211529))) (node (node (lf 53328528744465) (lf 13690830878) (lf 53328528744465) (lf 53328528744465)) (node (lf 4362592303) (lf 127553751547936) (lf 4362592303) (lf 4362592303)) (node (lf 16443580645) (lf 972868784883023904) (lf 16443580645) (lf 16443580645)) (lf 3490125))) (node (node (node (lf 11208417415) (lf 1335360) (lf 11208417415) (lf 11208417415)) (node (lf 90673421238059478307651620) (lf 1135001672419213342) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5302231115) (lf 76974940848136) (lf 5302231115) (lf 5302231115)) (node (lf 7449927727) (lf 129753378816036) (lf 7449927727) (lf 7449927727))) (node (node (lf 9346855575561) (lf 6346364587667236257808) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987412517) (lf 954862082686713908) (lf 64324987412517) (lf 64324987412517)) (node (lf 16577716423) (lf 78074720927756) (lf 16577716423) (lf 16577716423)) (node (lf 7986913369) (lf 140753461166128) (lf 7986913369) (lf 7986913369))) (node (node (lf 18143619768329) (lf 774702701744472088) (lf 18143619768329) (lf 18143619768329)) (node (lf 466997) (lf 85221546786828) (lf 466997) (lf 466997)) (node (lf 16980353229) (lf 81367081943060) (lf 16980353229) (lf 16980353229)) (lf 3522847)) (node (node (lf 99517413499013) (lf 138550008840236) (lf 99517413499013) (lf 99517413499013)) (node (lf 11806208975238511067168) (lf 1062939682415673380) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16577798375) (lf 12348489760) (lf 16577798375) (lf 16577798375)) (lf 3473761)))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 12214337590) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377247941) (lf 1269808) (lf 125908377247941) (lf 125908377247941)) (node (lf 131957033566408) (lf 15838576672) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 900803497552822404) (lf 16912769148) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 91277957943850287122169870) (lf 954875276826345502) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854107422429315212) (lf 972852292208558088) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 141303419363565) (lf 101166210285606) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3422740499) (lf 774698303697960976) (lf 3422740499) (lf 3422740499)) (node (lf 9002857884217955877012) (lf 954875276826345536) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272277) (lf 134149814779916) (lf 15101272277) (lf 15101272277)) (node (lf 1711436585126035516) (lf 9076770962947600744504) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 119307280507017) (lf 6715425574329711493144) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548467) (lf 1130504671472320532) (lf 1548467) (lf 1548467)) (node (lf 140752589668572) (lf 82466593570838) (lf 140752589668572) (lf 140752589668572)) (lf 3277107))) (node (node (node (lf 9463472261) (lf 3506559) (lf 9463472261) (lf 9463472261)) (node (lf 7046733833) (lf 13422411848) (lf 7046733833) (lf 7046733833)) (node (lf 48933166964805) (lf 1130537659237564472) (lf 48933166964805) (lf 48933166964805)) (node (lf 110016824881924623630434348) (lf 7969741127546529169444) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 95117487743109) (lf 878300895061114926) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362477615) (lf 7822230229749414133804) (lf 4362477615) (lf 4362477615)) (node (lf 1744981) (lf 8560036922513145774088) (lf 1744981) (lf 1744981)) (node (lf 8389566579) (lf 9003056034351061729318) (lf 8389566579) (lf 8389566579))) (node (node (lf 99516071190661) (lf 810727102998806544) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802505339063) (lf 698134917183275016) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765570287955020955674) (lf 91268994875406) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 17249042656) (lf 129755660517446) (lf 17249042656) (lf 17249042656))) (node (node (lf 18144022421519) (lf 918817892102406168) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362575925) (lf 90170355646496) (lf 4362575925) (lf 4362575925)) (node (lf 1925315) (lf 17181098006) (lf 1925315) (lf 1925315)) (lf 3547567))) (node (node (node (lf 1543626759) (lf 1597470) (lf 1543626759) (lf 1543626759)) (node (lf 15772016811) (lf 138552693194836) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 16846258284) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127393965) (lf 8560118002699601379364) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 25840603750407) (lf 13086867520) (lf 25840603750407) (lf 25840603750407)) (node (lf 1466419) (lf 1008901980485582894) (lf 1466419) (lf 1466419)) (node (lf 8117540287063797563540) (lf 107761266884616) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135041812513980596) (lf 140750776483888) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10268893331) (lf 94568200896536) (lf 10268893331) (lf 10268893331)) (node (lf 31339772813337) (lf 1130522262853320712) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810525) (lf 118756785979406) (lf 1810525) (lf 1810525)) (node (lf 3457297) (lf 135255500439656) (lf 3457297) (lf 3457297))) (node (node (lf 319523) (lf 16107044894) (lf 319523) (lf 319523)) (node (lf 4228309023) (lf 17181138976) (lf 4228309023) (lf 4228309023)) (node (lf 15906676933) (lf 101158828245024) (lf 15906676933) (lf 15906676933)) (lf 3539279))) (node (node (node (lf 1122313) (lf 13423370312) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 1080959575597105182) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053954476615417994) (lf 639585917098639368) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507192058031) (lf 17181212708) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 26939175854089) (lf 7526956208386795044880) (lf 26939175854089) (lf 26939175854089)) (node (lf 64324987297813) (lf 8265060178308352278580) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568621060246) (lf 9395503116) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 7986683961) (lf 107764488110136) (lf 7986683961) (lf 7986683961))) (node (node (lf 48929945346057) (lf 918817891967811608) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362543129) (lf 1062934733606715404) (lf 4362543129) (lf 4362543129)) (node (lf 6510338079) (lf 972858889278324756) (lf 6510338079) (lf 6510338079)) (lf 3211559)) (node (node (lf 1026915284114751620) (lf 109962840309806) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 614467) (lf 91269867372582) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 1098979471933243424) (lf 16040911047) (lf 16040911047)) (lf 3162467)))) (node (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 7046750245) (lf 116560447045686) (lf 7046750245) (lf 7046750245)) (node (lf 8412634141899923931268) (lf 138004547862576) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040943819) (lf 2097184) (lf 16040943819) (lf 16040943819))) (node (node (lf 9597722763) (lf 107214463729694) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 123151745400862) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322848423038629232654) (lf 738665108900970504) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 140753663541484) (lf 107763280150566) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14161207443) (lf 954842291477135376) (lf 14161207443) (lf 14161207443)) (node (lf 31339772796951) (lf 123151745400896) (lf 31339772796951) (lf 31339772796951)) (node (lf 15101272217) (lf 747675606019473422) (lf 15101272217) (lf 15101272217)) (node (lf 141304224719037) (lf 9076897063737167347768) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 119309428007061) (lf 7822230218754297856024) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564851) (lf 1044920335634071572) (lf 1564851) (lf 1564851)) (node (lf 843811) (lf 738672805482364950) (lf 843811) (lf 843811)) (lf 3424567))) (node (node (node (lf 10000375941) (lf 13087408144) (lf 10000375941) (lf 10000375941)) (node (lf 7046897673) (lf 138551887888456) (lf 7046897673) (lf 7046897673)) (node (lf 48933166964745) (lf 16845930564) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507057873069) (lf 9076545771971115532324) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 774698310208405636) (lf 98966985769012) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62126769446959) (lf 1008900880973955116) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327403610133) (lf 9127198728) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389566517) (lf 1153055656166457382) (lf 8389566517) (lf 8389566517))) (node (node (lf 954846693886673028) (lf 8264961079325340647440) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135801968418983) (lf 1130485978969063432) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056413) (lf 1044913185855242254) (lf 2056413) (lf 2056413)) (node (lf 3187075) (lf 17181491270) (lf 3187075) (lf 3187075))) (node (node (lf 86441664369572064459407374) (lf 1134990677303214104) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8389107765) (lf 101165472088096) (lf 8389107765) (lf 8389107765)) (node (lf 8929278100447367282850) (lf 828752495148040224) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162439))) (node (node (node (lf 4765048839) (lf 11677319203) (lf 4765048839) (lf 4765048839)) (node (lf 26941055131661) (lf 783720896249823262) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107668906121) (lf 16846323828) (lf 128107668906121) (lf 128107668906121)) (node (lf 9298226494919463764140) (lf 7305793448880598712356) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 81605370723237347941498886) (lf 131952334995520) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 92487031301390908245950482) (lf 8265060175009817395246) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14564352199) (lf 129751499767816) (lf 14564352199) (lf 14564352199)) (node (lf 2023543) (lf 15972810800) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 10201071640) (lf 12282159251) (lf 12282159251)) (node (lf 4362543159) (lf 1130534357481406472) (lf 4362543159) (lf 4362543159)) (node (lf 6241820749) (lf 134149948997646) (lf 6241820749) (lf 6241820749)) (node (lf 3277079) (lf 17181868148) (lf 3277079) (lf 3277079))) (node (node (lf 1368227) (lf 100067101294636) (lf 1368227) (lf 1368227)) (node (lf 516127) (lf 137999715532836) (lf 516127) (lf 516127)) (node (lf 15369543845) (lf 118753161773088) (lf 15369543845) (lf 15369543845)) (lf 3211609))) (node (node (node (lf 4899151881) (lf 639043) (lf 4899151881) (lf 4899151881)) (node (lf 1062944631225090188) (lf 1135006070465789982) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12249052438445024641036) (lf 666607513789169672) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 131957436268718) (lf 8781695104366632828964) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 26940249612301) (lf 94567664025616) (lf 26940249612301) (lf 26940249612301)) (node (lf 101716973740197) (lf 9298167918430513791028) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 7969732107153134878732) (lf 1777753) (lf 1777753)) (node (lf 7047159865) (lf 7969885253729721565240) (lf 7047159865) (lf 7047159865))) (node (node (lf 48930482233365) (lf 6420241640352802766872) (lf 48930482233365) (lf 48930482233365)) (node (lf 101717040857240) (lf 747682759824424974) (lf 101717040857240) (lf 101717040857240)) (node (lf 1843423) (lf 140747420860436) (lf 1843423) (lf 1843423)) (lf 3375401)) (node (node (lf 3691372583) (lf 123156980039726) (lf 3691372583) (lf 3691372583)) (node (lf 1663171) (lf 882796796832153638) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 13153894432) (lf 15503777959) (lf 15503777959)) (lf 3342691))))))
set_option maxRecDepth 524288 in
private def p28393 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f9c3bd509d82ca066c6bd8115210d426e2a2848ea13316d434144e589ca13842aa5091a1221df284bc1891b8142566e081011c8d196e32d85b50da9424e1f985c909761032848c7a90f9210aa812cee71a5d13ee1fe8451204913e627c854309f5423e0398fdca11b146c25684f6a0f70fcc02e8439210a41ec0a9508b8bb6132c813468187f61a02844c16f1b81421e1fa842b02a241ee83d87c4a10b17a42155083832e0d3e0318096869b0d341cf834e818700dc08280c289b712b426d50818b9e184a83fc8150ea941f6006800902c541ee404875ea0f3117c04c431980da10ca18ac319072e0c5283bc56520eb15fc2c94fc980e63f22839d07315e60f04558507387760edc1dc8abaa0e341bc6b881831be141be0c0818d1aed41b61b39066a0d7077402081f2a0d30f442bb900ca0cf0de41ba8998a0cb41946bb8df102d63672832d0651ae205e46b45065830a05b46cc5063823604f236ec5650a46164a36cc6dd0b4e1b62830c5690e62165a3c4c8130f11417e35f86c3164d417639a8598a0b7177c0fd5059813e02fa82bc6830d3941562b48734a0a70cdc19983b2a0a30f841a3504f8b46169433d504d831605fc6c0504b8a06259a682cd051eaa3d1437e8f069a0b34147a586fb1e09341637f86f91e1933be6828cef01fe34f2061c09f018541263848736a08f1aac36d46879dba3b7c3438eda901f199c407459b87f615942b384228b33166c29c85988f4f20e41c987b70f4d411619588330f3f20643cf504384fa0a1412880c0a0831bac1a284f4a0130cf427a4727a0121c9a81fd03f039a071c4aa503f92be07044e54d0581f203c4682503d813e0302257c4af0d653b9e04f80e49d8b3b14773503b83c2094401250398dda317281bc5ed0cf110a61fa84289ecf3d9c37d86f91e2d3d9e78f86ff1ecd40d61fa805f085540ce17083b2a0631bc43778f1292a7077c2fc85be92770264030810c9273254c49d86bd1271254e35f86c312a540be3df881d0e9940b600a801b01c940ae62f8ba18dda318a178cc3705e22e82814c4c3104e1f7640c87dca04f0fec22d9025807a1082357c5bf0e161abc2aa502388b21832411c5ed0c1d205e1e783e88e8b208c3a287eb0b091d1e3a38816a0430fcc2054dd1903a1efa6ddd0211b76374410c8dc49b7708c41128dbaa04336f46f0821f1b95407e51389cd0386258280ec06301252e7e07d81011a092d660bd816f030e35aa59ecbcf173e05ec0b38b5900c62ec259dd01d167a059c59d501d82f605bc5c7501b99ee03cc69250198da21c9280bc11b027d0326237855b08fd0316062800b019140368068584a02b06bc1eb814f0375404e0d783db01b606f27a6c3cf1e991b1e36686c70b7d40461e086310e2d403e2c3900d87da402e3f887f30f65203e2b18629101d40260e781c912a91c9e4b481cd145d051e2b787268283050400681468137077401d85dd060e07e204cc09b00120262803c047083940162c390038e5e40067bb87e88ec720643b14ee79dc63b1c37b8eea9d8b400476286f51dcd400637f86f31d993ffe2e8841a9ffb077c19c82149ff717cc10a4ff985d20eca7fbc56b09293d5e17083489e9b0eec1f64f0f9e9a3c1478386f31e1d3d367a68f450dee3d5a7a6c6ff0dea3d327fac3c5078e07ea7f9c3fb03ba01240124ff18bae12242114fef849e09ea5c6c81f0eb12e2e5c68b8b0aa93fb62ef8049083d3fae3f387bc9fd317c47f140a7836a029a7f3c0a501c93f8e1fe843288cf077c2334fdd87fa3f8a233c2150be617fc23347659fba1d927c6c66105511dae3a4876a8fab3e343ea4fe58c3619e27f1c5ff08653f862fe82149fbf046c0b14fdd905e1fa209cc133027200927edc24f05513f662b584d69faf3f1c2c3421783be17fc10b47d1905e1f42401c81510053f562b48a489fa71aac36a4fd18ace12427e7c569078a3f3638487269f97207c3dd4fc98bfe08523a4c7490fa91e1641287849f8f3e043f54fc5836a0392416c6bf077e1c52347c80d0d1d1e66416882f0f313f0e12782a49f83168c37546178c2e1be437d8df08c2f37cc37e8e208c2b18542d186169bef37dc71186ff1c4d3efe2d785b50cf13ef62d185a50cf13eee2bc8f869f7317d43754fb78d222036416882f101920463a488109f6b3ddc41042ad86a20e9c1564fb383c2078c1d94faf9f5e0faa7d8c24f05013ebe7b7872e9ee7198c7b94fad88e615527d5c709078e195c3944fa98c0a1a427d3c6ef0dda38827d2c061012a3e8e00580e49f4301a407247f7879a1fda7cfcf9107d53e767c883e88f3720943cd4f9b87fe10042aa4f99817a07bc1414f9785c23e4a7cac3bb147d3e4e12783c307653e467c087ac9f1f0f0c14047f785b20caa340c5db084119fe33f85ad0d0103a60678f7a81cf039c00980e88f6b20e41f4874b8e961ed23c8c74b0f211cfe39f87f70b413e3640988349f171cbc14b88350f1b204c3c64f898afa1cba7c3c6630e5d1e2e417878a9f0b046c0124f83895a1362407c68f0e2e203c7c0c82510453dfe3d58f7d905e1d927bdc57b035e198c1ef872f037a3de641b876d8fe61db27bbc82f10593dd61e1827c9ee70f4c2bc872f1ee30fb47b7c82d105e1eaa1f8c5730b0d0fbe1f8838707dd3db60d7857707a206ea2c5c471091d16262c5852d0b11) (q (ReplayFast.packedGroup 6 0x17ac02f83f508561f043e3881f0fce1d4c3bd80af063641f2057c5eb00be075c102828b055e39c485a80ae825704ac22f8e6b02e63702095c165012e00e402ecd7b02ce3702002ce6d00a6328c14f8e63000a117c22e8e6b1cc217a40168195012200e401b8d7b19fa12f447d84db095a173c26b85390ad613cc47b85ef08f642f4307402d9cd6014c6518e6307ea368402e802d0bd610ac3e0881f0eb204ac048802700721fe46bd412b87ea017421587c1103e1d640cd8d7b022a00cc09545e99cda014c6518e63053e001422e8e6108be39ac04785e90f8a391c85b8e350bd6017c67e802f07ea208c1c082ed0eaa0c24739842b1f96424a3aac5eb00be33f401783f50eaa35ea411c05f067a037473a828b214e39c43e0881f0f76424c7398e770b9e1a6441147c59cda014c6518e63053e001422e8e610bd233f4017808b011e117c73583f51b42017401685eb08561f043e2881f10121eec3ac875f212639cc5f58d7b06120e0418d8153022604f25f5c02f0ff30454095c4bd025500b67368e3503be17cc01645e99cc60a7c002808f08ba398422f8e6b020a391c6e08d2f00b217a471a85eb0512000c6d080dd07020bb43fc8fdf1af51fe602c83f500661d5625e842b0f82207c3ac812e81bb17ac0eb831b067a081473a877d2142429a001c05907ea06dc21590870f86000c40a875501b917a60ef85f31ffa00b610a833b09f1001648480051b4206544b04005800a38d42f5805f0bd233f44b083f50342066c0448e6b1af60454016842b0f82207c3ac812b096e12fc25e8e731cc2173c210c3fb084117a601b8105012e370469781b72139001630a83f503be17cc7fe82150c2642046d0831b067617042e68e7300ba39d473786a50bd242143e087c5103e20243fc875f02a600148548e76853f395414f8beb20fd42d623d86951cdd41fe0b28097007235ec0be8dc097d7117c735818b1b8113462758e74853f395414f85c109a2117c22e8e6b1cc225062e289411cdd037e06f907f0f85250637b8e771cea1a6c54244d18c2617cc1a0429f9caa0a7c6d084d1128243ca542c5ef0c1d250622f8e6b0f27077c2f990c70429134687981df0be6085430983450b9e39d4205c6f11ce50a7e72a829f21e50d0671a90f11ca90b561d382a2853f398c02e8a8519fa39541fa81df0be643ac10a82131cc20c6c16a845f1cd642546bd829f1cd617cc6e08e4707ca398467e86fd0dee39cc73a8e770b9e1aac268860f0d3639bc24c847b12810a7e73183f521d6398418d805d08be39ac84a8d7b007233f4017808f021a0fd418d805d212a35ec5f58be905360a7c73885e7218210ac1a087c10f8a207c40487bb0ebe10348498153096e39cc089830b02850b568758e61005e17cc0ef8213050e0fd430a86130d0a1734737847b08161ef43f387931c8e09a485a82d4950b395454290f39c6a43c61108e46950b39540ef85f3042a2a1422f8e6b21e23684863c345218d43c67318a8508be39ac2f981df04260a1c72a90f1204b01741fa86fd1ce639dc2e7860f0d0a1a6c34c8e6f1ce2179c30c842b0f8e1f9c405867309364092878cdc11caa023c0828e471a5e0f940db8972950b17cc0ef8215006e395404a8613020a173c7238dc11a5e39cc1f28a851b420d143788e74950b06dc54250ef87320a8a876c5e7215543ae2f990e988ba435a84ac033097a045420681530f7220743ad4053a12a014a86ac3fb00864352873c30307090c0618183010765439630c8634a1c70c240a050e18c1e18542e88462a1bf04540a950c1a18239d286ec5b10b66009284fd09f0f8d436e07a8dc0a1ab123420f50d3891612142aa44ed89da1552865c4c11ce5014e7368053219e17040ef85f3042a183c309831b219639d48648e551ffa36848698e610b8a42f685e8e6ea1a711642278e6b0f7e398a865c5f321a5430637b8e5486830cfc1a083b280a7014c73647bf82ee17a43df405380a6430485cc5f3219d425e40f87f90b41411e0ef821480a7433c86590b900a643647308e6b0be239bc0ef8215218e0c6c72a8ffd21aa3682029d0d91cc200ac73590db1c6a014c1138e55208e1eec40f874f212e020286dc5f121a7077c8698214a1b317c422790d78ba2184a86ac17700a20fcc01580810e9e1d3440f881d0f761d6c849840b081a054c739847b096e12f40898cfd1af600fc1848144a1a70cec868d0c91ca942e685c90cb9cc6432472a90cb219f38d4866c2231c8d1efe02a83f508561efc3e2881d10121d343af90cca19701541fa81df0be63ff410a8da106360cec73a90850f7e1f1440e88090e9a1d7c8658e6b02ee4336040800102a5432e02a90af21120202864c2391c8d43062e690c0a18f1bdc73a50c586760852861c6951fc942b61fd90aca1230fd484850c1a17a183a85fc6ab0e361b5285ec69b1ced42ee1458e46a08f0fcc015840d212612f48238e73061235ea823c02b081a424c25b8e730b9e411a38ec71f0dad1346268871d0da942e62f883fd08a610ca856c047215942a62d08699215142de2f98ffca16b0f946e050b387ea10aa857c027005600a485750b18bda1a0a857cd7b1cc213341fd85d1215b116421050ab9ce21a6473b50a98c3239c2853c3f52109429600480190bb6132c21050a3899a04fa7e5cfcb0f8142863d487c8a13f) (ReplayFast.packedGroup 6 0x10ce1fd8fec850b15bc7d5427f9f460242089c4ad09e5000e0018740800b09fc1cc82848007001408980031cd5044e0028759028610ca02ec4511fc5000e02e800302261d5471a44d18bee3f8a089c45500ce3f7202ece4700061de402e84d11caa044c0b2874e89a3017400186ff09a239aa02ec1131b42017472380030eee1de61128e348eef0014089816500061ddc72a81431cea1bb43798e731cd6133c87147778476000a3b0c091007a11823a9c5d721a918d61f08f968227001400181131cd61bfc3798e551cea1d640a1c06500bd044e0898758822b1ea43be4113800a04540ce80391cc6000c03287531b4218d472a805f068239d422d86ed1cc239cc26783090702050c18d811320f51d4e001875309a239523afc47309291d6e2fa90991f71045608a87599c6a000c3aac2251c8d167e01e845b210504563a08003000a019402f8e750b3e00143a081a100ca017c73a8d7b0006398c3768e73211639843a98da1022a41ec18d83828ea700140d0874f86720e0a3a6c5752009134637a84d0868b077c1a28fe08e83395431ac0030476391a2e0c1df067617f4108459f8de639aa02fc1df00bd10361f9840c89db0f141d94005800a391a275c5d5217d10ce00186f31ce900160028ca280bf17f48624053808e405a002c23d000739b400285f107fa000c21a805300be328a029d0cd00a510b627784ec885310d47f140539cda00142f883fd000610d40298e34881715ac26c433f87fa017e033843280a701cc2194005800a013473183f51cda017c651806300ca01846d08e351a5e075c2f5833f0bda17bc7388e75051e126c1928052867f391c02f8ca31cda000c73184350c2617347378615000a018469780651c6a013485582890bd60fd424d833f100e20543e1842c867f126c30c86890ce5017e73690b90816398a029c205213e10b2002ce63000610d4736800500a639ac21f8437067e328c7308e35007a43a40eb805f0bd6025c2f685ef02ca06540cd8e711cea36846bd8115064a054c3af88090ef242ec102405387ea000c21a8e6d1c8e10a40d086150682025c3428d7b007a00dc7308cfd00a617842f985ed0bde38d47388e7503ae0a2c02f86e5040a1ddc40f8801217a10ae13485c508f64392029c003086a39b430a86850c2617042e68e6f04d211ec02987bd0fce201431a8619215510a67238e6d194610a42f982231c6910a6651840b9cda000c21a843b21ae3982002c0051cc50d060ce8039012d08562e8821480a7174473085c100a600cc207400586820cfc0028e6a867f000c736843f086e328c8758e60800b3954736833f1b42001473685f31caa000c21a90d1194643ac30990811cc217347398e6f0816025c01c80371af60c5467e805305ea11ec0b5899f0852266a205ce731b4234bc72a819d1b8235ec18a81b700a60bd428d8a7a800b39b472a8005067f13ac73a833f0b9e102a19fce6d0be6000c21a8612842b1334856402d905e1e841c940059cda17cc72a8003086a001473a9081081500167238e6d0be6077c72a8003086a00148758613042608548408e610b9a0a6c19f8e731cde00b401c80371af60c5467e827f00a60bd423d826915662adc214c56b093100b673685cd1cde39cc2d48e471caa000c21a8be9012a025c08280e1033a33f413f80251af60c54134812100a60bd42588ab6800b395411c8ca2800700140018067194601cc8674003800a39b4731802d00ca38d40308d2f1c8e0a242f580631b4201346e080f9085239ac0b980028853391c6978da1051217ac0eb845f2122081418d83251cea109e2f7829f8c26169c375402d9cda00b4002428787860c5a016c02d1c6a391c1118ca280a717442e790cb1cc100b6651802d009a005c037806b00a601bc6d082871cd601ac697802d1cc6436c1c1831b06761efc73a428780de3684844802d215e01ac6978e63009a436c1fa80810ea21ea43e490851cea0cec1c140539a5e36842f98ca31cc6014c87090db1b42328c69780531cd605942f98dc1021e0a7c18d8211050e43b4001429f9b4234bc6e081b70f7e39d419d891a80a70594857819f1b8235ec07a811500a60202016c02d00ca0d020a8c7a90ec104ae2f3849b0851014e3a6881d0eb61d443d487c90e9e207c3a083f508560544213859f01aa001a016ce552192328a002ce6d00a6328c06e800501da014c651829f1cda014c6518005025603b40b2819503421d4c04a845d00591d4e0298ca31cda0014095819503420594076803d005b00b4730412b81da04ac14fc29f012117a635586ea8257398c2f4845f08ba04ac0c88e551cd639846bd87931c6a17ac02f84bd00660fd421587c1103e1eec3a9840c825739542f4845f21e6370472a8da11cc639ac2f981df04260a1c076902502551d4e2e089408bd303b46e08095006e04ae0958cfc853f00dc67e8dc1025703fc723400580a6328c736800501bb0ff42f88457086502be0ef8fc8804f077c7fd40059cc6014c6518e6d053e00140b2812b1b4242dc71a802708be11747358e6101ba024401c80af1af503762f5805f02ca0fd40458dc102fe35ec08d842b0f82207c3dd80dd19fa00bc8498e730612418a06ec05f020a391c697828901ba058a013c12b1b42059401340af82fe3702013d0b71c6a18547238097006e33f401e8e61004e))) (q (q (ReplayFast.packedGroup 6 0x3c3287bc367076e43da7cec5d708413ade75b8a189cef3e7438a4331a1da407c1988e77071243c42ab8565147244442b48a3ea2231af438a910f90423ddc885c57d20ed418e2b0870320c61c5273bca2706620d4c73b83c31d6f147c8858eb6a21b0fa4884cf910e2d3ade51e81c7121241742b491090b2628d42a286571d6d442e1eb90c5147e3e542be86e520ee20cc41c879f0e8e1d2c19483e9044a1c043dd86bd147139de73b8330a21328dc237857b07ae1b94331872d106620d43cf8749065606dc25051078cc61a3a882c54b092911f6237847ca2071e7c3b451018a3e1662862c569218939f62ed841e99db01ac15446c5a0fe1c02198d0ed0662407c51383c707860ed41a983d1143228fc50486bf0d8a181451e90f514721b6487890b7104220ac7bb874b07d208c411e8e7d0b1e06846764e7d8c020f1c51f83c314121afc2be872f0e5a1984379869d04ea39f287ac56521e93ade05d84948d8b1b143dd8a388d8b28fc50486bf06a642dc87888270a7614e43a387070e0213fc36f815d09ed0cc68768353203e440429f85410aae15942b48a2707a23e5450c8a39147e0dec50486d90d8a1c54413882b0f3a1d2c1f482b713ee093c1f083b305ae0cc417d82a50462086475b87e31d7d440687690f1203d43fe2588120a1fb087474750fb840e038c15150c58e62431287bc3d1146e15ec87b90f98e62166287bca3d059e0fa43d58f771f0d43d62929074a1e73e0438a50f18a3e41d2876ca27039628ea872c57b01b606fa871c60505a21a4a870c4ad09e9436e0ff8328a1ab15fc28f8594a1a3020c07550cf88de1282866c7f90929432e09d8312a19301ac01250c780c203aa862c64f1f99430e41487c70b0543061b286e520ee1af42859084a17f0434088827b217b018482d50bb8ca242e605d8280a16f158441650b586121b62347c68f0e5d42be3b584a0a15b0f7c39690ab9ef206f2854c7d5093942862bc909f88de424a84ec6710e5d426641890959f0220b2849c72f0faa1282848c317074e09f2844c5610d7a1c52843cfb50e294216381907f8e8e20ca83dc7a9106d130e3ee84c2a0f315e483bc3d90dca1cb2837c57f0a2e1652834c7910fad418e3a38826a0b700ec04b50418bf60cfa818c5dd03e940be23b8554a04b136426a80470fcd408e02281f2a03b052436f834aa0331d2424f50138ba607d2803c8f911e2036c47650058ba63ffe01d81f69f0b01a47c244ed85c213b26bdc06d09a120562608814805300a42228d7a9ffb01040fb4fcb8bbe3f2a7d5c0451f553fee00481f89feb00fc0a24ff18bbe01246514fed80de3ff209ec01502793f8602285dd061a07e27efc04308393f762ef804908453f562da85a50db53f2e024842089c7138c26f85549f9313343bd47f3808e1fca7d5c5d3060a07e27d1c0711fd111c623886209f2f0b841a54f6d8be2113c8404e7786360df273ac5ff042539ce81780809ce3065c80e4e6f80760252736c45f0076420a735c5dd03f1398e17083e10695398629c84f69cab168c7f14e4787863ec271ac0bb092537de09d8f829b83055c0904cfd8076019467e4da18ba607da2a1c5430b2535ee25e840c9a5f00ec0024cfd8be6174c651d047042607e431a81f697d7177c0fc4be98bbe07da5f3c063032a02425f2c03b03e5037603380dc893300f422e80948927124c29e84989567194434e40df8b0a1e8c3f5405980b204ac14680de933f0b84187499b8bfa084a4a0c2570b7d1c7e38f86d889a7134c211491b8b5a196247bc5ed218520be2e6860e904b18d41c148238aca135a40fc567091d207601b810c903304d409048158b921032409c39506a1202601e88078ba2107a400c065012d1ffe2f786128ffb08ec6de47e18fc2395c71882251c851fee2b384910ff315142c947f785923dca3f9c4d30d011fc65f28be70aa90ab61f082ac8fcf175c20f47e587c20d223f1c6990c291f863f08e4b044238e23f0c229047638ba3edc16d21291f662fe90408f9f072c83446178c2e37da215c68908551f363769030830f061c83747cb8e1240620f6c5d1204506f60d781bc83ab07540f6440f87e6103a3dbc3550fed06fe0d781be837706bc0dd41b9835e06e2102c1d704091dbe3db876e8f8f1fcc3f847a98fe61f3a3a8c7a90ea11e5e3f38796800f1f9c00347c58fce1f1a3e1c8130f951e0e40987828eaf204c3ab479d90321e723c0c8190f011e8e41287a28f2b20943ca47c1904a1f323d2c82f0f491d0e40487428957207c25542df903e0b7a2d0c7ff0b411efe3fe85a08f7b1fec2d045378fca14da3d2c7e10a6d1e8e3f1853689571f6425547978fb612aa1c9c7a507251e563d1839285bf1e5416f47438f2e0b7a003c743000d196e38d85d50cb504ae02c812a8f77145c83b47a1834241e218cc3fd06311e4e0ee905a895f1c2c25741478e12051a3bec57b20251dee1fd90068ef307747fa477787f63fc23acc3fb1ffd1d562b38fd4824306cc09046b38e161aca109c1df042508460ef821088ef0ffc23b474f83963db20fdc1dd03f507e60ee81f883eb07740fa41f783ba07da107c1df041d10761fd841c88470fec21146218e1a1882392c7090e491c8e384872283e707740f947298e121ca220fc3fb083d106e1fd841a868b01bc1a2474180de42da10bc073042d) (ReplayFast.packedGroup 6 0x2f6c60b4b6991fa072c4884b6797762f3c1128bb8966f06cc851485d8afa442c7bc9014905f08e45fd467d81c619f2079c0f300b220bc5b780fb01e22d2c0308b80905f040407f80f9166e01845b340f380b22eec5b480f301fa2df40308b40892f45744a3409d8b5216ac0124059892e016486e809d105e305c42e823b185a017c04d903918c121765b98c1680b3217404e882f03be305c0d981b518a201641fe802500762dce118800280b321746288c59013a20bc0ef8fc5187a2dcc60b81b3036a312421c8059170a03945e482ab0116023c012917f90ae45f642481c310e52dae01d8b6aa14f023c309485d875a0e8c41785f3013a084c154854103be06cc2a481b501ca2174045845f004a164c853517b8d36183a853c857111e21cc0e58bc890bb20bc2f9885c976f2edc1168bbe9f8b06cc0da83fb007a009262ec45f0c252e6e0ee803b004920be601809d182e06cc2a0854f036a089410c822118a2000c61681dd1fe600ec7d5809b004a30f45cd8c5d09ba1304443409d982e0eb41d181b5105e2d4c6248fc522f6316404e82a5180603ac145810b170a126c497409da14e31442f9917b075a0e8c109809d055145ee24b90a721bb23dc628482fa14e314424b882f0d363192417d0dd0bfe20bc24b51798ffe13da86ecb532167305c1118c029e1b0fc478687e8a14f305c11e8b529f8b03f45b9409d82223f1202cc09d01e6126c02c4e738bee3f92621c0552165186e30d8952984f087c5ee4bff86761baa5f7ce73214d2f8e0f7827a973306cc0da90dc96870a3c5fb480b9016183a42ec4970b9a184a405c69b1845125e60b8c5507360eb4140885d16862d4c5b98269007a00e424b880b17322f0c07f88ff0112255c10c822d0462059c5ff8c2718861d045d544978a82154c01e849717dd2d0e5a18b7297b708f46284b43845e09a41cd83ad050206cc0da80031fe615042a9849716852d464028feb20412d0e5ed89e49017202c024803d1685202e5a8803b17c51f163e2880aa1db0ce483e50df8aee4582605c05102d2437a603c5f304252fbe134847b13c92e2e5c5828d051230325c5c5530a9215042a78b7f05162e2a42ec85d182d2dae0d981b517dd22d610c800290bb22d41cd83ad050206cc0da885d04ce09a45b58bef83ee07742d4802490bb0e6c1d6828110b92fb61e883ea97b745e45b9485d836606d442c885d00492d1e5ed8219045e2d1a5edcbdb04462d0a5bbcb77046208945ed4b7797da086460348b5836606d45bb88b5004a07745f7826507360eb41408858916b0e6c1d68281116a302c876821917dd43b62d481f6916b06cc0da81df004a16a445a8b7721da07dc5f750ed84ca217245ad0ed0a82154c1fd849704ce22d45b983fb22f311ec61e50ed8b5243b4134885ca1db07dc5b547cb8ada0f143e54ff18bfe01cc7f841d383a643b2324c63d0c9216fa8bbc55d1f3e1c5a30fc70d0c3e15528bac64d0ade12b428c841122ca13542c586c6a2e712b428c84d6a2e3095415446478ab644c231dc6470c7616fa8b7c6c90d9e16fa8b6c575224240042c242b384920344159516b8b5e168c36d42b385660f743388f8aa2d3072406781bd22cf1d942c44103858601f408151658c1210bc23051638a96151427b5161837a457e3b28584a2bb241c876c1c91395407e7938cdd08763cd2155c2ab203d0cc630e84768557273419890ec854f0aac1d082a6a023156c80850c38ab6430c808515b81520422888c64d091d0cc64e68331222145660ad81aaa223289c4f191110a3e0ee41e88a3721f228f41648eb7223b447441c5111944e0f448ac857d222220847bb872d0dbe45262bf851f02ba45242c95111944e28fc4f183b9211244428acc9e31432442c5138a1906be0ee41e888390e960b041f45157859244b28aacf6f0e59454e2b390f0a2a317f4108514f8aba20b28a6c4b50241452e01c8094a29314ec27b514780d6083a349c605058a1a4a7c4c3df1f110bf61de81e706de0bf2834c5d903ed0a5e14b9069094145162b187168f4f1b9416c87a70e590be612e82f8a2873ddc75b8a36a2831c0c83f872c9f1b032c7c6513da27a0a5a89fc5d903e944f63b6878ea0df07fc14845358aca41ba240c4810a6a160a89dc39105f544e62ac85030b0544de3758eeaa26b158c80851338722097417d513188de1202897c57f0b2d44b61e986630af21a3a895c20720a13da636c8f68a253192c31fc63f0b7d449e0448110a24b0f4c39643318662273240dc7c71035448e7bb91218aea41da87bc6e50e050cc61988a26a18b0f1c8624f958ace164a7c3c0b71f293c367bb8eb78af60f7c7c343318662407c8768f0d0a3e3adc50486bf21ee28fa88cc367059e0fa275bd0ed0a3e1ad475b8a390d7a446451f511f8ad2164a75bc375078643b409d831305ae0b8475b4f0da1da407c28f8f0ca23b1d2c88bc37507d143d6332872e9f2b02c40124f0d87a2407c8768f0d1412445c51b83c3223643147ca90f4a237166439a91198ad241d287ac3c3218a28fc87a8a390ac21c544108f7720ea1cbc83b853f0a8219c450c863513ed445e2bd8a369e1b43b480f8f0d2221445605d86572199444e2a28494a22343d451c4f0da1da0cc488883c71e1944461b59111218a3c32888ca3d0c2a0b3c3028ec69e1b0dac25b82ed0db2)) (q (ReplayFast.packedGroup 6 0xe9c1cc83ad128144ce17286b2a22b0c44189804503ed441e2b18a449947093c1e18fc30552391c13e81df013e01ac81c81ef19463e4c2d890f585c6009286ec3c31f263ecc17285bea1931df41ed913c983704ec60d50bf808611aa4a0cfb312820eca859c3d1079a2a0a856c0411b41406e3d68f679f020c7273ac06b208d38b680d8ddc9a7f0b941d94d3587f60ff42304ced819a06f2141c283062d31de1d98fb304a616fa17fc3c305fd2b9663b8ae5019e29d20f8c1f1000931de06680d1153d316647390149893010c2114c3d8daa38b261ac065041d30b61c88292985710442474c27819e15ec0de4c2183de001260dc4110a4e136a60bcbd70c690bfe13e82ff076530561bb8dfa9823094c2384c0f8e960faa606c74b07d9300e129862098030ddc1f54bfb8a96123a5fbc62922890a0e1d3828297eb0f0c0f88be9849e09f25eec6750cee16fa5e6c3bb22ed2f162b9916897870ef48994bb98ad244525dbc3dd21e92dae0e08b6a967b2cf462842b38af20aca5c7c57d21591e5e1fc879689570fe4255474383b61d0a16fc1db05bd20562be8b8e806700cc40a4bb58ba607e2339c49b0d12179c14686190ce52ece7b386ed0dea1bcc78a41fb8bb207ea269c5db09a52ec61fe8e74975b01245f4480988ba20223c9c0490f252eae1ef8f7d1eee15f45c781bb0dbe052427b4ba98ab6161a5d3d13b04d92e962ba91068ea710cc3a9827a972b15f4410882b1efa3ddc3a581bd1f120a347a64b8f87be1cb2190c57d1efa3ddc0dd83210e592e2e2ba8584970b0ddc1f74b8386b60fba5c0c58516ff40043964489a016161a1c9c2a50552027c864431d877642220a3c657028d0a461e682b104920f9c1c9831d052107ee020827703f50cbe24184890aa90cb6197838d06592dee2ec827503ed134e02384d296df2dbc5bd823d045634d25bdcd3f044634e25b7cc7518ee089463d482f836606d44174b6b838a24425b3c0091fc52d968528fe2969701a40754b4780c22e3a5a1cbc3179a10dc5e24b3d989210e461e493b8396255247bcc3d0876312246ac903024e23aa417c1dd00820092405cfd70e2d18fe62a854f8a9e2dbc24b8b528a9f23dc24b8b530a9e18fc6108239186918fe24b880b0c222d4c2a780590c7e01cc49d806b11aa126c417493b982a08e461548d5970608e45c0482f9016184402c849716a6153c31f806b01e6042c486454f8a9e125c5a988f7127642ca2a7c54f092e202c3088b5300b201bc038806911ee303446a882f182a088c60048d59702088c5bf482f80b201a41d1806f075a0a8c079849b105e2e2c5a1482f820e24ba2a7c80b0c22016424b83ad0746153c2f885f30bda01d415288d48c7f18fc4178bf68c7f088c1138c108a9f202c3088059001236842e681f90032125c5a983a30752153c1a5863f0c1e1a6c607463f875a0e8c035821111ee0aa22a7c1dd0b9a0ea42a783070d6618fc307461180821842405c497115e17cc4058b3716c9202e24b88af101617cc5fa8b378b9a45ea405c5f30b9a08bc405493b875a0e8c2e08ced00bd22be5a38bf717ba08745a548a9808e2cda3f8c60705551a560ae81a6892f125c032893b180630b41108c168c23176413b81f6892f1fc42a4854100b200dc24b8097012210d4308851d0b2518465fd8553915e215a24bc059006e02745cc8b6b0fe206cc2a48541036a2cf401281df16ce125c04a8611171e1a6c34a85971fd222a42a98b850936316224bc45f092d2cf63f8854110ae43c4457c8730396223a2a9c93b0aa630aa24bc1b30a9215040da808f0b26125c5ca888b004a2e6c45747f18fe22ee4032893b177601645b58bb68fe324ec5df82211775154e2a985490a82153c60a8059045a2dac3f8493b8a92153c49d81a1032a2cf45bd805f09ed2e6e0e38872972b074c24b4b7b927606540d085490a9e2dec5ca85cd08ae45e25cacb3d16f60ff45cd8b66971f041402c4b7b927606542a4854f034213d259ec93b0342065403385490a9e13d249dc3ad074615042a7893b172a0184032806700c60a8c5d38ba916f62eb4112821905122ec45d288f7200a3eac04d8bb3167a2e3c5da84dd09362eac5d7c4c115c52e5649d81b300b200dc04b8b9916d6306c5d78163067a2e5260dcb671fda2e945d4823117612dae13b8b6a972b15242a7845708be13ca49dc93b001200dc02c4b7da07e23aa04ec1b3036a027249dc93b02920e8c1d48b7d00ca019c5b385cd22ba117c3ff835107052df649d8097012201640828b7d16ce115c22f915c96fb2e641d683a304260aa40018c17046243725b3cb771836309c5fb493b8bb207e449d81f6967b117440486510c2924ee13b805900c20e8c1d68065054603cc1828c17127623dc85f8b8b010a240249dcc1700b201841d183ad00ca0a8c0798b7d127602148038b67167a059c1128b94927724ec02c50bf875a0e6c85f8098a2bb153c2a490a3829213d281cc3ad073606d406080c5008209f27e2c03f017d39d60d981b503be01cc0124b9b836606d45cd4c618afa06f25b4c00901d5125e5b48496981f308c1118c0e981b30841118c0c91cf3dfc1f548d58222039a454c8a911aa072c4734bfb836606d4155808b011e00945edc86f108e07444454bcf80e639d25c4c7ad07cd1e263c487b096fb2e241128b7e96df) (ReplayFast.packedGroup 6 0xf1c1d9521986d60fba59ac6c31669485e1e3865723ba0a1290acf6f2215480690a920115e148561b58359160947561ef91d4a4270b6417d521187c23f0a7d7c3d31f5d483e1698f7285d71c2c17583b2a41b006c00680c0a4173df47bb8f8ca4130edc90250938a6214b4849518d8c024632903c037018148161e991fe8d731ae436085a0a40717c42df520186be2bb2355c6ab22d61baa8ffc36b07d547f627f84daa3f7049c6c251f9840e0a8a8fbc2e7076547d611b8ec6a3e700ec0fc42999efa3ddc5de83a71f190a5614c838f052947c63cd82fa9ceb17cc73a51ef879a0faa7c6c3df1f1947b62d186d6a13342648854beb80922faa8f5c5cf0dad47a6006801501214776140827d23b30104735519f8ee61cea8bcc041007e0c3a014c02923b20d4c8cf8a2f07a645e41f751d9a3b200a48cf91dca3cf0f4c7dd5085964a2c7c582850b20f21b9484251e5801204fa8f1c57d07be06ea8f0c3c50da215b4394432187be0c82630c3df18c1477e80e803b061d47768eb8dd6a3b716bc30751d587d63dfc8a84713885e11a2131c2630e2547162e985cf062946f68028314a35f0194013519f859a0b0c55f51858cc2032c15351778a3212b4881c4111fb143f637290c9819e2e3a855c1e103be0a92193d103064d410e7c483df0afa42aa80ec30f165207da7fec29b20a138be25685190ad6104426a41d583aa0a9a6edcdcd00de0a8a191c3d90afa205419181ba9a7f1c2c69f4dcd85520a8c6a0c5f9208d1cfe00580928d6f1adc39f4d2d8d563f0436a4ca3896a155264fc3b907d92efe5948ffd061d2ef62be83df1efa3ddc80e4b29861e177418945c78492171a38cc5630c521c624a9c3c1211120966a0826b1a59200e1ef8c268eeb00e409f47738ade1934394477187a60fb2391c24904d918ce7c883ec8bc315ac24745c78cce43220eac5fd0dd503ce11a8e8e80f332c464e8235196d00c639d8fcc805300a48ec80f3233e1c2401886230c7e2092018c029049e4764079919f05fe0f841c14029a33e00a4327873b23aa37a2014d1d523b203cc1a9919f078628bc01487291bce15b41f787af0ec6294c4b4850b00f2377c647818f0a56116c2608dd88053475407991d91bc6467c38783c304b60bb407683090d921b3c1838d6f04fa36f4002803103c2094c2e381d50ee21dcc3ba8dd110063fac319868500521cec39140298da2004401b804322de323c6ec85e10052377c2958435085e310c6ed46339bc636f42e3827d04a6001412d859d0c6611e430c90431bca004401b895311bb323c10e8dca91b7236c72590fd1985236e64f822b046e38ba33ac579212503ce8cf870901da46148d780f30cea236c31a8bbd177e08e45a048db81da46148d780f30cea236c8bb8dee91b726bc8de8b048ceb093c8e2863780c2019415140f3a35e46148cf87090c6e237446d80f30c6e236c46e919f230a1c248d780ed1b9a0a14594864f1946391c81c867496532ca41688ddc9b9b37348cf51afa30a0e7c1f091d9235e45dc1668dd6a35f03b44d78b05235e2a328ecc637145d373658286c906c61b946eb8df90dd617bc2fe8df3044a3732079c2e101e605660ac912aa30b47546eb918523af0dd41bc89aea30b4754076863715ae2a340669184a3ab0b3415c8ad685ff1c241e182ff04fa150418387288e470f0c0a38723060e410a8e9ccc91d2a08747294c9f993e087c65751d18b6216dc33c51bb878607bc8dd51cf86c60de44d251cd87861b3c32a8722a35f01e40a783611b3246bc64851cb847208f41118e9899d333a41188caca38b0f0c60e91c4a39310e466c51b587be46d28e3ccbb1992089467451c597c602428e1c2e1068d467e8cf8a2ea383372c690828f1bc9307601b809096b72d345a7823b16b52d365a68c13047e30728dfc6d5062146f603c8361192146be1e18063012207bc8d751b787b646da8ddc03704f503ce07686351f2606d431f80f3004a188c05e9038a36b093c1518fc3019619848da8c60a37301944cd50dd80ca411a33acbf50cea19dc5ee870b21b946de3328ced236b3de47c451b3999230d474a4bf58c962fd28d8c14f065545462be9014842f454410b820f00de13e28d7c039061d46b61dd8714a35741245ec51a9849e0f143278729060e09f231bc2cd0c6d465636f8b8e8c6f18dc31c83d307da45e63d58f7d22f12b9636f88148c730ee44f54637859a18dc1bd837507a60fbc3d58f7714421b943968579149918de8ca8bbd01da2b948c2459d8c72167431b519fa33e296a8d3c37b0d2946963288004a3470dd46eb51a18e7637ea84ec5792139467e166870f0e6e37a28cec06100d206928cdc3d1184d466684784f8a32f02bc27c412f8e6e1a8a096c15b086213e2000c12f000204b280ec815203a06ea8c8c1e321e93e367c48f8d18c12ef65de9190a32b28841af8dd6a32711ec77b51138a72444a8c8cbbb0c69463e3868253076533b62be8ceca31b198434e4c0f8642303a80dc3bb20360fb28c5c0610129462606689fea30f146c529518581ce34828c1c1ad034e018c04a424580fa181c122518187b606f27c9c1b305c63e4a831c6bd0a16418a8bdc1ef2079328e5fa8ca2a2f327546138a4ca2ef0ddc1af89a4985715ac61551699efe0fb28aec411092545167bf81bca27b07fc1ad8e88a277)))) (q (q (q (ReplayFast.packedGroup 6 0x243c41e883f11ea103c92c42ef8ab2243c41e883f11ea4964177840f8a1a45d448442ef91ea496448383d30a620bbc20789010ce211c433a440f878e19345f442ef8ab2243c47a92590c9a4784481890706d60a1412d82ef0d0a15742ad84af081e19c4480824f242d103e7ad8f491e161674265809b100a3cac6708feb0b8a00ac20744af920e0f4c29886610cee19d4480847181b623f2177c559121e23d492c864d23c220f441f82ef0d8e11c4129921688e3496447a864d0ab2243c2ab883f107a3f1417784cb082224242868f4723c223fc3c9800304ce3b62177c559121e49642ab88f5107e20f43268fc50822242420c841723c2240c3b98285072e0ed41cc877911fe241c001850d05de1b7c25785bf08e223f454d86611f121c0e800858885df0f4c1b585330a5a4494418883310721d1c3a5870307d20bbc59a4fc5996a124c2c5854b08e61b1c26e82851f894ace3208470a3ff0edc8ff52b18b02441e39d81469ff70f7c0df42118422083c2d18ffa9c5b07cc0fa80090b46411a677ccef1c5942762ae91068f1f0f7484e43ad875a18fc311839b05010a463c78290872742ac1c94ba7877a2e9a3d3c3d90f4d1f6e1f987da901715744054415882a0b8c0124acf87b22b3a660c23104323aa2175c1b305d532966528cc0a55f215c0e28848972b0f3c5ca50038aea400c2c252a9a552031a956d16d14494aae1e08714a553006c09f52a7847608e41168ca68aa716042a952a5a26a278292ad25510dd4a8e0f7804aa543004c00480c6a53f140c4e94dc18262370294eccbf043a3a2a93fc5d124fd4a6e44386bd11354a662ed8422a52f132c1895235819a48d28c0c0cd23014a560098009017d4a4e2ff85be989312346245291868a13ca07bc0f71a49333611b821d1d51096612c86209997332c21c8ccca51f3bec21d8f00a51b0a0c20e528b878a1ca2923d247106d2dfe5bf8586a51315d489252878aea0f4c80752858b12402c1f7528388f633da08ec11d027d4a0610c822f196549f60ee927ca2f70f0c13e917b05012d6e1e9874c969b2d6c5a648f58aba2452258c50d11e90b8e25882e291eb144447a52598ab6242a172c2e524b1472e2238f249867193c8f04b5b96b608e411e8c32995f472c657527f8086108293ec1e104f92b762ad855915b91dc61dd8770a4f73f2c2494dc1896a370293cc50d10ed49de2868a34a4eb14344fb5147a28e266c7cb527382ba470a3bdc43308361dec2ed8314844f32fc1138e8aa4e3173c2e98310a4df17442104b278aba1564593526d8ab61564521428380920a0a5b5cb6b11d5238e2ad855911c549ae8b68904a4d30f148b78728970315d45c040fd973e03f46ee4cc19c923a3410e8cc0a397472c9348225047632c2934d1cb196e08846694cb58ade123a652d269196a08646525269845e088c71b5267a2be2fb2932c2370005498e22a810e903302e401242e385c62062930c5d91ffd37061718dc0a4bf260c157898aa4bb0f441f6524b860a492a07bcddd01ee325292dc55d0ab6292292cc6cb095d495e09d919c98ef0f0c63b52558396214a8c9c55d0ab2295a784d1931e11494e7998f450882336a928ca290396273a848c3c3212124ee49d9251139624ee0e8893aa4a307144af524f8bae106a624c5d7189148ce1ba9232809704dc025515f87720eec4f740ef9a4a33dc0778c949cdf019c73751458aee457c0dd4e5787a2451211fc1a5060a06aa03cce57047e493c10f823700f108fe72b823f045201e2927cca1045638c272bce57249e086c1198078a49f3a6410e8cd29caf395c71c8227194d0a0e1e18043008e0a0a07eccf701fa3252926c3a707320c5a657d24d1d123a3c11f8caea49b493466182291979493611582271d8d01ae034806b23852a6e0e98907039623f2493c55d0ab62a6a492c925124d492e219830709b543d67d990f507654926033810e9ba70a341448dd2a48f1f1c2c349498a0614344a44927924e2aac161892c924b0b3449252458b5e168c36a51bf83ba078c8df52438a22140c4bd52418a062a92319c3bb0c6646b291fd241059a48fa920c919056e247291fc2b914e146fe2de85ab237d3e7e18e83bb1f3d48f691e8a5f057a245a91ec2b1058e2462683cd0704d6392291dc57707a248e62c38765037948be288922ea46f239c0de523587b6437a919c363150148c61e78f4d193e29ba589c50d0a062c4a479c5810e4e23cc0e281d1123948be28189ac91e723b40e588f2a2c315dc1e89160924b0adc1608924a45b180434e492785720abc4934f8d9eee3df412783e11f1948ae00a8009028947560e191d485270abc1248292a27f2eb489f906b0925129636f84a509f9489e2568baa98df3ed438b4b3584ba1e5257fc5dd0dad2bf657e8b3515fd2bf635f8afc973f2e7c63780ff197d342668580fb199d09fe030827e9a03002c00480e498db3404636822b1a11436e517922714b130b60ff8363185a436a914c1af13a947c68f88830a44f0b4c7705225945e071c4ea509f8af2198c84f522382b601840d5522184563a5290fc21f19b933b61ee8cec8ed71dac867429987c20a6257ec6bd15f948761478e94a0ff0eec38b46af8bf61aba395d07f0e55454637384fc86af45443b4879f0dca0d5a8d8c56310590d5e16c83572361051e1e38146a437) (ReplayFast.packedGroup 6 0x38925b1c43516c316c42d4861296bf111c8e441db86f649ca0ecc1d903b61e525aec2bf1e992d5e7bb878e96ab2f245e58b351c3d2d260478462967f0aec7d44b3987f637fa59ac58f0b1a3e6a597c3d307d52bfe01b90be8cbb168c2d6865c88cf119c1f08c0680a301445f7462b8da22cd225fc3c10c56157438b44bb897e35cc25d8d78897f12fc25e8e0491d3384c41dc6f31c391f1626b8e7d09b11ee621980bb17591abe7098e15087a382230cc5650b2517ae2f58de1046a375a2f5c231045a37ca2f1c5eb0462178a2f5c5e3046a3b0a2f1cf07045a3b6a206c6050c0e2cba01ac03508190136024803317623fc2019c04d189e00cc9618beb0bd630bc1838c5f0df21bbc2f145eb8dee1bfc2f1cc630bde314a026c04d0bc6314a026c04d00662fac1ce83ab08b2085494b45e3809a30bc96392bf0065013601992c317d60c1c02685fd205600cc961804d0be6314a026c033175a01341d7839d183230142f18c5308b210cc30a90bb0f42088c1558c948bc7178c0198c6317d60c1c3768c5e8bc700cc96185ef183230141128c528b87170c5fc82291825170e112823b17f912462a3853f25910ec60d08096806700cc625920318a612440198c4b2406314c1fe870d0aa20ec42a3853f03ba17743578aff18d1124662f86ed0df2318c2738c4e806700cc629849118be306411e823b044a2d546178c0502862e82248cc19047a08ec5aa809b185d00ce24885d30b86174c61f8491009a1c341d7870b074a14fc2a681dd18ae2cfc62d80330b7e17cc60285e316ea3064152828b044608845aa8c2f1672026c7d58b8718be2e7426e849b175d178e2e285e300e31ee46e885ea806700446d08c57167e316c30c85e7187e171424883f5009a0ebc1ce853f0e1215341408b49185e3eac3e28b9d09ba317c260803311d220ec0384b49983200641d783a5047208845aa8c0516720aa46034b3f967e1a646334b3f8e1a40da59cc03b020a40f235bc1051839170e38687090b861962352c2ab1795178e01790208b871a6c63342058e1617f45ff40718d6e1ee2026c43500e2013421982050b432d5421d8c3e809b01340388491258617cc5aa8c0504463062248c5510a7e1244308848e809b314c026807103ad13ee39388f31221075e5aa8441189504569658c5280e301c402681152596018c00c84350e1a1c2c2a3854d03ba314c2e985bf0b46075a08ac04d00e2177c08a4205809a312a08ac06500c610d408a85470a9a314c0ebc7ff09f901c601d804d086a025c0eb83fb0b5216c40fc8435073a0eac2d092cb00e2420462941d7886a00ec04b839d0756075c2e1820517d5075e21a803b012a075c00d8097009a0e741d581dd0b420d040d084fb1f0e2efc0f944fb807610d404b804d0aa20ebc04a81d70b42068484183a5014e038427d9147183230bc1108c0483af00ec21a83ab0a9a077401281d70b8710d401d8095009a0ebc1ce85a1175a10cc85d8615189e312c21e8c528b4330fc6278437189513ee1d7839d03e607e42ec828083af420c1a08120809b10d402681d716aa4b5401d8067012e13ec63581a109ce4b4227dc43503ae2d5401d8067012e480c1fe870d0aa20ec41ce85470a7e0eac2a681dd0bbe2fac27d86af0276081426c809b1e1d0816845807083af4b54026844903ae4b0c10286f50dda30dc57f8c5e840b151c1fe81dd0a7e1c342a883b10bbe1abc63141d79882075c2738c4683af1bd43768c2915fe3112026d2d5009a0774949811598320894602407186820684189404da5aa110c22384350bba17642d185c307e60c6472a804d00e201cc0338b3f16922d5c5ae8b611672178c9698b5f0c320a3c08a84e716c504560eb86a5064a168408a8204a5ab314c901c1dd0ba6480a949c70d0e160ff49494aff8e161c241838afea5a71c341d783a50bee35ec1518682a4071c3438583fd24054b1e37d8c5ea57f177c3858709257d30de38486ed258e30dc2659244a52f4a5c7e5502188f6408295fc4cb0da931ae9698c4e899f133c36a4c39a57e30e437d8c6aa57f1bd495f52d3888630fa968cc470dea30a2967ca9b244a2442966c93b12d24b064ea81c3145d30c69608c30a597312c21c8c3e98d3318c37a8c2e986331a461852c98b264122963c6f50de630c2962c5f50d054b0e386870b03ba0fec2ef85bea5831bfc3798c38a57f1bb461b4c698dea31a267fc26719fd4af6314880a9f8b0f4c2ae8fc4a577140c2ac8b8aa57319943a652b78ca21a7a8f7c3d10aee403a2e3c0db0b8d47662bb855d247140d6067923a96a30d7c8f747c5860e47621d1c3a907460d1a339c21b1d2917ae2f59034885711ec0178b51085504ae09587c50ce54ad61b383e8a48f491c89252599f6a449290bc21b1965481611c82331c992dfe2ba8b7e89ab15ac26a421380ca084a8f2c01523c9432e2888588829f053c1eb91449f07159428b8f829fd70b2464f4fc587762e2c5c087eb0fea3e043a591ad0de20faa59ac2e106f6432a484c3bb059218ac8848c9e91eb20443f7480585920fa23bcc3eb0b3b402c2c442ef85de241a238d13f08e10bbe48682ef122623d492c859d028e23fc1648ee08b3b2434177840f8b021cea177c559121e23d492c864d23c2240c17788ff077a103c4838a9b095f1624805920488e3079c001440f8ab2)) (q (ReplayFast.packedGroup 6 0x449441c874b037221cc21588450b770dd417f4401870e223c2a4842b10e600441fe83fb08021b7c27c84f302ba064429c85b109ae06e402a88e50fd24aea2d8c6e5114116a61678b828b430edc88c4553858e327a291c0110a422d22215c553111e0e1e291851f002106e61c388d6802306e4447852300222d5443981cd109106e66508873255e0044424837703722254169928483733f1444d81b90fea1d2c17fc2cd07dd06e65cd8b8a825738646f08e088023004441f40818aba34d2028c3b700a101567be8f770e9e2efc892405186d20faa015c6712005008e5d08bb68023008c43b85b1004616a4008860d22fe3472008c02310ee004444792af16c63472008c0230a46004443b802b00a2234c59a405187fa0fec2d040118022007c0288055185e43140634055a2fe2d0a028c111004600ae00c8011012d008e59e8bd10e76008c4478bd10e6e1b74015845f09fe4124617887b070e004400f869d0c461c84327863f1f36031c2b8810d0b0a032c3f48f7d18c2215a015c43507fa0fec230869b070e0ff41fd8e191c1237fc6ee8e170b8a10ac67b810502563492011cb3d111e4abc0118b3d05fe10d407685b1003200442dd801f1bde1bac028802b20921cec39b8c2f0222043c07580c7179218d2015c38707fa0fec7158e071c22326c2f3802b00aa310c3e4875106f20202011ce1f05fe2cf40118def00a2223c1fe801907f6007c39d8737185e119423185750d3613fc08791e10196238c2c280eb0fd2398c7be81490372215a028c05106ee0dc4460405190a20dac42540239c3a008c00c816305fe10d407683fd07f638246ff8c951b3637bc015817500a10bfe1fe83fb070a0e0c73e846508c63a1c34d8111021e147400c8011003e1cdc61780c701d6093c1f082fe9d0f0fec1fe84630a3a2f4273ec5b10b520ff41fd860f08c9374e0658dd29cb315d45db4e4d87ba4ae261fc4ff187d35166a2921d1ddd390e281916c9ba7374c8e04cd58aea161a662cba1224132a63e390ca8fc31af4955476b8ed6393472c823919511dae3b58cd5045e3b223b5d205045a3312079c7e101e608b411882191d3103ce3b5821b01e522060d0819509f1218e440878f10c538c61ef8bc491af235c70c8de1893634922f1c5e300051d163a287169b4314442c24cb7845a000a650c511109131ae37584f898970f7433880d10ce92cf628e852291ef0ebc6f048d787fa3822469c3fd07f623dc5a945a18b42312a467c00325024a722f0c22f043208c465b438790e60e1c447852316aa45fc1c3888f0a4614a415585b10b520ff41fd861318d62cf40d085e1022a2cd2452ce311c86088c650476b9d12087c76345e19e220f9477043878bc20e1c3308da08bc31dac1c3866110f61784439476b870e198443d876b0aa62d6a3b5c8cf01960e1c33085750aa6229446b88d30ed63182467c3870cc2043c04785b10b5221ec2a98b5b119e184c68e4ced839233b2267c4cf061d315e7298e85044a39022f0c3d318ae1d321ffc2c303ce33ea1c3d1d1185e154c2ba866107fe0fec44d855d0e9a161c1c387eb1f021c5438b86230bc24a6a73bc0cb208531be6378f889cab0f447f54e059bfe4a0c70b4de1806609f26e8c033075e0e7413e4da19b4221ec3a683df10ad368641f81c910ad35e60c08d6c9ae70eec5fb4d358776403268ec3fd07f637fc70484391c29332e2ae83bb23dd221e2ac888698d70ff41fd8c6b203e10e4655c44119ad31ae1fe83fb1e422d7c79a4c638582327a62fd00b07d52e6e2ab8b9b10f5316e047810e98af07444244c4f8b06311e84a87ea988b1fa42c44c419d0e3bc410c8ebe90f7156c43d481b90361c1a61fc15d09f130f60f382c11c8530de3008706985f15bc5cd4c1398264a3c6694c29897635da5f4c64f17d130767c88bec9827332c22084471de92ffe6f68c91088237ca5fec6bd17a92fe639d90da97df393c71e822319552f561dd8e7697a715b426b4bd18dba387a5e3c3dd20052efe0a486df09f12e86800858296930ff41fd8b4897370ffc1fd91108a472e842cc87311736148c44d4b9b96c20ff41fd846310ae2e6c8be808f107d2ec6756849b1a6d2e865d085a90b62183a5d7c57f09e52e8669a8b60973b3ed418e4b87846208647594b758afe13d21abc3d706ad2d862db887696731c2439a45b796ea10d42db8b6116712dd62db8443086e10d42d885a907fa184c79a4b3987fa0fec790843d1e4d1b76957888e8d5f088475345b787fa3ccc21a85b10b52184c1fd85b68cb3099468e45b79e4a10e47a245498ae62202291c70f0b6e16a436e85230ace196443d88950c52385a291c70f0d5e15245a18b390b5216ec83a8b350a461b5494d8bd496871abc2cc88770b5216ec291929b18791b7670f86af10ee1c3c357854917961b7459a85a907fa00441fd846308c240140fc888110e60eec1e9837507d61eac7bb878f20f2218c31a886a8dbb2cd41fe83fb0dba2ce423086991c312ce635788768dbb0ff47048b390d5e2d5400188770b960ff400c83fb08c6118434d8ddd1c2e10ac67b8881093634940828ee68a9321dc2a485a90b761b7494d86d517a51abe1fe83fb16722dd43578b5516852dd61fe8bc708722d8c5e846af96ea0ffc20086af0b1a163c2aa46af87fa2d8c3574b7596720ff4708843716aa) (ReplayFast.packedGroup 6 0x22561dd8b6d10561d2c92a8b50850f2e242bf8ab710d20d7c44b83cd0b6616ac2de8b83050e1b54375908c850f077c0f181dd112a220c35e8bd50582062c42c819b050d2e0e1be8ab7912e16ac0ef81e10b7a07740ae885307a22e0c36b886506d6230c5bc888b17122f5416082b7059a0b3c55b818b10b2218441e889107c20a8c15281050d2e00125c4c55721e12e0e0ef81e303ba0dec8e18395061e04ec8df4b798aba072c5b9c3bb06d630744164b718d7a3c7a428c51d0b31172e1328cf90b9621446784b6d8aba46b25b1c2b107cd2d8663091851f112d562d985bd18d52d3e2818818969b3e048a74b498aee14445a2c55d0b092d0e4418f9f112d0a3e147828d1d152cf62ae8632967314447e2467383be077472986731d9d2cd62ae92aa957719846a2828d051634ea306c1df03ba183255bc1df03ba3102558c1dd03be03cc4cdc5b30b56183a4c0ccad044639020c5cbef03163a4410e8cc69297178446d49419c6e089473c48e783be07744738e4e91ef077c0ee8c5691cf3a041128e3c91cb2294471ccbd043a3a2246bcdd51bce08646e448d39d16087c76d48c581ca33ba461c6bf112d230632b83c724f922f692a888a831708bc10c8cb882fb05f463e4187830e05fc0c4818b1901061e0c38cd102fa32120c3c18702f6360a45bc8b7117a05bc0bd8d6c917b22dc6428167191922de0bf818902e631f2458c7ab0afe489a456c56721991f960ef81e30fc922ae1678f728f2b1e545c4485184ce33ca3edc85107dd1e8672b83ee84cb172c6e382651bc5172e13582691b7912661ca834680b7077c6e581dd1b7a077c6dd800f002e08746478be70f42025404884991b2e377c21a819b1bb2016c6b785cb0fb5229e3688df6914300a44a5439380660ebc47b827b0d2e0e4a44fc0130012030244ec8e70375226e170912a912b04ec7c1488f85c20dec18948879bf237c43798df2857b0f4415e9169230121ee12b92b290ef156c0e583d110e718c4425486b8562205a431c1b71a99215e2e78fd28ecb200c3b283f090a3402c2c2484b877644241f64523849e3f6c1518fb10a4609ea424c3c50e4921167be877c907f0f4c5c0427584e609d41d9431f811a021c01242df813e00fc00840358b9612f401a4117822e0c7c16f875d02a520be1dd82cf24b920662ac8584822715fc08947d98ace165a3e4c0431892108c3a8c5db0e51028e30e80a308ed00460088f84882b004420a4745802231da36ec01124d11b1e00891908d4b004487a46498022250231dc01122750e4e00883928bcf004489445d980222f7209cc0110271170e008863a8b7f00448ba454d802219222a3c01122dd133e0088f868757004481d42f180221b1a102c0110b7d0096008802483af3f8c2d68476822b1ec41f4405d80ce0172061cc67040a030c17884cf0d4a04542738c68822b0eac0eb8601022a422c38583a50b3e41241a38c390dd6168c3dd902689bb15742ba8744899f133c0618601040a2d32267cc6705e2030c352908f2092180408a803d00ca147c04b448f807a10721a0c99b0696083a178c2f1018608141a0870b0a8e15343ec8c308683423c17842f59f6a2052178c0c3040a170a09ed04109e9030e10280c3183200cc09e8b4f045a2d1209ec033045e08e45f040c398a608146338033073a0eac0618311099e1242061cc67040a314c09e839d00660ebc061849116721a6c13e9083006e179c4ee40c398ce1244384870b18ce47ac39b82f10186174401e8f830841030e06185f30bb1030e6338205027a0e941ce8b390d3614fc2a8848f0d320bc4384870b23d6153426e8033075e09f4839873707560bd41a3834b00ca301c36f82a90a3e030c2f3898115762adc55882f786ee418a17ad0dd0bb10bce1ae91d485e31b742ec413d8e161c2417691eb05e200e4248819d027a0d04178c03305e22f845f982f517250bc617882f305ee2e5a2f3c0330bce2f7c5b8826b183d1b760328340840b081460c460d800608c410c8c088bcf00cc30685e717e11836133826516f10816306820518a5186e01b80968c1b00cc5b945e784d22db2102c5d9211e08122eccc190bb2086460245d98066000a102c5470a9a1d0410284fc899f00cc385839d0e120eac2e784cf23d501ae00883e1049e0b8431a8f93036a0eb48bc802500d647e22e2c3fb13d516de00880b3103115262a48d99192205a46b8454996b232040b38c888a4700442ec861a80b30044417805888573d1c688847b1e4910069288a4487fb27ac3168a5887f7270c0e589e0870f0d9c16083ee80330e241f54011870e223c00c927908021b7c1fd842b10e60e1c44783fd0a46221c1e99145029200443728549003e21aa2a4c42b070e223c29188870a9216143f48f7710c5148e00c80110a362d82200c873070e223c2a4842b0e0644921fec6df07fa1b9420088bc87fb0fec21583fd0a4616c420088c28b631e3c7bc877c8a47100445b43fd87fa00440ae84f90a360fec43983d3070e223c2158401118a4aec3f487f51f1a1d2c63188b088030e1c4478873085606e21fdc01910e60f4c1c3888f0856004445385b70a3622b42ac92bb17021fa436f85b11eee0574455878f113a007c44f81b9876e12ba00fc37b1cc500660088387111e21cc2a4842b07fa00641fd801f0a42148c23180e50802))) (q (q (ReplayFast.packedGroup 6 0x178408988b8817f077c0ee80c10bc2236c05f808f107902fe0ee81df0182178446d8195034200041bd8303017e392410f8e8c817f00041bd81dd03be03042f088db03420c040ca83030b6616f405f86eb03c102fe2d985bd03ba087c6cf83250dd602fa181c1df0b6616f47478ee31b460c041929136860323242868507119a1eec46540c180020dec0604113855e044a0f0c1df03ba236c7498e8f03421bcc74640c1918e16cc0ef85bd0dd61b9405f80c11dd6087c74940c1817e077c10c82311d7102fe0ef81dd1ca23a0c1128e3e800307740ef8001001e178408982c511be0abc45c80c116ee183445188bf03ce16ac2de837d07c23ecc445871d11ce301405f88e08183003c34c837d07c242aa000c00110dd02fe05f800e803b30ac2a59102800307740ef801d11b6266c02d800f000202fe39888bc80b7077c0ee88dd1b790076000800f06fa0c6c00e8731117a078402d401d8342266c060800f0b5616f439d87bb0db621640ee8e491c961be4473400f801e16cc2d58846801f0c04430800f017e210c45984350b6616ac1878613011e213c1bc801d055e0d8445c80358606228a00ec00f060210d405f88430b6616ac1878613011e213c00e86731dd20e1428587cb11b1003e21a830110c202fc0078017092e024419a8673033600d224bc5b30b560c3c30984350602003c010808f0bc219cc01a83850f9604fa0f0c5b30b56077c0ee808f0c2636ea00ec301086a21040ef81dd01e606841c181e1070a0f1435184970d4216e42d9800f0e12005c00e86a507c21a0a420c5b30b5631722f0c2c1022510d60ef81dd23a6077c21a8219045e32ea21ac1df03ba260219ac84305822102180c1df03ba0c0419a8361044208b4720436183be077472e82191d350cd61a983010b6616ac089830f05820abc300861311c222e41e088a30606145440a883110663e043a39089226a1c0446c88d10d6a306c602430387060f842f0888a860316cc2d581df03c2077401a867306c20e141c183031846309418791d320a60c04309845f08ae0cd427c4071909a01c44634361806a077c0ee819b23a501c61b0884e806b35fc0ef81dd23a60c3c74a8e530b6616ac30990e9086a117c22b8ed31dd23b5c0388034981b0edc9434c098aba14342b98c4e980f0f747c54c058d7e22fa432c5250c31128633380db09422aea42cc86503ce2162426c35b06e621325f9c55d07e12fc61ba8bfc91c70dac5ea48a5895a145c27b486983be0774452886911c52fbe5d6804509b52fa6057929097cf0f4c7dd82cf0f692f8628e907497bf0b9c8a64bdd834220025edc03d00ce114404a4bd1860e39aa5e6c03b10012efe0d984cf0759148e5f5849285470f8412782a3040e1c241e38523099e2e6e0d991f68a470f1c38483e1049e0eb47fc8522972f0dac4624b939b0605a46684b8d8b12402c7f54275806609d2453c51b114d171e15a85c68c570f143154b898afa3fea1d7c3a1075d2e0e0198cfc8147121c0514b718ba647ca322c64518210a463d9829096ab0f546164b43a49e4a3255dc1cb247518ee0e59160820702b408141d383a648921d7c3af0c751ace17486b2956f14340dc4ab185321eaa47bc3d10aa512861e7852d0a62128414b87d707163032462cc5f0b09211642287e891870b9c0aa905091830f1c32b90b88227216444b80c190c20f1c08980c090c30f1c43041e381764692060c1e103c6030444848bb9576359c1448ebc912f000443748918e12486a41ec83d0001017602e8bec9117077c0f082a50546198473b488398c20a347c4454f9ba6153a429c5290b31211e307830f83be23dc1878e95043e3bb2187c21904623aea060cab11336030442381df03ba236c0d08195107a023c42985b3002e16f4375830e90a706840ca883d011e16cc00b8337061d211e2d985ab03be0774307867b9b76178643788530386211a060c1df0b6616ac3078ab10b7203042d985ab0c1e20f400b85bd03ba1bac1c185e104460864112867b194d17860ee81df1b7616cc00b85e11c7208f464e808f03420aac71b843d1fc638ca2f0c5b303be005c2f0867b811e06540d0830f9fc613e2060c3e10cf603044418231061e3ad2060c5b90b6619ec0ee8219044a39fc060828b059e22ea441c5b90b6619ec0ef81dd1c7638e4060868b056e22ea434c1df03ba229410c822f196120f605f883c90c3193c93e47df8ae6403a36bc3c717d1153e68f8d290516348228ac1df03c61b7c37288c702ba10a61f083508183237c33288b8817f02fc0768017003a231205fc0ed001e007405f88c1018106660cc8382861f21843328890850f448c3d541138a9e49f2000c1130f760f4c000884706ee2d0c0e188528227225c000884717b62ce4445405d8f563df47bb8b6080032adc434805d0dca000202ecab70b6616f4375400180ba2adc434835f112e0f340b281e303ba396c14382ed0dae12dc28d813b1e2e0c541878d870d6a0f0c0008859171a1f7c089855d24aa2f341338bd4822712dc2d980171116145421481128daf225c2d585bd11061b545b842878b5616f436b886511863c7a02ec89707762adc43483cd06be01740a48853050e222c3dd8883112b443c18e4287a4aa15dc44e405d912e2adc143888b170621a444a86b50d7a220c09d851b0b662d5426d805d0349) (ReplayFast.packedGroup 6 0x312e54d89c7156e2732549c50d1525311e4ec89c713a2310e8a78fc717e531068ff8a0c987315745194c318ab228b2617c0cd15a502f620c80bd092530b62ad9276985715d49234c25807a1f9a611c1b31945307e1bf837123412ffe5ff803d099d235646a890e983b423c7534c1987a247fa4cbcccf1d2e088c76145158aee48e21b8c9970a2a0dc24cbc515132d30460b0815f00412bce1bf8dfa932f0ddc1b5899686e326841b88aea95df417c57986bd15dd303e1ba82b707dd30161e987e9181e1fd25f7c53b1cc12efe3108024923f247c48e831d124523ee281851111f52e5e1708350970f0f4c0284b77896613f25afd01f16be32ac7904acf87a60f745674b5d83ae155226ac41709a920fe36f883e96ab006c25a902e960344845804b3182ba007a57ac7f515cb1d2c8ff48e38a0606e20adc15b11c5112e303844a952f193c7d84a8b876e2e5a4dcc5110a0626e2448c2e71121266e2818b308a0b0da428288c49333140c54549818ab2156c54b412d8a4204b24a0c6e516a9239e2ae85730cce160c47a8fa891c7055c01048e18862118a46fc3db11bb036c43c48d98a420084178915891a315cc89c48cd8dca411489048cba002432a214c2e1041210a245ec5070d861c1a297c8bd184d06c60d882db0b6d00768ae8c2b003a4a5429741eb8a22349a0f4c1e903d62292464c73b1c3d231e3fa874b243122fe2ba8cc4917b3df43f248b9913e3b9a459c0a9174d1ed63da9078915f101423f48a5800e1efa451cc4707e122861e0886091330f042ba886080f3026403c48978af23eba449c70b1ff11ae6090802087e70fcc35c47bf87e61efa446c3f3212d1ef61f987bc800f0fcc003488b8ab60c96163832486bb0d7462c488585321fa2441c6bf11c521fe7bb8ae48b6707742d948798ce2428243ad0891f6a4482438c57508de1df406d8671215d21be1e982bf1ee22eda2dec3770b7921a61bb88c490cf0f4c1dc878f05623dc241ec55d10790c0e1818b5c90c342247e38b4e90b70afc1e7900e90b319c45ad48558d122d6a427c66316b521363fa874b2411128615f84a0908f0f6c06d91d890871eac3f4882107d62d1437e8b6c907b3f5c89a432387be06bc7be8f77064600b20f9c1f320622fba407c3bb20ee3dbc5a8480d849e0f8431a91b51a7e374410481dc8ee3482c3d5474d86061dc2381c3a1177919ee2ed841a8a6f149c29b43f9896644ca01ac0351c5d0fde377871487eb0f447cf43f3901a0fdc2ac888507e6143443a855d1132156c43c80c1112614b442a83df07e90fde43f85730cf6161c3f483f907ee210c3d2467b90e2072c42a44af988e161224ec7031d6d0fce42a83f3111a20f42ae88990ab222142ad887910e2203c0e5887f0e9a224c32691e1095e219a1fac3f507ee19ec39788350e92127443f483d90e20fcc4468575107a2152421c1af10a921061dd8b50907b0fe41fb81af0396037a407c3b70772219c378885a901b22341f9c3f310e120162bf88a48de31b44142459580861a021f9c7bb07e5130e2b4859487e70fcc44284c30a0e21d22cac7310b290fce442857f0de2224c83083f311311bc61e986f110fd1f963d592088fab0afc1dd880e8f2b14745f090550b311d361e986f19f761f54378471d8d7a40a2261c4c310a91bc62bc83f507ee198c24e46dd8b16009236dc6630ce9130e28e859909861cc42be83f507ee21fc4498eb70cc642a2348c3770ce519ee331887e8ce70eec5f6464186ee3e7a306c2d30ac618a442545e78d7a18ca2f0cf7d0eda1eac41b8bed0dee4492261c4c310e117662b38be0898715f444c84c30bb2155c5f045d9835e0fe41fb87a50f46208441891ad0dde2052261c4c31131042604781088a6f023c0d4452f88e604e2261c7bb110a06bc2be84c287e70fcc1fc86bd0ac240a418e44c7877646b43788bec898715841f983f907ee1af42618536898b131429784c68b872e1c4a045bf8a2226aa2dec511250916e616783ee8b6f0f4c12483b90f2916ce127839705ce09f47d88041004116ae7be8f77110514c61f185311895153632080248a8f1a444068f888a2b0d7c1b283591331133e6f58df3087237b224bc5690e5110d61dc8804882b0f4c1dd8fc50aba0fac37b86fd210e4a221f1c3dd0ce21d321b0c55b19a90cd639e8e1e864b0ee4943431f91422bd2187c2cf1d9d01160228bb486071ecc3e385750aba161a151cfb71f75000600082a2860300045df42df80020b7a178c001063d01ae000806a840b00042db4011800200420f0c0010829077e00086dc83bb00042f3414f8002176209cc0010271044e00085c2818300042df40bf80021532038c0010a8d016e00084ce806b0004178402580020812010c0010049005e0e2814e801f01245e84001802e000445e8ddc8003003c000899b0e62225a000c00103ba077c33d4017802e00042f080350181005e05f81df03ba03cc00085b30b56005c010861300b61f94038816310d2115c22f84f8817f077c0ee80f3001e16cc2d585bd0c1e1a6402d90ab07c21baa02dc00101823b0c1ba8379109d0006437837500b6077c0ee800101e616cc2d590a710d10006000805b907a21ba000c1df03ba16cc2d58001017e184c04788af001e266c1bd85bd112e1c2439883c51f661bac45e83e300b638742f085148183)) (q (ReplayFast.packedGroup 6 0xddc06d82b10f412a1e2bb85850fea1d2c3488a50837706ec32248698776292242cc3bb0c8b144443443e38a22400a0a6c93b07c621640a6864492ef18a483f46458c8a25644bb85770b0e1fac3fa8c2b1f021d2c2638a0292ef2ce453c485f859e2e120ddc3b9155905361f1814d0ab627e20a6c93b07c621644bb83d112b215dc5ad8c2b0b0e2aec2f287e90fd61fd47be87c10e9606ec028814d029627e44f887790dc20ee44ed802b150e30cc4fe89fb10be032c06a8669080e0324054810c950f349c4fd497787c6271242cc3e313e916ae7868ad287c70f8c49d885912ee16ac4dbc55b139d16ae2de85110b5631124bbc93b10b20f8c2ba85870fea1d2c3f48b5b0ce227442d58b8490b324ec42c855b150e16c458a485992762164204c5750b0e1fa47be877d1455101e20484071149216649d85750b0e1fa47bb878f15110f8e1f1893b10b225dc2ad85b1136d25de49d83e310b22aec06d896490b325dc2ad885912f134ee2b98a72935326a44d9883d1305122624483ea930f0ac44c34d3585621f7a3bcc51106ee1de2694c3cf1a5130061dc83d3180134a61588c9e9a4f156c2b985870fd23ddc68f8d21a3ce280268fc55b10b11e5e3cb87be9a3b28cc80889e087c726ac4c589a91276156c1f1486b877221aa468c31d1f8e234267ec05b02192e861ee867117421cba67cc6e5134111d63328b2084b311d412c43b3849e0eca2d9c63f0b660eb2678c9010b62243266acbb31ec517065e785c1067213e2668c2371ca5234e4698002884700f42114cc79bbe373c1118c968123310c62e8090998b156c7264bc78cca2f1a497cf0d125d1d4e219875304f9330611e82231d7532ee11e822f1d0932e66728db702d2365245dc8bb1a890cce37386e9066531de63b84f899630eac13d48d39982234a656c6ed1ebd0ece10382e900b20eca648c20919211c863908643205d16ce311903885d30ba410485b2866b1b0c552433386660cd25e9c4ad17a510be21785ef09f132ae29c909a8d5f3b643578f04994714ec29c84f4865f12cc1974ca18b4e3f0264ec68b1c31326e140869d04a64b12648c6e9069931de25986ea812712b462e8c4301251fce3f387f30e51317601e803909ad310e031806721c114be2ae852e97bf0e9c129834b0dce0092359c4b30d65265e21880749293423c820834c927b057c5ef46b38dce1aca11cc0cd1291089e4cb8227047224f2614ce211b9e08946ef4b1380062c4c667821d1d2d2c4e1199216960300f494c4ae5a0e231fc6488185192d103e2078a769237168c48d4ae19852388c2608e008d0f1a1c344c6891ea21a2c7ad46898d121a347a94949819e2b9a4a2c0cd01a225e249ec221196523ee65f8cb3044a3372322c55d0ab62b82207c53115410cd68c7802484170efc51941478892110c66b402b8056252205ac503145900ae0a3858100563174207402b80560cd40a38a9b0b0202d41778945081e140c105891d0aea1cdc5a7916d0ade1fa449e91a90531082e19a80b5128a140c2c090490056103c177814707862a6c39b916d152e193c49e90390c6902d6015824f066a051c54d8581081e2fd457286511c8e23ec7ba80b50e6e15bc14291a90d920c340a78645004a082c3048ab2841716045898e130a5637040ad80210346082c8c582a695cb00ac207824f066a051c1e18a9b0b0249b48248737152e193c44f903922f618d46e683cb0aea161c3f48f7d1eee2c0461389ca8057051c2c0840f18ba0cd454d8ae505de24b44a2894307ba140c0154ae5866a2a6c5724c2fa1be036c4a14845908a0fc2453c56d114d2b960738d2514e329c46178a8894e3033c0688a7092932a6c70f433595360cd470f48fb87863e6219acae5066a051c1e18a9b0b02103c8d5873718661b5c54b81ef188615bc05a91a900d6326c47d8c771291326e177926a98870f0c54b864f18660bbc54d90390c6a310c9354bfb8a762fea647c13b22ed3176619873695cb2a6c19a82ef15ca24325a1c5fb0bde11a22edc41b0bb62d0a369c6d309a90cd60a38c5d066a2a6c2c08c330e6e387a19acc5d028e2a6c2c0873b0f960cd263bcdc111b131ae54e831d1545317e2f884f898bb2a6c62f8c5d0b7531a62818a5698bf317c3fa874b153616ea633c56f03bd317e54d92bb149531662818a4a909b14342818a388a5f143451f4147828e14bc483449f8ae611bc24f452f8a5e31640a38a9b109a15cc177858698b3051c4864c5386d6311e1e988c49887140c4874ae590b22402297c903028f14bc54d8ae5188e28ac4e58c430eca16042ad81471451311e5728a9b145628b44e585590ec92b962978a9b18a60edc62c8ae524121eac3d98f7d0f8e466c1f88c470ab6483c4e780c113ad2b961db8c5906d616044e8857716f22fb452887b30f8e2b942c34c59876e0dac62c8c5d17da238e47189d298bb15cc3d587b31efa1f1c5a7919b13a531664e88a4b0aee0f442ac8c578a062312629c581141a271c81a855d0ab6156450a8a0b028e283a625d1dd0e512b962ad8a41028f051c060873a8a5f14bc483852f05de2a6c572857707a2161c3fa874b23fe240a572c8fd0a5f14bc5728a27145614347184c43940e28cc6218a2a95cb272c297ca9b18960f442978589178a1fd45728a0c8a5f0f442868a370a5e2822627cf7f23fd) (ReplayFast.packedGroup 6 0x1e54301468d9bba38543468e1698030f1c6004655878e19542e7872898973c9c7a2844519b9180e4b086030c2a385260fcfe30632492260ac385110a0e0a600d1e11895224612783e111212f5e6b784bd1bbd2d8e2fb908f054d2d4623585f108c52d361b790669347268c1af89aa94bf19fc3328eee93430d8c4d049a98f1e2592439c2b1079e21ca4c4c29912f11f6e28883770fb525d628884ae922f095401048cd807e4aa243acf7f07720f3c5b1483d94ee0b2452f47bda0d6000a3a1d2a5146513ee12a888489db1d0c3de44158e1218d4035854123510fde350869d0c9e1cda0a6c14d10790a761dd83d30aea3f1420a88430f5a3ddc7c083f725110a1e1438b50838b07443bc414d853a05340e2890b0056279416385bc853b0714514414d8b020a740e284010e76273c466814d183e1f2c93684fa829b233414e85810e7605340e284012356245c27687ab0fd221d49368a290f963722276c14d0b02071420091ab053a1cec466891707c20f7c2ba8f7d037a032c2768255167d245e1f0824f09d923362c081c50802233451448758aee368227dc51122da286a14ec29d0b02071420090cb0fea1d2c5148c0113c90a762c0814d038a100414e865f09f50a7692d85750b0207142008da1029a160439b8bd72356367c31a829d1b4520f60e289628d272d343f544fb838a273c42e8a1a898f0f0443a436180b62a5a165c57507a619120e2c1c512aa24ec0e282cb182a1fa47bb896b1d6e2592165c1c5059600ac2bb855b0b0e1fd43a5895711d623dc4af42cb829a071416583df0aee156c2c0858716fe1fa419086e512b90b2e2bb81c5059607142ad83df0aee05342c38b7f0fd21fac3fa8f810e960d847c689a9098e26221b0c3df0aee161c3fa874b0fd63e045bf8cf9098e1b944d342cb907a25b20e2c1c511e60d840e2802b09f633dc34980c513ae25d467982cb13851a4e67b87ef102213ec0e2802b12421a4c48b4cf79a3a1fa40e2802b1efa200c0628d5d19ed34763f48f7709f607144898b8b9d6e2432597cf771efa478c5b08149232d22161f0903289f707142c084fb171607140158dbd0b02071401584fb029a15dc68e83d11b2e22145974d978ab6457c3224d1d838a160427d87e91efa15dc80a87eb1f02053450b88851a3913b65eb84ed1b3d22163f48f771f12198440a86df1efa478c0a48c6101960ab410483e10b022214905838504ae01c41fc81132516478429d853917de13f429584530d3934760158d1c9717156c2888b8a950f15cc551469181c2038c01043b380660eca190ca8705310a762bb87e90fea3df43a59015142e1a4451241c5853a24ec19081c51b2e0d843fa874b13ae272c6e383ef0592270a6cbc93b0aee365c2bb87e90fea36647be874b202a285c72a89de838b0c840e28dbc9b930f440288b9b93ba395450941c5829a0c8449d829d038a1fd43a585810e7622146f4835317362fb41dc82cf13d92e6e4f082c514610c8614e8b9b0642160449d873b1b470e0c6e543218b0224ec39d81c507060c846fd4b9b829a24ec2c091ab053a1cec5eb8da2965f144442e8a1706ee2cba14ecb9b053a24ec6e492331bdd372e9198dfa9b9324ec14e8b9b0aee37bc5d483218fd20c841bb8a16982b15dc5d44b9b853a0e0a597c5770ab6005c2c287f50e96285c59783b913bd0a760a6829d1736305432f8dbd9b7a371e1bb89ca982b160439b893b182a272a5cdc3531736197c6dec93b0a2215d42ad85850fea1d2c4e583d307d62f661dc89c2973724ec2c091ab06a61cdc5cd893b0a2215d42ad85850fea1d2c5ec915f165d2f6654890c314c52e6e5eb863507090a760a6829d0aee24ec2ad88851b410a7614e893b0a2205342bb855b0b0216143f48a87870a3ddc7be83e12416478c40a8b6104ae052436f829b041201c41fc811303be478429d853917de14ac93184fc8cbf1c241f0824f078e2a5c00080b70162038c5cd8020853b053449d8bd907c214442c087370aee156c2c287e91efa3ddc9058b61150e095c14e869f0d42182c32f4a878b02156c2bb85850fd63e043f48f771efa1cdc5b08f8918c2423c708849b150e34725ecc5810e6e2f5c5ec8da38c6a367e1c28dfb06db0db48334d998fd23df480a8a228d2718b434941c5838a15dc6cbc55b1b412cfe086810f006e031a47ac8f5167d0a4e1ea81ff05251ea675b907b0c8d12062ad87c70f5212026c3c50d0b05360e2b98ba09aff0a2c41044d7975a408c26b48e78576239a69bc08b02212616288850313092636288895692eb02b44e1464b8a2225920f8c64b03e10a3e286851112e90a2e7bb878f13a10a26144828f1a7a0a2c69b43118a2214344c642758622188c31f82749ae31fa46b6cf771acf271475b89fa9abb02b44f34d45818a33ba69fc573175129ce3318a7285133b7c75682891ab92ce62818990919b2ce452447f3808e1fca43cc1c924691d960e487648b830f7443c43d987b22332250c1cb0941085e2e0821695cb061c57245bd83a216f23fbc3b90fed349e1ba85b8969307145a44b8783a22e1a105c3b7041531160e3919a952f0f1c54b46b780c21ada1c9c3a507250a461dc8290913b0f4444e40558aea0152615c1cb23dd0af60e382bc80d70f0c0354b858396332a5adc3c70c9e1ca258ac0b7022121662ae8858955b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b24367864d029e21ec34e8c670be60dd402e4357945e001c14a83c501561dcc36486cf06ae288438189d513fe053c00c435787a60ee4003896913aa04941a8c9ff0b622932055c9eb015628ba16bd1df034502ae16b816501550b9e53a885d15a10b5e16b92cd000e0f1438489ff23ae10641608dd71776305412a829b167d0b5e08982418d4e0ac41dc8377102d001e4f58a11145e001c120426f8d320a9a12ecb631fc507d6070917082670e5c24c404f85ce04cc87f4007809e0974517829513aa09bc4ff8007148a057428d84ad01820ff451d860703ea079c1608e4b0ffe317c309426f871628ba12eca11145e0974120d201009e28844ea824106fa09ba12eca1106ae013c14a825d0c9a28bc1b583d3077a275452989ff0d860f840ae81e705821a3c3d587ad1eee1e143cd8f89102a0bec5d386610dbe0b5c054869d06a2124c875811086af1c0c51742bb9846081212ec165145e02ae0558a4483f70d5c4ea404f93d62844517804f259a473c1bf8dd703f642cc91483bd14420b6401687e483f7097c130825d19ea37d40fd8dbe809f28bc4f592cd05760e148eb83b907a6013c4ea426581521b3413244198c7201744ea42bba59a0aea194c20508310aee51789ff05760ca453e42bb8576158a366c793092518be8358be5020d189e15a8de48ac7158c53544d790ba288214ac295145d0d761e681c306b90a5652c829513d50c3e3688e2e857727fc18789d480630f140184295857618e414a87ab115d135636f8b308833124c24a841908e6008215dc2c90c720f4488e82ba806b21ec1568209006a423a1fec6cd09a90e463298c6685ab0b541a843298b622be217cc9ff05f2275217ec2b706510be61e788dd149904a624d8e44815727ac09489d514420f341dc86e5015509be5f28c3c84831b941e983b7035e15f440a87a7106220cc41c879b0f3e1d2c3db83e902920be45e181230d86461c0d2412982260ff4003c63907a627ac4ea80071422049659886df01571c6440a404f95620faa003c9d5111227ac31c83d307c20bb41b5815d0582079c34787ab0f5a1ec47be8f770f0a1e6c3c188150dbe1b8c370800714a615b4256851b09ae13e472486ef0de60bf47278e4b02463db45e9400783ce0c6c36182fd174e0bec094812501560e4416b826f06a218bc31381fd111a1efc120875d000e302c0278b8887fb0ff44ff47199ede1a3a381c37510d61a9e3d58f770f1e29322e4c1390349158e2d88ac887fb0ff44ea4117835e3ddc01688150dc2045a1fec9eb0717180c526430f949a0dac43a877c852f0afc39c8a5e84972914517824b052e2a9c554856312ee0a5441042978496296452d85630c520eec63786631499092e5178a5904960a5c1ba873b07a60b3c18786051dda0e2c510837d0dca47345428ef287170004065909f14990aee8f38a4c852f0a5c4ea424b8496296214bc3d313fe203c52642959eee479c54f424d90fe2cba125c3fd13d6455c52642038cca0afc7774201874e1c0a017c2bb0cce11bc3148563035e15ec1ed90cf052e1f4c3eb838b049609343e08f810f461dbc3c8913108fa1c640df8295005e172435381190402080c45249638106008221ac74b06d610d2098c131026e00824a2c083035125064a2898f019e25c23f8d07b1105044e089895e865707bc010411382262df419589628f1b016c6978110865725a4089832b0f1a1eec4a0895907a643144b689670d7a0c7441088271eee1d1c4b2857920f21cb4397895d0dbe19841f08fc31fb6081c0708375130e13fc28e87f10e0d261e2bf859317de14ec0af84f300b6008469b908e92831eec862896d12ce0c744108f7713511e36195896912ae0ee43c6896d226a20ac3a588af87a61a3a3c6c57f20c11a3e16091168c07092415883898afa1e32195c68f02262df44b5895f0656258c1dd8bf710423ddc8f389648657257c4b689630c0625644aa896507a211bc8f386630cea20cc06581b70f3e00044ae835f0dca0cac1c48be68c070f3c33289550c062592347c9630d1e25aa441c55f08de22ba347c883130618b44d5866312e615f41ef82c50d1d220e4ab82c90c5a44b44b2484b9096261c4d8484b857e0ad44c1480f8cca180e23786028f1b19c406d8c0685f31e9c16c82f88c07036c33a4329906a1e34419879f1281044e4b48603022635744af832912c520361b3895a8653203461b83e1065220342b188eb07a60eec12789650af20b341ba8faf1096220c330862312b645ec154480da18a25b2194c955218a25b42be880f07c23e348da87ab040e19cc180906d0786203200cc57d07a21b941af8b8f224a032c4198839054e1e7c3a581fd00320ca2407c80f12b9269e67b898a86b70d6c4d34c3792ca30dc4ae411392d2180c0898d5c986f15e4407411392c6257c4ab83d31b2e25542b48d9907a615f461b8113019631846d0cf7d0f56318a61bcd990772256c904836b0f5e3ebc3a3857f0a6a19842c889670d4213fc3618c369b330f4c3988d9792da158c31882c11095044e1e287251f9a1b3c364814f02261a846b7c5f3054d35764aa89590b622592439c56310e50a463be80db0eda0a4268ed2152411180e301896899f30b8418b4cf78b6226aa301c60312d5042e02d810a99e738747d38e230de6389a0eac4f509f212cc7dc81d48c07) (ReplayFast.packedGroup 6 0xca6527877d01b63df431d87ab0ab234a452a86f113d90b5e0f782d709420c3e62c88a70c950b5e25082bf05ae292c45385bd12c90b5e2ac8bc6856b07bc01882b50a22140c38c895e856b28ac8b3877c806307bc01889cb13ae27444ec85730aba0eec42d408193a227642b98080806307bc16b8031056a1e9c54c8d1f15410ad615a88a7253e0ad4453830f13022f1a187c7a70063275c15a88a7006226044e98503178d00c62b785810062188c28742d783de0ad44538a8f186226645e342b5829a0ad4378924305ae275c15f85bd12a90b5e5478c310aea2a242c2866711e90ad60a682b513960b5c3d987c706520c3c14785888653490c2c442b5856a0afc1588a6c856b2a3c15a8a6285af0f3c64f83ef06ee25ba165c56d1285085e1dc82bc83df07bc4f8420d8eca27ea100cc050b0d07be1068200801f12b46e0813b078642ec0f186510ad63f64205825103de0ca4007815b1289042e171813b0a6e023c10b899702150806100855d053a27d2140c2e102ba0b5a100c201041b27140e589f484030b2c10086b9140508062d589c514060b2c453857713ea1f4c2c287e90fd61f043df916d101e193c45383c51b8227f44f9837b040242ec1408f7513f202a402d8fdd13f6083444189f6901f0b2c1e888a70fa615dc2c287f50e96276c3f2c3b90d1d1efe3e9802b0f7d1f4e2ac89fc8f7f15dc2c287f50e96240447b89da8f4f16042914799a016349a2d5c9c514060b2c45387990b551ae645387988b57280416585ab114e2b742bb8d710b0916ae2c082cb114e148c50085ab0aee1f4c35c45ab986216aa3ccc50313f90b2e4f88799029a27d42c092cd05961e9c20c89948f4f1f944e242cb8b024b343df89f5009219348f087a7059625c44c8897f0ab21fc61dc87db85821f3a165c64d23c2276c4fe83b905951efe2c087bf259a27d44ac87db0fcb15dc1e8885914051f6e53c8a771a7615743ed47bf829a160496687bf0de20a1435a87e512b227142bb8a0113fa15643edc2cf0fb51f963d3898b15b22b542ba881906f2181440d47bf8b02135c3df47e187720b242ac87ce8faf0b244bf47d38fea1d2c3e947bf8f4e16243fa874b13ea1efc3e9c9db1caa28023dfc971107a16f23ccc02b0f311ede2b58411095a38bc8b286d30d961b7605f86dc8f4f144459c479991e624946ee47938b5e47b23c8c9b3135a1f844c144758ce211d23b7c0cb18b51c8e10281108e071e3c3814719914e28b2159c2b314550d961b290f68e07396452746f38ae6361a377c0bb0ca249ec0f146b98b021ae45a784d713f91b8e288904a8da3496c8af83cf14a234d44f745e786ee268a1f1c2b10bcd07460e883e30ab227a44338a4a87c707441e7864507c60ee433889e684a7194495b90bb0d46094c85846cd87e22942362c3b905621c8a287c575079e1b1415f886f174a143a362c9ed10ce293a097c3c30b02194485d82530d8a1a0c2f6812e8d8b1cdc95b42cb8ab20b2a35cc41914051a9e2ae8a148c730bbc1e786390aea15b42c282b10fd22d5c49446398a06229c2fc4563879e158a2fcc94d10ce24aa2b1c2b70aea158a2b6c2ef201a0ee447f4563a01a1f6c1dc88ee8a4715bc32b80308a1f0ee44f344d7878a1b448cf87ca893315cc42c44198aba0a7220ac96510b229421fed15f232640321cbc50f0b110e2e05d86510a46078a1b0c3db21c9098e16c83bd0f5a098c3cd921284c71eac3d6802d1f02098a1abc08903361ae2115c22b1a550d460a38cda868f0e5c4094147828e312a1a0cd771ad205dc63f432199ba494c21e8cd885fb011c20f42f980162da213ac08b010a00820fdc165070901261e380bb0cae3ec414281e321760e9c1d082511c6a01245e88beb04ea04440868fcb010a03aa0f2c0b7184102ae1a08346800f2754055800702ca4b3426b400783ca001c17381fa84eb0f1c368827523c10b9e38480010c6a038c1804295859e0adc57441fb81560594966835113a9079600381e50156059414a865f14424b340fd8a10852b02ac0b2873b259a367a0f2ca2f01564b0450889ff07a602ac35380508157001c1e380ab0c9e079405d828503c642ec7d883a104a638d414a8c3300e20c1c7e586091566326c33085f90bee3d5c173808f0a4211a2173c9af1376264c4d282fd0f1d0a56055800703ca078c3278e35009239ac14241e593aa001c05581e5052a10540898a9701521b5c6198fdd1b820d841068a210dca20545228a53149a1fc451d420d8106148447041db87420dec0ae8dc103b62f7c10683aa83cb001c05582950dae079432f920105ce15b451780ab000e2d6c35a832115062a7c53e857905f10c865108a110afa02ac0038b5b0d6a0be61db86e524261e6489242e7800e0a54055865f24021b5c0f28a2f13aa28441db857d1442294c37282d90d8647c48924295945e0be4522424b87be203a120c56d1801049604781108157001c883824a800f27ac0928165052a001c1e280ab0ee61ad432691e10642473c84283b9024a0c84960824105ce0e2c4ea4321945e049496083b9048204941bb89d507a60a541f587ab024a059419089fe84830904092c9eb145e0a540558007078a0d5c1e983b9259a1dcc36486cf0d6a19344ea8a4d0c0627fc092814f06ea288434e86e50c021b1440a438b800e0a541e280ab0ee6)) (q (ReplayFast.packedGroup 6 0x3e2440a8247029617940ec84ed005902ce7708003045e3392053c25501c211cc05980a68eb702bc86e87198bfa13e236ecdcf1852331c10c90051b850e462d185a5072119e62c586788da7160446446d1859e0b144c146cf8a764412365c6cb197633a2365ceed19a2332231cd1c7198248847764633a4e244522fcc1f7062d16fe48b8dcc8b5731dc27a456b878a19343b986cf0d92053c43d82a70d3a17cc0384563849e0f0c5f145379282401a263c55d12d910566bc8c8c80eb139c03a43fd943a31648b643fb93be390c4f443cf938627644e984c713910e265218e4314350c3e087810d01060812148c08912c50a3e16f81aa84a725bc4be889912f5076e29889d0821719c43328aa0821316c4520400f8212076c0f7800f029a094c148830f0056072c2ad884507b6042c0ae837b051e0e2409d8537053a158a1c4c503053a2cca085c55b071213fc2868c59039615dc50e8a51146e0d7c1dd8843113a3df40a481bd0196042a1c4c1cb0aee16143fa874b039628744208a50861f072c2ad8845061e0a74565430f90e61b42148c1cb0ab62114187828f839615dc2c287f50e96303a129c10903b607bc0078291051e0e2401583db039621a41fd8f7d079e094a1fdc7ab056e0fb21e7c14d0a36072c1ed8577037a1d3c3be80cb0292042c2868b2a871321a40e581ef07b615dc1c48f7d0efa29021c4c7ab1a52210c562428f851e07ba129d25b04a50a460a688a7051f49b40e582530b62266a129c1cb07b6437c06d8a4083b7042400781ef1456237c51441d18a1a289a096c8df145504264e5800f029a07bc084892703b604b428d813b0b024b3c0e8850d0556023c0d2810f0222027c5a541d1a34e22fc4e4412d83a204b20edc00f03de272c0968109124e0a720e8c9d311a22742096c9d90213053445385aa80630924157906e804716c44df400f83de003c01180310396160454d92cd1456042461c8a330f1e20c441b8f810f8e1bcc1558c8f010228b44a983fa8213072c515858115364b3426b808107f609241578388806304b4007802303de1604018873703a2042414781db03cb04ec28d91a683b7076c0f241f181b603344a841d18786094c015410987b615dc08481f103a21df420a428f87b60a4414784ff079e12b42b5813b191e136435a83fd0ac618cc158850d1581158e2868b2c87fb036c55d43cf879e1df462c43cfa2be0f6c2bb8f7d0f5634a4421850315990a460d7855d14a2289414889ee851f457c31d87cf01b60ac44f341e587b615dc8c983fd0c76161415880db0fd62b2c7b38ac683a33df43d58d29131904262bb855d12da294455689ee8063160426b81d1021200c40edc5b118b104262ac85b1149500c691a863b0196076c0f880bb021200c20edc02b0c7107462c084d70aee076c02481d103ca07c20e8c55903a2259a0f8c5770c76161406d87f50e9634a44f341db8056076c0f2c9850c0626e20edc3db0aee076c2ac85f9057a2f141dc8ac683b748d42b1412d801e008c0f786cb025a076c6478c390dba1b4a0edc1ef0da616c42df412d8b021cdc3d38dc1051e0f3c1e18651217602ec0f2803107564adc0f881db0eb604b21e7c5770b620f3a147c719164e140c14747a78e322c9c2c0873707b615dc917881921be1fa406d8f77079e3e2433092b68d970f6c2c084d70e32156428186ca8e3316c458e46dd908a143458846d398720f6c365d0df01b628aa325c51112bd0f3e5918b1d11422af2147c3db246a30ba05ed0bb0055003e011800f03dd020605d81250ddd00c6377802a801f160432589cb001e4b344ec812f006212b409d851b08161ad46bf91ac8063274c6bf831c801f00c425689cb0c96020409d851b191e102c35a80bd001e00aa05ec12f079e457c05e8a930fbe0ac42868a64825f15744ec40bd879e02f415889c2817b2cf454382d6810315ac25689cb0c96020427f828f0da638bc20886cb22ca1b72040c12f0102194405d80bd22ba15be0888499821a018404b4081879e12641588080893325bc537849914cd04be1e7802b247a0202018c7190c96272c3d38031025e0f8c69487ad1f02219c63543e38a0629a2018cdc100620f8c1e186512176078c3778e3504a23fcc41f812c87c700c42b78031079e15cc54e8a6707c62a8a3d3c02b247a48c43d687b30b3a3e043e3924117e631aa38cc64b13961e9c1e1802b217602ec38c47a7a48600c41e787a7154a25ec24c8a9c8f4f0f3c3d385850ae625e43208aa28f4f1fac3fa8f810e960c746948a6e8e33094435cc10d218e0442325c64d23c216ae4e985750ab2140c5d089d08adf0f3c80182d70ce20ac453342d797b2403215fc55913a50ad62d88b20806315742ac8aa4805f16c4515402383de00c401181cb13ae008c0e58581005e24ec4ec82b50a0614344e982ab191e10043ea89d0856b072c4ec88e713a100be01181cb1276229c4e985030ab2072c6c189d0804728c42c0802312760ad44e58a3310da140c2868a2d0556323c2008a2b01b600ba15aca3311ce28aa011c93b114e02d44e585771276229c6188022806307bc01882b505ae0afc194456d9efa1df452743298832297215fc2bf09422e1452842d783de28cc4238a2a856b00c40f782b505ae0ca4288850312d6229c52a450f8ab22952194ca4f0652036c523855b0c75) (ReplayFast.packedGroup 6 0x135c61c402793b2135c4e9400f801e24ec00c400f85da003c01384d504a737041fe41e587a6041e7dd89d0804f006416b84d50aea16042e2802706a60dec0f28253055614340834253811e043c08880e301c2094c06382818082233a0f2c57509fe148415581078c0e160c3f687f50e8e1d2c38281070dca2a02083c3d30fc9009e013801905ae16042e281070502079439b929f1e320dd45488575097d041e00c82d709aa009c08382ab0a1a13b2083cdc1011e136446c80e1021d009e27f85810032171416b8027050215d425f89d8804f135400c851b1b8213fc16b85810b8a009c09b83cf020e4a8406380e10aea160c3fa874b0b7e0f2c3f289ca804f13546e080270106022401080e10b7e0e7c1ca901c804f146c290877b00320aac26a8111034613a40134227875e1882013d2a105ae48cc11380271825041e1e284d5020e0b5c276d2331e09041e27d819d09da041a27dcdc10222020c04491df00420e7c07085be89db038c070813089b304dc04681ac89ab2a6c00c44bfa186494220ccd8314550ff6053830f01c60814893802085af0bb40078581003217140e582d714660f0496683fb106220dc7c087c70e86422459a9251145a1ad460d82ab0de628aa1fdd10b102a135450b43e385da003a16bc0190b024b344538019039602d40e58581259a0bb4007826105030f14384837b02960a02130c8bf142d085e3318546803f007c4f441178efa292a02ccd290f121b1200fc5591862085c487401985da003c00c801f00b2270c1dc8117025e0a744ec4117802e18ac14389c880b3272c00cc1170032016400b837b0582468a02cc1170032016420c83b9050e289202cc017114e007a00cc11700b2005c00f801909f60a744f740198f96478431586970032277a08bc017003e079400b801f0aee04ec28d88a71872045c2c281d122ee2ea45144117849a1fa202cc017003e15dc09d851b114e045c1e8826100b2157448482d7168a14341608a3d10ee45dc52342d78fea1d2c1ba926680b30f44256851b00b21ebc3d987470f8e1b342ab925b09b229741ba91770c0a1ad4297870684c3457c27d89ef04c227b42bb84ad257a0fc441787ad1f022db435a840b148109863fa874b105e27b208bc017003e229c61c84ad0a3604ec4f08a33022e20a43e38c3904bf15dc2c34117a55644d425f86b508162c6a02ccfeb14b9007e00f81170c8a0afc1f1916d00b2298208bc01f0a56007c4f48559002e0f7c5c084d507f5007e00f82bf253e272c16082d680b3005c1e2837b0e12052c44786c905c22ca44cf815907c2057464880590c91007e00f83b90aee19141e28709002e045c27f85030bc20a1c3a78a1f02920dec0a584ec822f007c1e883b9002e045c1438a1f05c20dec1f08bbd0f561a3a08bc733003e0f441dc85770c8a0bb400b81650ab220643e7863b118a45143f487eb01960d4c02b87c10ad6301414c8a1b022e097c130864707f913b627681a88e671ccc00f477994aa1fdc525473387a2005c3698a551fd61eac7bb9121102a135450f401f803e28b238ccf0d1455007e2ac8017016a0f7c5c0916d228a1b7c50b8149003d1b4e2ac85030fe1191632291930da60a744f046d393de1916369864485af15d41e982d68da71b4c8c98719078215dc399886114591cce1e087da8e331fc451946dd9e1a2942369d19318d20a7405a46bba11e0152322c9d91132274a312c90707a2318a295c50313d1148e5e28a2a89db0b841bd84ec89f715744f744ed8296477a26ec6bd143d0e4635e8a2c86b70b0447f4255819e1452129c0af208e17cc23441d9815e1c64823414b85c2056409880bd836a13ea038cb770da9005e03882ed001e02f42c0801705ce1cdc8d58c16802f02f403882ed001e005c12783c30295005e0ec85810e7a005c1c184c71bf6268414e835a83b301c4176800f017a093c460814c829742ec0a640bd805601c200bc14d00e20f0c176800f049e02f4038802b02961604176800f00e2053429187330786093c05d83ad04f600cc4428c151bf60ddc2888c39002e285a0a5c58100e20534291873300560bb400780710786093c05d83ad04f600cc4428da280e30534369814b00e214340ec84ff0f6e25820ecc6e300e307642c0807109ae052c39b82ed098e389400782530a3215dc2c287e91efa0f7c8018b8123c6318433086df0292032c156908f1c22126c4df8fc51355094e8b6895c83b3052c4aa4071829601c40ec82ed001e094c2bb85850fd63e043c881d90aee16143f483df22be23146028353053225720ecc55d0ab22702038c6d3078a1dcc176800f0d920e440a7887b00e219342c0869d0c1217cc29586dd1bbd052e28881d904aa3f1442e82ed001e285c1f089e105da052c007425583b2217412a81d907be1b4c176800f0b02137427684d722be1de2276c55907be27a41dc877889bb21741ef857721be400c32280cb0cc2457c1dc887b0c9a277c153820918cd10a61f08207172d09562c0825509ae28ca12ac1d907be1b4c176800f146630c4326914520062e040a486610dbe21ec50b842918cd091e1048b9683b307647e289ca83b3091c2c084d7152204bc0ec4247857e272c0ecc3d30aea2f64322414b8aba15dc2c287e91eee205437087eb1f02005c1e092ab09ba1aec3128f771efa06bc1ef920b23c6))) (q (q (ReplayFast.packedGroup 6 0x1564287920f1495015e00782bf022d00b6124812d051600b42ba805702ca28a451583df0ab606bc25b8d3f08de1fa428a8b7f0f4a3df47bb80d90d52478c08c84ab0eba44840a9412d851600b492882ad049204b44fa42ad851649442ad802d00ae316c15589cb1456074437988bf0fd2285c7bb88151f121b7c330851b02ba4664156402f805e27d2145c02d0251092601689ca821304244fc410783de16c450640b5839615d44e882ab136e27142868ba0805b316c016405da4b60a74524402d805a02d4083805d049230b40dc424980ba05462bb84fb0b0d01761e88577001e2774505805d0772156c1ba88c4820f26dc00789c701be15aa05ac1cb005a316c4e689b70b0217144e883d30de61fd43a587e480bb1434504402d8516041c02e80b500ae054401681ef16f203045014151856a00b60078577035e0f4c0b285b113ce283443e83b9049234a41588b7906d61eac3d687a114a222740d88faf0b6e1e143cd80d701a6193428d84ad005a19bc33582dd175605441f981e91166444a15ac1ef24ea06e2145c05d020e270c09cc9c510ce2742083c05d001e16042e284d5039627141b3886b05161eaa02ecc5b00ae003c27680d5020e278c50483b900b9041e06a850d0372041a02ec51b24120dac02e4107801e2774286847d0b1101763d586bb00b9035605380d509fe04e406fc50d1399035600781b9138d02d608380df01aa02d416282b515b10b1605a89e1020e037c06a80b513ea171c515410781be035405a8057020e28c416482c514510b262ad8718858b029c27f813903a1041e05a84d701bf16042e280b501aa28c4191925114560f7c31682c5174903564e580b5816a041c06a82c9140227b406f8d288593035408380b50592276c25089e6859339543d583b90aee21bc6b640d581aa0b2405a800f13da284c523838707db34fc52742db96f2297206ac2c9014e035427f80570272143451e42c9820e02d41648577001e0fb44f289dd05b62ea21f6c5771caa1ecc3e38ba90fee2902164c0b50592003c4ee89e705af0edc45542c980ae035408380b51caa1eac7bb80a709fe04e475b850d146d04e6047841122ee118c2188138820f041c4eb411785ae271a083c0b507a6270c164800f138e0edc1f687ab1eee041a06fc56d0f55035605a800f01aa037c4f681171425037e06f858905b70f443fa874b0b41045e1c3858881bf003c2ce8b9a81ab02d40078589138e191c4eb40b58396275c00784d50b0217144e883d31f7610d441c4057822e28b42818117145a045c05a89cb18620b6c08b83f1016a272c2bb8c310b0a28a43f48f771efa037c1ef8c6123c63e245c08b610292015c36f85e510da1fac3e087e90aee06bc515846f01aa19a43d284a9094e13e4203908f08fe023c8ad43f1822e04a60078298816b045c05a83f1022e04a44fa8c31145615dc5d043f1822e272a094c323022e30c462d82ab139628b428081288647003c27642db881227d214cc9e108e2281a12fc4bf145620dc3e38572822f037c14c83f10896045c936825f0a56003c2a389dc84bf045c12f82db148613ec69f8a4a85b715dc12f84fb169d097e08b800f141611f469f8a0c822f045c1e8857713d2156412f852b0b09097e0078af513b9045e1e884d904be15648c986451efa045c7be874f02923ddc32683d10aee1cbc3968b610cc21b7c02a91630d3a423c2278cb484bf14bc12f4117822e27f2016c1af064600b416d81528a5f136427dc3d115e913660078a0f0aee2d3c23ec3d10fea1d2c631444b87e20a64225852b05321de436983f0870f1fd43a583868897192429743f185324a7c31584fa85af275c4e8864707e10a660e5929f0532072c4e982bf0d1d0a660e5929f001e13542c085c501be44fc16082d681bf0a6426c8a2924da11f44e58a2b09fe0f7c8018b810bca15dc2c287e91efa31848f180570fde1f0c0d78a2d10da11bc24d80d50cd2037c25484a70a42101c2258a2688fb0a6426c926d09fe272c2bb8a2d025227d427f8ba1145504a62bb9251001e13542c085c518b60aac2c187e90fd63ddc3e08f890cc20a9c20281e70c5e28ac847888308fa188c134812910490a6626c926d09fe1b34399857707a216143fa874b23fe13fc14c47338d9a136427d926d09fe15aa366c4d924da13fc0e5868f13a515ce2b985828d1f15d42c18c5b0556072c1e99251001e13542c085c50d1e2742362c3e103e91a3e3fa874b0fd61f041de8405110611f413492b48c930f442a385590a1e2e344f4464793860b2446346458f5647fa315c2bf0ad70edc2ba8c528a8f0f442bb8a8a8a5f003c5098a0f13ba1f844e344d9801e13b429784d9001e11c44f044d989fe16243fa874b183213fc2c487f50e961362297c00f09da281c27f84fb05330f442bb85890fea1d2c3f4800f141e27742ac83b91a52231460281ef06a60a6450244fb801e271a26bc4d70b1113b626a858108e2171226cc3871385135e3f48f77097d135650381cb138d12fe5158a311d6e272a00ec52700390f6648988ff121a1fdc48343cf93be288c50b87f714390d661ac82d907b10f2e47f890d10ce24021e2c36b18ad0ace4f082b313e90b5e0f38e48804f0adc16089da80331c0c69089fa801f006449d800f004e496c453926c804f006400785590aba160401381cb1862) (ReplayFast.packedGroup 6 0x72c2c18203143908062ad801d049e15d40008201152e197c0e880a9109a160c3f587c1110622fc50f42018a1a0802101cf8d0fd108062ad85750b061fa4061801d117e032410081cb1f1a3f1495642019392271c0f1c37b00d503262ad8c09019107463278240816b02d44fc92771482273c1ee8d830ce2036c84940b5816a27d42ad81d1083102d60a882b7016a0f8c00c40b58ab602d4606415183de271493a81cb037102063288081017600bc7fb810d022211cc86841078b46169482b40c9841628cc4ec83d303960d9c244402f8ca2078c15f80bb1c8d006626a8107138d000600089cb1462032400c802f003a093c46082c91451006661c87188003080400089d705b600044eb8201019200741e381510ab6291c05d86571f6228041e88a4f189e1df2000c0c90402006400082d7047d00060648201003205441db801d0002156c2bb8581220e080a000c01d049e23042ad85771482093c46083b71ef6198c0658faf00020d5450d423f84f62942101c86f13f1006606482030032157412480190ab609144e740198192080c00c884f04be27ea00cc23f0192080c2ba8019175108fe064884f048a2902100c201019208fc1948a13003a092c523824d03de21c4527424d8ab600741738a23049a13fc8b6424d849a1fa41f6424b878602ec32b8fb107c50806064823f049608042bb8ba90fd63e046b9855b0db9080612580c9047e080450a82cf170909ee1dd855d0aee1d3442a880a8403092c064823f04020f8a12fc30314a10806064801d049e0f0c02e80bb1f620eb413d862300662214100855d14a20b3c89642018aee213c5288a1d07760802125c0c9047e092c12f8cc503dd097e064823f049600742ad8abb01960004064857717521fd43a5855b1e1a16a450e424b803a092c505825f03de1284520425f803a0b9c4538255a4da0e22125c3c70aee02ec32b8fb103de128450686f114961e645a7423f93ae271c1f1820384062764167874c8407007412788c1136e213c4e84125884a428a064c20313960f7c0d7812524a228c42ba855b003a12fc515825f106211bc84f824b0f821e8c06589f5049e043405480c90f5212e43118629145a09045194217847e3dd2101c1cb07a6049492889d70aea27448f38831106e20e47c087c70e9635cc4ec85a10ab6160c4e388a7253d00662ba8018824b11e410b855d0406097c00e80bb024a0742101c58108f2085c38787390396275c4e883d31f7620c47c082550cfe080c4e242558776157438b8623003a02ec723882d09a901560f3805482970dec0a541c983920952162c8b70681081e10382e8839f073c1cb403187aa00c20a3c4ff028d0afe1c5913e857b071c47b42b5816e158a158c1b311210ab63848720854715f42f04297866e0cca0d8c2b103610a3e0d98b548517198c1514287856216da134c39d0725085e2c08401048a085a124ca0314ba28cc2c08296848b4ac400e40198fd23ddc00c8bb713e9085e51981cb13b10556302821682a7042c53941399eee2e2a097c12f1a0e09a467f412f9cf61964772412d851e06b2094ca0f05ea422208cc231045e337208bc2fb071a1f9206fc575188d036616092b480ab0b0c1b78244805b47fc55a401d805a007406c80df1a0241645158907139601543b283df186230e45e2864d22ba074206fc02d01b22a6c08b40d9805a28ac01680d91452272c1ef801d019611bc33a86690cda156c28a89e1001e281c0f380df011e1ef408840df86de272c2bb81af10da0aac0e886f30c0e1fa43f68f7d1eee1e943a38b89102a046438388bd0dc21b043cb40d9805a04a2027c3df0db500d60aa804e805b00b400e8035039615dc06583d1037a3df43f487ab001e036469f8c4081b3003c8ff8a0a81ab27142e089d0806b270c1dc802d139e26dc00789c7003a032c4e882c10069015e1ac88bf029213fc2e4929e806b0dac1e983e90f561ecc7bb87d10f8e4a24890849f0ae61b7c4e48425187d00b600e80cb001e00b454d80350aee0f440de8f7d0f56015c1dc88f717da0dac4814035806a270c0168a9b01bd00d60168a9b01b100b600e8323005a15dc06583d1037a3df43d5800f006a015e8ff89dc806b15dc1e88da1037900b619189c30272003c4e380d511c5007600e802d006a015648389cb145628a42ad8764806b00b400e8a9b001e00d402a80571482222c4f34057988a1d947be855b0f5648245054055921a23fc4858d3f0fea1d2c312403591fa270c4db8324803b00b400e8a9b120e272c51580cf1a4900760168a9b001e15d400e88ff138627744f383d1076e200c2f08bc4803b15d402b802d1536003c06f8035058e23dc3d9876d0f8e31145068ccb14a2193402a801d156e28da02aca4b18b2206201ac02d1536015c06f83b90aea003c17783cb120604b44878d1d053a0dac904851b095a241448a8faf0f562eac0ae866100aa13bc01a412d801e240c17783d107720f1206fc8fd07a60c942a982bf025e1ecc32687c7003a037c2c44057805a2a6c02b811787b2272c51880e91455015e016805715360f6406c811707b215d416383b911ee2e1415e87ab0f663df47bb87c70e9e31142c4814914a227ec27f92891f121b7c3308055006a0a1c1e740d993ae27443fb89c280af2a6c1ec805701b2045e4f680e913cd036616383b91856)) (q (ReplayFast.packedGroup 6 0xa6000802885d3000485942e7800224fa16ec001155d0b6e0008a7485af000457642cb80022c22164c001160d0afe0008b048567000458742a980022c32151c00116490a760008a94853300044ea428d800229f2143c001151909ee0008b1884cb000455c426380022bda130c00115e1097e000896884ab00044da424d80022b0a125c001157d092600089ea848b000451d423f8002291211cc00114a50836000891084170004526420380022c2a100c00115bd07be0008ad683d7000454f41e980022be20edc1c3139107466c48d910872362a0e7ca310386275a0e4c09f020a481a0e2ca33038627620ddc00b00120ad407541b9875e0aa2092c8370eda20d43a4857b01b619c41b08125094506c6385870d004906be0008a2082b3000452d4151800229620a6c00113fd051e0008a2e822f0b046ee4035806a0ff2084ca3905563e7a074c82d0716427206fc0011421035e3488cfd0106043a069cf8d0f5503365778939038e03260648a7b0d7a29fa064c6bf066903060608cd517663c6c37b8f6a81831ad43e68bb31eca1bf478e40bd86a2051c8e58c4a8153000455f82c3128d015e07c8d5e80930f341df83e917aa14cc131402b86d6079c08b402380022fe200fc001231100760008b1e802f02340d54001803a24ec000400f88ea015a000c001001e007c00b40198e120ac405e40018046281c0118049004600ac000895b0152006406489dd140e0f4c1dc81c48057008c0158a0680931a9c14e8a148057008c11f890300562774163823880470124011801d0a220742024c02300920334000864b0a22006405480c900022634286896512c21fdc060896a819b00043714049803a00ac011898d077a192c28883d311d625541518c2712c9008e06680d3009215d400080d700462762024c0cd01520064000857501a6035c024849d04060afc01780030046042206bc4c7095e25b2069c0d7019a034c054801901920a6206bc0cd000206e44af40d38b3a2e1a066c1b9003a03344e583df0a4503361778907076e037c1b4880c8167093c1f08893029e016612783e111263f0c10483b303ba09f202bcad90cc62b4a024c02314a100b67f4869c803b007400fc0010055006600c89c500320f8c4e3801f0aea00644e583b706d23ebc33889d0803f006400f800112a9006600f8019005a02cc10081ee805b012400c801f015200b45018057018205444fa40578032012450088cb1acd00b63e983df03de15dc4fe802d13e9012600c80b3003d00662d88019003e0f8c066820b1419006600f800107c616c402b896514a202a42d88577035e19340248a0d10fa28ac4f383b706d200647d781b1050e035c069866f0cd60b740f4826500b1015e2d8801f00ae232c38140cd8b62015e0008964805b0edc282401f803e271400f81db11f9008e2ae857512e9007e0168023003e280c2ae820c803f008c1f1802b003d008e480823f07c600b4074401f99da3df43f487671f02039c00e802d003e16c40118b4919da3df43f4801d0ece3e042d88023039e033402b851903d5008e4ce914f004503a62d88951126e080447c402d803e03a401681ef005600740a680c1062206e44fa402d803e03a4015800f07b6053406085b102b233b47be87ab056634a401641598b6200741ed857705de12c486f9003051a0b2a00fccf10056007c3e98158803f00742bb8ced0a623df43f489b910f2206400f4159803a0f7c2bb81c9131e06ec56940e981d20564207802b01d2271400e8e59106e32a44aa41598aea03a44908919176e20dc3e3802b003a432c47640e9848a28040ac80e913f609160ac8ced236e14c411f8f7d0fd2162428889bc82b3056449982ef125d05662d8894f005616c4332867f0c4e24a205ec3c306f602f40a582e1133e056419542398b7a256a0f8c92303e229e20dec239037905360a6823f80560072101c20314b9082e10089d08407275c100c693169107c606880cd15450746263896d114625920e5c90d01b624020dec1f11269054e1db8367059a0f9a085c127145904264f781e71429035632b8e34819302ec32b83c71f6102d64d38972816700044ac40a98002053202ec10b02a629da00cc57707a2006202bcadb0b622cb200cc36b039648da000c019003a02d404781110176015c514801d000202d40478111017601744e740578032007405a808f022202ec4e792510211006600e80b5011e044405b8c5b00ae1a446e08019003a000405a808f022202dc62d80cb0b0228ac23789cb07be19d433083f7176a1b5c39b80b280af02d462d80cb03a200662ad801d016a023c08880b718b6032c00c869100ae2aec6e089c680af0bb400e8001016a023c08880b718b6032c00c869101c6156c05880a915762744237805707a619d44e486610cbe00d494f80c8803315d41e980d5039606f47be83e30f5647fc00c41d1945617044fa40c98c7627644e3836b105a1afc41388290e8e12043838623245902d6000801d010202d40648a37139a0aac51a83df1a7e156c3f48b7f1f1a1b9450c40c9803a000404080b50192273c514805d849e072c02e865f03a20952064c01d0002020405a8575040228ac101884d0ab6000400e80c90cbe0982101c01d049e00040e880c99396156c37987e91eee03241fd8a06840302d42ad8575003a08044e8850d117e) (ReplayFast.packedGroup 6 0xbcc058811085eb185412a42f381d601b41748255000e431428e861485db006c00a80ea8347068c08983710a9104862a5847702420c347ea42e985ce04440f383c701761f22173c7bb000d0b6e05b8fef05f10b6600d82ac817b02f4235810885af042430a80bc82d705ac0bc817519090b2e27482548593001c12842ab83ce15a4128429d8bae409a0f4c7ab1efa31140f4402d89a200b2148c32f017d09c6387801e84db0de41ba89a080ff01fc084426588d20c8408442638652108212ac46516be0422011c0230419094610692cf005109362028108848b144c08441538f56054a0fec57d07be3df47bb91e30e5a052436f880482d305a408941579b6636ac21c8dae821327341228109147e055c3988a3d03fa450c3d541fd848a042451f81570e6228f41558d27144d055e1228109147e15a48974109944e0f4c12287bb06ea042208fc74103fa093408f811102ae01bc087809f00422bfc02180bd0672094412241fd8672094408f824d0e820ce40fe814906a6083412a80fd02b6027c1204255841a03f457f8043017a0aac14e830305920f7c8f182d9064d09462bf83d517d1047e19c806f023e411a0b1c1c311f9047e1268741067201bc0fe87130bfe17f4190814906a6058c155811f09e615c42bf829d04aa0b2480a87690f3e0fac196424d867206541c141899e8e062466f4241821e4b3c07b820c8423412461d420f852212d413642039fd213d2100c51f034907ee0b292cd03f6037c0a383730532080412482c11bad08060a38373178200a4106800702b20eec6eb82b7029a01ac17981ae83f7051c14c83d102ca4b3410081fb05da051c1b9800702b2375c5b98dfb0582427439e838b06b107ee17681fa840308340a987ab1efa07ae622820a815315ec1054051828e06bc10583bb0f69007e028825f04060acc00f402b81be0edc0a3401f82a2080c0ac801f06660bd4076802b0c9e07ac0028a9701522fac108837d1d923b0423d820083d70bd432783c7113e48340f586d704fa083c128920706fa23920f5c2f50c9e2fac02082711cd607e412085a70b460514375837d1afa3b347608ecb098207aa054c37d1a0500ae19980ed015200ac062824d04920ffc5f290131c5a31b2015c2630056099200fc15102b2080c0e9802905ea0b2c142837d003e1aac1548e1c803f0a1401480ed0a3612b416b86d701ce007c69142d797d63f847ec42cb840603b40e9802905ea0df40548dd685531b940d741eb8dca0aa2068c4cf17fe1a0200fc01f05b603440f5424d81da0932101c20302b10ace166814681530b34054424d85960fcc126405180a20a62101c0070419014602880071466070c42e82b280a30ef402882bf02ca0d04173802905ae0da4579405182ca0e3c1a083bd057e0b9c174802905ae01443d58f7d188a080a1dec165068221721c7c0070e6d0cfe047833f11010c7e1d38ffc85ab2d8c19f426d81060c7a12dc5cb049107ce3618a5683cf15a400341158f264202081c5eb1b8a1ff46df40ad87c243ea02ac3e105a900ae06f802b01da0cd40a381e7058e0ef423c825b018a02b4361823903e601541368783071e0452015c147077a040c3c387850f3a1eb401541f38f0e1e040768147058e11e412d80c5015a01560f3825b00aa07cc122410381da0cd40a381e7058e0ef423c825b018a02b4136838f03a6054c3d687b10f361d5c5d38103048a1b0c11c81f38a4e07cc67d43f3841a02b411f410b8216281a1f8c41b249e1d421f6cef71dfa10ec66743eb8dca0b22177c73705de3da2165c0ad0491080613d8201227a0b2a1f1c6530a99008e3428022879f0f3c1c143dd8c1e2d4430a422b9b4a333c0bb8f04843f087c63d8d39043a34c210fc22b18ea087c639422b846e08aa1edc003199a487c65943218642494c224843f1e690f6630281ce858b0b144e7405d93a2070c515400f80ba070c00743d58a76150a1e7c3c319f10f2e18b82e107050f162668052877f1eec5f08420876713a48418b5e875b422c14242c5838628a20b4c8b7058a0eb40b481831b390eb664b816d190d0e762b08bf0872f14f43fc439397de43c217dc73d05f63d62093ca13024e295219bc6bf077619cc44e83370f590e362b488488713166482a8592870f185439e8eec86cf010c088436187a61b6a124c9c304920d843dd89e886c309241b0836713da1cc44f789e106b2255c44a831d13be20840ae8f770a3e43c440a86df17dd0d9e342824906b2255c1b0905521e10d8612483592202255a1acc9e103860d644f6885f0f563ddc8f389e686b3070c1bb83d104920d841ac85170e6227a47cf89ee86c30d9c4f489e103860f44124837706c2457c45883ea86c30594124873106c10d9e4f081c307a209242bf83771f3e130c4f7436192ae0d664f081c307a209242bf853520c227a432089ee8303052c4cf417d8a9206040be8c86830306045ac8d68831b0d6420a818d030a31f21accc891b4e060c6b543579fca19e21a8cb3b17222d040b48ba286831c9c5b543378a5a43ca19ac375028d0cce0e9802886570c1c1c243298ba2175c3514325a48a4202191c1ef03fe0afa18fc19506ad0c461dd910c852b117401e8420848f0f8437482468003000414a40078002001a089c00102250c0e000831e85f7000420642f580024802177c00115f9)))) (q (q (q (ReplayFast.packedGroup 6 0xdec4e982b11a5a0b62161c6d90562274a15fc1a10002065412542b189762b82157c0010342446a147c28f1c1a38841748e02852737fc1958e12851f0a3c181832b1bf90a3e70582f31c0105560aa813c84c314ec5f7904116e9068e5208a4f0c1a29420aac089000206540d081a302a9090e5258f9f14a1068e2bf835317c214ec5f786df0346432451541a397561eac17f4155833606840ca8001011e09842bf808906a605548308907121e0fd448a4155811e244c0d081950002066c130824b0112241c48782cf0345022600081950342066c044811504860984146828f052624341518913120e0b3c0aa42a3920e15fc5f0906117de245436f8b9d10290a4e0e38a291456033c2bd846f17c214ec5f78b750dbe2054212901910690a3e2bf88fd0526275c14789d0852723f44e582cd20c227641e9839c851f272c1e981e684c315948b9824b8afe11441ea84f4848704541218067012a00040d0824b0aca12b462e424b822a090c0448195034209ec1468067012a00dc01e828f049609844e7428f849623f2146ca2d13a6071c487427b84f60a1e19489d284f70ca448781c7145909861268d0d01e23e946a6424b891e0984485824b121d098624781c7145228b4125c24d1b5a3e9443142438342065400083d516e9083e10781c7072228ca107c90f0d7a24520ffcf3b1e5a0ba47a541e98aca1f120a9c2f31e5904f600081950342038208ac1a1032a023c00080e18afe0f5409e82d88113454c0004083838e016e1688a3080570b0c124401d86b6241a000c35300020dec00e808f005608340e9805b04c20a3416683d103d20f9a02dc147003a023c10681d3053207ac1e88f7d02a5007600e8031841a074c0a385bb0f563df40f5401d800e0224000837b032a06840cd893d0e6e0b740038031003a38a46dc8eed053206dc0e886911ac9007608a801c80630bbc1948238803b136c256840b101100061be8333041a00740418089078600046e0828e80033704199820d011e0b74199820d0112020c003801d00b6051c0478031010200041c34031866608340448083000e007402d808f028e0f4c0d0924b0062185417d40318d0a007c0e880e0803b0ccc106808f00620df400e81ff010602240ca81a103360b546e081d909f216fc15385f5073e0e542f48ca10bf107fe0ca83d3000e022434882e302b203840f7c2c1049103861ce8238803b0df4199820d0062001c0418089032a0684519824b03b2007407086c7041d007615f828707ae0a9c00e86610af61cbc4188f8112a644d4151827b05c60c3a018c333041a023c1a98077186a07fc15f824b03de0c8c15782dd04861dfc3c580310526032c33080070e6e22ea0ffc333041a023c1a98077029a06bc00382b103fe0f4c8d9873d0d0a007c1dd83e90f621e0c16e824283d707ac14c433383a600a41be4109889a0422197c44502110cb622381088657110c084407d80fa0422194c50702110c9e2208108864310fc0844303887a042217cc43b02110bce21c810885d310dc08442e78892042216ec60702110b6e1b5833685b3147c1c9418186f60602085c10b12bd09de22c827682c707340b1419383260f1216bd061000d077e15581de856f43e400342958ba20a52156c38d059107c632b82ac836306c43a241bd837a07c2158c2c1056e0b72150c2f905da04fa145c509021109c639d87370d0a09c213bc1130a4a1d6203dc07b0211079e30282d1051507460a682b7028d067642587d6831b166c1df417d820203da0b5c0f901ed05a616f8ae482af09546bd86a0823b40fc0b1890681ab1a4415340d1835a2b9408940b7831a05ac0be4011834a05a2007c321000e1eec00381e720ea03540898007002243140f383c70a3a0fc4068800f0cfe093c08e80b700760b6c086411d802a042404b83b3027e019c056815703a20e0c13681671bdd00560068015012d016e02d86910219034600390c50c29003e1e380d5000e1c2486280d1023a09dc628819d001d09de30280d0801f19fc089800f1ea50676089824f182a0de41ec8f06824f09b431a836c823b385464e8ddc81a3001c862801101aa0b9c0938321033a04740f3851d225e1c6c5808a471c0a02dc08481130c2a025c1bc806700ca03441958dba833b03541908113000e43140e74127800e079c83a411d800e079c83a81e7078e1ca4311863f0e4a0b9c06a8011000e16340938039033a04fc08e82d8824f001c28e8007078e079c173801101aa1ca486290f10226049c13b8499007649348dd412786f2049c1c28d80851f016c65840d58022001c5dc83ad01a909de13b83cf06290296052810c83472f5c6ec418d831a2e4c0b68177190104861ee80bc802300440f382e9017a195400390c5024217c4307412185d2004400390c508c60b5a008c011021d02c62ff85f304a9004600381e7162a43c400880b101c6038400382e901aa0084158812106fe0dc40d1851d09d206ee1f68108824302c407180e100420c0c18083c7049e0ba406a81e70e121a9436382a1051e02c417980e1049e0ba406a8007218a0f1c2d285ad0c86125c13e8c030242183c165401186060bcc05880e30602038412782e901aa001c0f383c70e120c840a081bb0d8e0084008811d0aaa11dc30e8497024209f2190c00703ce43c2181c57f000d0bce28b80068163) (ReplayFast.packedGroup 6 0x2dd208bd1c5062a4914309410b821605045778d8480a702f402980d0822b0c9c64a40e99e12342a06fc5a5082e11da06bc2ef192902a67a78f2f065e3392028c0070ace00a4089805101ae058c05440d99932085c64b40d780a200a406b903f120d035e00380a98ace00a40898e1f0b1e09147094051800e159c01481130aca01442c7805901520b14797824d01a7274c0e18a2c8153001c028858f1c3d020612380ea80a3001c2b2856700b2020400385670052044c0548245000e159c0148565017a09840b080511db2416c19c85c28153008c040c0070ace00a408985650a7214ec04080d315ca02a408d91e50405034e00f80ad8be2307a054c081000e159c01481130aca2b9409f803f0221020601480070aca0aac17085410a7214ec13080dd02be13cc00f877506861ba43738857238a06c48de40599fbe123c08840519e4a3b6478283e50259012608281688063070c1dd82f713a500a6003851f02ba0dec13081aa80470a4c70a401f8a7214ec80484f2800f00a40118147041600c400381590776007c124804900a205340e8878f10721d2c1ba881680a30dec0f1837504210126966804906a60552014c14701be0dac01481510062001c105814702b20eec5f3402981be051c014825f259a0da4024c0230532082c018800702b2007c12481470b6219cc069814c8053037c0188049029a082c0038159003e09243c7802910610126011815d04160a642bd814707a200c40038159003e092412783e1005e02b484e83010e6e20b44108f770e5e205433086df03ea0a9402c820704120d2c19f869f04f20442014cf8101d1008e01181d10091008e0118029028e00c40038159077606bc10582990af60d7412f801f049200bc84e8895213208e406f82e301ad01260d7814706be00c40038050804706bc0a3835f0062001c10581590776008a014c031000e051c014804902a21cf43028615059e3bb2024c031000e056400f8249028e0eec0d7820b053215ec1ae825f06be0524040909d00520b7402480cb01b605341278ddb05520e5483c889521321d4c41888330472037c7c0874702761c5438286b523f901260d7820b053215ec0a383d103aa06fa01ac2ed075500a60a48031000e051c0ac83bb035e082c14c857b06ba097c83c88370eda1dbc5c4402397ce054200fc01f01be094400f80df0052008c1298147003e037c16083d30592056411f909d0c620dd418840238532008c0a34029a59a00a200fc1470532007c011c14d0c06082a00fc14707a60ee400f882b0e96036200fc029259a008c0038159003e06bc85b9135047200d411f4029822e051a011c147041a0b1c1e983b9066a0fa43d58f7d041a07ac0a3401f863600a400f8159000e008a014c14707720a64014825f01520d72014c029028e0a6428d8895047100a6014820d009205f40a383cd063604541be82c1073a09040888dc10472495c102417d828e0d7c1e6823f213a18c416083108093051c1af831b058209c47674029828e0b1c0e9802901be0d5435f804882d73c1c77b82f31df904067048dff05e6385207fcce505f23cfa07cc84b033a262a076cd0f05d2346a059c39521dd01460ac81af079a0142041c3e1049e18da02dc3c317ea02ca02bc05702d60acc16881010afe016c07680fe80b70184034806d168616aa02bc05b01da0d0491f8057232a05aa02dc2d102d60404041808701f2016c15340f9868a076202dc08302d60004080805b010e17d46a085e901f20884757416b856615fc0b582d101060f5400084f301ba3c3a0b5c16b01da01a407fcee701fd05ae16c82b2825b28b41268a28820305f4096816b070637bc0808cce82fb05ac136412d81da05ac04c40f99a8e03e46f74083810603dc07c8c78810701dc0be405b8002015c1688e130dfa37ba02bc0ff02d60acc16880ed00b60b34429808300ae1ad40968001010e341477391af04dd04b607c810101da31e42ec88b880af03e408080ff05a203b402b8c79025a338c773837d0612467202bc0ed00b605ac07c80ff05a200040438ee71aae351c02b86ff0dee35641618d6081ff05ac16882bf01fe016c5cf8d110002342c37e86ff0dee345c6898d19058718242f442bf859a272c50b90fd145505ae15f816b01da0b0a15fc16b01f9085e1958c9283ab1db441b907882d703b40b588b901da05ac680816b01da0b4417d812d02d603b416882fb1dce01b40739059049e0994034861506fa194410b416b85660b44076816b006e02540338063057e0d042bf81d4857f355c03383591aa20ba46a582bf05290d666ab8d590606354219bc3371a9a354c1798d62866f0cdc6a4832b1aa90cde17483031a9d05ae0b5833686830b34538433785a231e46ab832f06420b9c6a58d5121b23562199c001006e460a191d24501810c3e70e88870dee1bd471042ffa05a051217dc0372315071e51881c713ad0bbe70a832d1bfd0b4628f82b285873e9467742b1856228a215cc9d1038e28aa041c2b913e9016e041805b05a6275a15fc57f18850ad61b1890481af0ad406b42b1939e071c48540b7816e134c05e42af975a207c3088fd083f7147487c41a18d660f8a0cac3c1049105560fd825e81131c7418e4001800243c40d08089000206541304089855e05540448001032a06840cd88530e620f5415f88230586)) (q (ReplayFast.packedGroup 6 0x13d4279826b04c2215c09b82951fba0d9c110804305062fa407e8249031607542e54137858600a41a084f306ba328416a82c300520d04279820304d6215c2f7813706ba1bac358861308c6000418a831307863ffa09bc35d00520b0c09b834109ea13cc0c885ef06ce118c14f43678ba206321aec02902ba0d041ac41e9856607a40f9800b16b90c164838915060a243a194c261036a3eb2182c3d12035083e198855483371b64577817c80af00a414c820304d60984182820305aa015c1078029053202f40cd819105b213ac0ffc0291a09015e101826104d600a414c830503fe00a414c82d50652000434a82030586007c13584eb061e3b14146805711fa241c48a8895120907fe19480010052069c101826105aa08441358299060a0d74230808f04be1bf40ff435d89e20302194c0290532080c13082d5034a06b408f83291fba31243bb822106ba34041b0869701fa0a9c46d821f039648fa1b0c2c306690d7619482d50406175c130924f00520a641a082c3089e1a6c54284f2865300a414c820304c209ac05e83058d36246c59b420f808e1dda0cfc37b033e0d0408d83050336233a0eac20f03aa0a32047c08f1e090c8e161801e811f3bdc1748efc803f023c00f832904f209ac1888001183e17ec191432981ba007a0d4c14d183d007e00f82fb0002023c18882790a823c1402c8ed90352097e7928f3305e63d120d4c22d00062e0c357401f83520bec047825f003e0ba418880591da20f94194836300a22c0a003d149000d02ae0558006802f005c00341bf837e001a08dc11b000d0d6e7e7800684030804003424b8496001a151c2a3000d0abe157800683f707ec003435996ea001a0f4c1e9000d09de13b800686af176400341fd83fa001a070c0e1000d0d5640f8006869b43e400342d985b2001a1a5d12f000d0d1e3fd8006831b0634003434390a2001a1a0c3d5000d0cfe1cb8006866b0e24003431ba1aa001a188c865000d0c263ca80068603201400342fb9f2a001a17ccbe1000d0bde456800685e31f6400342ef8c32001a176d0c5000d0b8e29a800685c3417400342d58f76001a168c59b000d0b3e7e8800685931d5400342c38afe001a160c58d000d0afe28b80068577147400342b38aca001a155c529000d0aa639880068533166400342938b2e001a13cc593000d09c62c8800684df163c003426b8ad2001a130c567000d007e003825f1f2a023c43285930ad2001c02c85990dfa1bdc0ff8f3d003e34b212fc0011dfa001c7ca808f05d2001c000808f10ca016477b41a99c26001c0d48f95011e001c4328059036338241748dfe835303740038f95011e219402c8022809f013c4b5414d8cba003c48d40f9800e30440d440b98be2423c18c82a6809f001c08985d9000e044c02781110172043c2b380c30afe3e5407c806d09be134460f8b991fd21554051868681f3001c08987bb0ace44bc061804f029a25943f1823901f10536003857f022202e4087868504aa063424684850b461694343867d036103e6331814c809f001c089856717c244bc02780bb020a03e416a89650c0a1b4412bcd3d1daa3b6c24d825681f3001c089804f0ace44bc5f080f912ca256430286671db6095e3f18ede809f044c12b810d0196013a12bc0070f76159c5f08fd1092a08847ce404f88da25941b0804f12e5094e00385670bda0d5a07cc685022602ec07c402b975e001a00ec02b003900fe003803f0f76405a128cdab1b5e0bcc6d94247822202ec856404597d6011405e42418012201a11fc8b51d5508e69378221807a0d9a10bcc9502e2333a108c5d7084506a625a8b74815715fc028852102ba182c217869b0d3202ac27c9163069a13dc5e784b3075e2efa055c6990d3601440ae8521085e182c39886e710ae009412c821116ea152c25a862118060bc41d383a10732095c0d48633245602aa108c52101ba06aa00bc15d00a214843988211002e0d3437486e7042e077434e42178d3a41a4079421182ba0d3437483a300a2148410886830b4a3f4c68242118afe12b42b2861f0d0508365c780c884170b9c65f41a18cb60682103c0c915de24e4103812987761afc0944207a1922bec3618b3280a30144880800680a3007c014c51f000d007e0ae802900a206ac00f8203a1e2001a0facf01052a3bd2028c00702ba0382014c15d005200044a4402982ba423c014834717de0b640d28051017a17c40fa405180a21cdc39d87730fe500a63748fe3005207d618c82408053057487887bb034a00a491541f3989a31441738b5280a3001c2bf8865000e147c2bf8051223e1b62028c00700a243c20f5c28d065204ba0f1c11d02250426260810883b3044462480bc83ab1af449141d3a3ce198c7db41d1870a05420dfc5670ebd06c624582ba835f345c135824882fb05f4796416382c637fa0a6c14d19c105be0b78ed081ff03fc797412f825e09220cec19d1e4a335c1908f20833b067419782f91e65067666c82e919b505a60b48f28829b0534795417d99c60cbc7a5416f997e0be476a41699e6e0be466f4163992a0be470441619b6a385c0b78cde82bf142c06940df8b46037c0098fe282b30b14316824882ab0f2c1c241519dee333c1968f06829b0be479c41479e76338c17c8f2c827f0cb466f413b8e364092096c1f31429046e2bf80af17d2) (ReplayFast.packedGroup 6 0x32c087802d01130c8c04440a58196029407881231d3e0cac1748ea901ba3a82091ce9f065e32ca078c10f0646207440040a5983a0344051c615005b00b419f82990d360d540518113048a0294056819c81470adc191819d05aa028c0c5805102fa066c064812d0d7e137444a8a0e805b00b406cc2c304f100b614c80bd01a2019c1308023005902961a0816501ba029409790bd021902960b28037069e0d62051c34d05aa215c2e782c30daa1ab47d184f6811309140274087838a1af4069407181b203c419682e71c01012e16281cf0c520712018cb4d03a10036006878c8047030c311802304de00c4025863f014a1392025c031004613a40388031004639c402587e705e901c6018802304de030c311863f00160cc4272404b8062008c137862301861a6c31f804b057e13949278255014a39c40058330809700c42748022806300c402b8112806304dc02582a90d36008c160826f01460afc09e80311466021c58b86bd026217542758070810f028c02582a9004609bc160869b026e00c4519813d02020afc27f862301a61af4043824d104e1f742628123027500c609e8101057e13fc0e189d3058a07142af824d00621294044413d8c4618fc06180a509c504ee1288167019b03346c840a3826e012c34b869b004609bc09d813d0186188c31f81010146138a0a2c919125a24d449883d10c81028e84780a30a9e0a9c6778900827b030c011826f00961a6c311863f026e04ec080806d1fce138a09dc16501c104de01182bf249d04ce76a82f31da104c67aa81531e75012e011804b0052044a025c61502ca008c160804b026209bc061809904aa3f2492787e706a21324005820e809704c401182c104de030c025801f04aa029461182bf00521dd4011802902260afc00f81310096040406982c5049a36240b38daa814b028c0528330826306a4061802304de0afc014924f022604c400980670c2a035c19884e323ca2cea098c023057e493c01484df05823fa47f1891b0cba03845e480d70e7e07c208ec24d1e59008e08e861500ae008c09880990179047601181310d360474068842501db001c04c4023826204cc34d811d0646044c16a802301a603b416241338262053400f8c1f01a104c6612811d249e0acc17083410275047634d811c81e303c406c411d817a0b5492740f19c420cbc70140cd9b160bcc6c4404b84421f9a00fc69b0c29005e068819d0586033413c831104d6007c025801681bf037c1208fe881bf03c406184ad05860acc0f9855501be107c17e800903d103c63ac841b091e10742d18b6704c903b6126828b1e49024e16182b301250346068825e81c304745be40cd8362384a047c2c304f20d0423082d1194213ca00fc007058600a400f8051011e04f40708191084a18547d28333051e033419b82dd01da03c415a40e180520382066c0cd1e260ba477d40cd884a0bcc0e5409585722432047c48f04c2080a043c5610e21005e158828d049a1b6413d80cd1e61001e1618029003e00040ea8087000e180400b808f012a00ec09b82350005023e014860108c20b0c13c826b0a7e0a6416a80011e1e341427886d91fa6069c2ee81f5011e03ca00bc00703aa00a40008ef70dfe3c92003c1d5000e005c793408f805200040d3875b029646e200bc08f0076005a047c0dd00520b0c1a081d5000213cc27a8ef51cbe0d1410d8e9c800f00a4161827904d607541a082d50002007c047808d000e115c27984f50dbe215c0c88017062a04c41038e0e82630a340668d8f097a3d0a00bc0af1769001e00380290002118400b81a709e23c3a00bc0011fc207fa003c02905860cd4014808d05aa00040038f0f00520b0c13c826b1a5a07fa003c02905320004161827904d614fc0ae8695000e005c8dc8d0503ea060436c411b804a053c11340178266005c0c088c30289023e014808703aa0d0416182d50002007c02880952296046c01d808f01ba000c783821b1d51023e1a082c309e6023c213824a810f075416a80010052018c9118067010e0194028822902620a3c19b8db11e8206dc143422984b20a0419582291d390a061148ea284b33bd41958efe84973c8c7a08d8d097a0d8c50f41f586161c7a0eac2d5007a07542ef818c83ab0b0c014801f17b60a540ea8e671cca0bec58086f91cd107561618029003e2f6c201800103aa3bfc0fa82fb16021be478141d5852a0b0c014801f17b600f40ea824b012a019412c424b83aa0a541618029003e2f6c125834102ba2fa412cc21b1d49075637f82c30052007c5ed82951e820bec58086fb1e8504be002812e826313e42f782c30b55034606881311e4d072e77c83031de904de783832b1e0904c61748f3481a3097c181832b1e4102be01482c3066a012e0148299040609ac161818b05f604dc22b844f0862370416a80570d3202ac0988021234e034405782810222012c95180fd01ca0c1c48582a71c0a24940ea8d43034b072c47e40ab80520a6434c818b0c1604dc22b85f100ae096401280ab06f6067c05781a509e20fe418388ce815704dc2f8818b0c16015c01482990d320964012845705aa06b40d580ab09e202bc1fc830d1625062e09b85f10316184a12dc00504b5062e09b80290586062c0008067238a007c8a5418b826e014405785d3119d04de1ae82d500ae00a416183410406))) (q (q (ReplayFast.packedGroup 6 0x20c0b0401f803e117414a809900f30afc016401f814601e400f82a7235e17cc1f081b8803f098435b8493059e1514055801f0525028e13085cd1956124c35b80a300ca0a9c06e87e3052503763058252814700dc055809680f3053c129402584c200942c5863d0c1d01c639a863880670d5c019404585860bea019c07900a200cc06e80e9211e011406f802d00d20b0c26f8329195e00c4094838280a3019c01d8096808b037403c8045211e39bc657404581ba03a402280791cde0374074805109d201c2028c0791cde037407480bd070639bc84784e700a2039c5b7853700fe23ea03cc0dd211e109408a802909ce13a405180ed00f20e0c02880e7043e14dc16e807f1296329a051c4df09d2139c01482c3211e03cc1c1838501460e94194812982a6020618c806d0101045607480dd084a00b407680bc80a301441f080a281bb17c430985d301ba423c46740e9a1b2045484781311f960afc0748129025904c6847811507b504b6754822311f504a6074823d11f503a60748eda822b019c07d410b8e6a1b2a07dc451007a025e06f809681eb03d49538003046608d466140f5800603d46698231197903d611791f481df118c0ce40e984163b6206fc02900020d82003c029000e0c6c2128ca281a3169c8ed40c9914e0324000873481930acc18d405d9456032406f80d106ee0f4c02e824281930324135834a81bf032417140d180022592064c00112ca017406482a914a1032651583d305aa0aa400083bb01be3e7c84480d106a60ddc2f388211312032206fc2d5149503461dd83d31f3e42241bb8b9512f103264c78ae70c822b8a060cdef02e63692038c0e100e1024e15f8092815f02f406f82648157117c17d40a19e2a05cc6d4409580020382047c00105aa05040fd86d9058602340478b4d0296042a047c0010709005e00b8002811b000408982bb05f5015e24d8d46808f02fc08d4005800a391c5da4017835e3d72000c2c300520bec000801705aa106c33d875900a200a465080c1008e176c1be40478002014400b82d50836328400b800105aa19ec3ac8029249e3f7c219802d03d633ca00bc0010052011400b819d1f460004028842705b1005e0008045005200b416180dd05f6005a022c029017a03bc068400185560b541ab800100ae06b40d5808d09e2011405e804725320302022c2ab00ae00040d681ab02ba0d0416180af008a2fa4589408d84ca118c023836680af0aac1a0800105320d5c16a834d00ae0b0c0468007064610941ac84f302ba0d140ad86df1a5a328404780ab084607e43008699012a096c15880e906c60dbc1ba8aea812b072406280a1054e09f456783b5012a081c46b409581920254146857917621cb441888331f021d1c8448701037a086c69940ef884a001a000c2ab069a0b540008115040242d40cf8341058613d421882d90dbe0d5c07780c90252054467180fb01ea345c7738d5e82530aac1a682d5022a0b6436f80010402067c06481310221032657780c9025204b20a8c2d90dbe0aac16a834d012a0a342bc82a3123a496448f41318556000408a8201033e0d0416184f5084a0b6436f82030aae0d5c16a834d00ae3fd4906810f019604c44e583d313b246b44108f770e5a15e44e841318dbe0d4c2ab857d102a20c441988351f021d1c3a48119235a2944164846f094646343804119946628a48d88a0681df03bc7fa920d021e032c1068e1a81df044408c80ef1a020bfa08cc9391c350456000835705aa0aac0ae8115017a3f7408f83da822b02bc1be40f184d60be2072c119197e08dc76d409d9c12045470a408982a205d410b407d8186138a021c07d02d6167c15f80431f96022203ec02900d201fc03e88ea8113337400183db046a0ce4667406f80de340420e406f9a023b9c0728f9d037d010e014804300d205ac2cf82bf1f960224340819903260c540374089805241f2037c26d026237bc68488d4808701a40b582bf0112010c7ef8595090a030c15f84211f9600a427283a9073622a404e831700de0e0403c406982d6167c15f8111008610842708fdf09d2043c0618069013a434c160804304c603c20b5c2cb032e0d3c01d88d321da178a0b4cc8b1b660cb46d54161870609b40b54153821e0434033861a829b002c009801b012e1c8a0a5c1c301a603248fd89c6827f25640e189c4827b0884210413785761852099c137026605a409f875904c249bc0219113029604f4149414b99be04cc79b83211e8d04f609b813302d204fc3ac826124de010c24a8551008e337c62a813d1a2a364c70b817b01f600a4475413f827e337c19082bf1e8d04fe0998f36827b0b0411c8111044213248698806826f04cc66f8f51064e3cda099c137026604fc7a84137826617c48478fa3063204dc6ad813d00521f8c153810f02c214da09eccdf065e3d1a09bd08f0be233ac755821d0c26174c001413382663d447948fe900120b54937413399be3ca41738f47057e3f2c9324131870a2d346c0412f82663b6a091c1cf009d03c630a80d99e7e33941938f5881470e145cb8382805b028c01682c305aa0bec24740a587920baa051c02d02220364044c2b304c23f7a016c0a3014a00b404480bc814b034405e80a5005a3b646ab8f45020a35ec14c83471e92008c345842b148d029605180a501e23b641128f4481e3) (ReplayFast.packedGroup 6 0xd40068102806b009400182bb05aa0d0c01d869b03b218441ab821122ca084c6dd402d8222000c14c82f905aa09ac62480bd0d361cd2012c0250222043c00a8e13192a00b40bb81831b360b7c6ba4025802a0cfc00180df00ee021401a810d004600945e58e1301f6115c1aa8e15022600fc6f780491b3605b46ba88e9085a0b5413590b50df2386a024c0030046115c70a84f1107500fe06f8179030a366c01f8d74807b047c0a18bee806b041400180351c0a11440114035820a00d4346801505ee032c523869d009a198482140358006115c082808b010a005412d8b71007a391c01a8f8e808701745274031821e01240884023802a0d041ac8015004601440168023006205fc0214031804600c4087811105be320a028c03119b5010e0188c94807b401401e4037806e37ba01ecbad01dd00ee18480028063005401680df068200ec70980311bde0e0c1ac8def06820cf401540318006022c06f818502f235d40188d9a80770054016803b06f200da01dc0150682037c1c1803b067a0d6201dc015005500de001808b01be3c1482680c100630b5480b402d81be044c1ab8002804b000c0da81b304ea2d4a011c01500ee099407780178ba208840c640158576000a006c3410006043c04282a700be047c16184f6800f037c0e2896c800700b40118615057e009416180df05ae0c94018803d00061a64006810500ba001c80286ef022604ac04380d3023a0b12003c02d00461854018803d001a04140038003006e025c00980df0d36005415f82c305ae0c9400b8775018e045c1c186b3003d005e06f87752121001e001869901be0e145a68006801b00b40118615007a000c34d80df057e0b0c16b8325004a04342b7849300c200ec006811304b6021c00b403d805a008c30a82bf05860b5c018802502c60c940a3811101be00f40438112807b008c05d90ad119e17cc0384031815a008e0168043004a0b0c06f8023022600c460f8161003e12cc8a840318046037c08985af003d008e011802500620404028908f1b7500e61368dee806300b4011800304de030c02180250586037c018803904a100c6016800304de030c16180df006200e60a9806709be2d1c04b8fe30aaa002c2d7801f03ad00c60b3802d01be005415f80250eea0332011c023004a00b4021816901be013c04482550222043c04f803101020e0a011c02504aa043c6bd8111005a055c34e826f0c46008c31f848700f900960168025057e0162012c079027a169c00f400780ba3bf402b8f0a80070a6415d8003007a3cba001c00709d23cfc770800705e63d647368003004a3c443a082191d6100960038f3f05e63d647368003045a3b82003c0070586037c0128db705e2387c089816702e2365401c82e3005a037c6ca8f1123ca0ec201ec2c305c60bc42474007804a0264003802580d2009430080d9007a33941968f2f09ce3d843768b651ebd00f6012860101b201a406185fb19ca0cb47978c651ec232b42d185af099645ac36a841b04d60d6c24184e2804b339403480c318ca3d640418215197209dc04780250b5e00f2012c06503da0b0c1718291004a13f2047c5d10ffd020e034802901fe17c403f811300e3007c2d3861280d302a40348f4f1eb20b9c672406985860b8c13882610eb101967f4800905c649ba025c1cf02b2003c025404d856e272c4ec83d3005a000416a89d30ac21af418e8821104e3ddc3a3804d05860be4046853f0a820ddc2858bfd06ca076c02e878f027e023c31a81ee809b0f4c01680011f3e0ddc019c3570225009e00f80d1004e007c2d38033005204845d680d104ca01342098caf17a20a140384033803e03442d3803300ca01a402682bb04c901a615d812080cb00cc00f80d101ea0e141c1833b00ca042c17285b50b5e1b2415681a103bd019600f80d102161b241424033857600cc00f80d1195e0e142da85af00e2195c0ef4033803e169c09080d1175a0f6a012d27f0d9d007e022801f0066009412a82bb007b009415f801f1f96009e0728002804b04dc012806521ae17cc013803c80cb04dc01282c3004e007c06f803302de233c05880bf17f601941c1833b0e8213f2032ccb7037500f600f88ce804f04dc013801f04c20094099869b0695009e31180df006604dc2e982bf00ba00947e587ff0c260b0c249835517f617b4856847309fa1bbc7d080e10255009622c8024803f0984161801f04f10096304860b0049007e06f803d0c020b0c00f803304c20afc22f80990c2a01743779005052605343f1869b0d7200dc35b880104ae009c1448003047e099c555403d808a0aec00f80df057e026400a8775008600cc01e86ef00ca04bc034802724bd019614e8107204d00f615f80150eea0264021804f00d200f414e90271f96025c82780650d0e073c6dd40698276040200fc08300d200f406f801f06ae025c2b780a700ca1ee407940a7807a0054016809717ba1a4415f90a501661dd47e581548147020c053827500d2116c01e8033096a03e47dc802a8107037c1ab809880d300cc06f801f00d20aec23040698066037c00f8099002a00b403482c301062f340328205059e152c27e81430bc5020e06f8099005a0b0c27f8033003e01a400a88d30076025c06a866101060abc89f8fff0a9613f436f8fb91f7a226c02e835305ba1c142bc872a8107)) (q (ReplayFast.packedGroup 6 0x25e400481d2800700044e5800106ee004400585b90f563ddc00081e500150006000800307be00b2001c001001e00ac0108f7d0f56008a000c00112ca00bc51580430012000c1dd925d0f5e1d1c1e8901b149603243028a0d05b60dac35f80050e01000602180030e1e005451583d106ee00cc12183570001000e5288003001a28ac021802f06ee16e43d5800903fa292c0788006801b00bc515804312ca0f442be800d143a0d7c37291550b710036124800d049e00641f08a0d0ee23062006c043003a27ea001c00d005e28ac4b2802900050036017800d1456010c0098001000e292a006ca2b0576000e02180250f6220443d5801b0966005c00f862d1481000600180010019001e00380028067000c00081a2806300044b5402f8572000a016c1e7000500ae0018001038d009e0008360804b0af400140238b76000a010cc45000500768db800280370b0c5d54017a1c6000a00ac1c10005004e163800280230734001400f800228c2005c00113ad002616980038006241c06f800100060024089891303c623f442f81390f55002616182fb000600a447580010006003c489800b0386002412487f712190026001800f0016070c00483770576243400080030186244c3318f7b112e06941db8905179218d4481400f800623f2005c003120d00260e1885c800b052436f8300800300241a18003000a002400080e10016003c16182bb06ae0b540468053016e185a007c003000247a400580e1000a002416182bb002202343ba906500c600f4009400b80120d5c16a80030016000407082a9002e23f418280030039002e0018001070a0e0c00785b3002a18d4005801b04d1005e0018001018a005c13f80fc802f000c6a24015801e00041c1805b0709004e0018005001200043b08264800b000c009869b002a008403680090c16003c00080e11a023b9c00281f7002d00860018009002a115c2278453001e00040708299067e1a6434d8355054e03dc485807308ce38147ed80c4802b002415d8014802f1a6c12d40158006000407080090c16017414c8699025609fc680818d01dd004e14c82bb0013000c00480010132004c02280ae8027000c00482990682000404c800f0d3202e407790d70bde00aa004c00300020264007800901c2005c0b1809d1a02435c33b8d6e8013000c00080e109d2139c84782bf0132003c0108013001201b400a8055007100860018fe904ba01bc06b401780060004070809d06ce058a00ac00f00020e0c1c28c1100ea10a2008c003056612b4048400f800600040708ddd000648fc02e8001001e02d429b90430ce20b34478400f800648fc49282ed00ba003c15f80e70002004400a8c71057601fa00ac00305760262007c00301ce017400082990552003c6ee923f05860bec17781131a4a004600180db019e0512007c0030129003600182bf02ca01ec122860501261854673400786ee0fbc3d887af0f861d8c3a3850b00f618140c781090e0d000e00180df0066003416a80d30006004402e800f0cc20b0c15d835705f20d341a0804d058a14fc2a08007038615ec2378f89218220c40928a171f0227d408c90890c6a0652008c00f1f7e007c008800f001a000c02580231ce60aec0c44011801e3efc33f800d0006028c025802308ae17dc22a8e731ea23d1c76e8225047605cc75580371fda36d2007c025021e044404f800f01d601b4011400f802a004400783e1004a0444006800301be0a6419f8017005a0a940108209006a124403590ad0ed600bc7cb8031009e009c02540318006182c373811a805f009400880df000600c4019402d8022003c1f08025021e037c1d3829b063e0d2401884f1022600fc1324021802e0cfc008800f07c2009408780e30006037c1528b4d0412008402781130d3a182c15b80470e4600bc0524017804a00b2008c0df070a005414c803b004a043c0718111013e010401a8017004a043c0718111013e00ec00a8299001e010401a833f0682000c06f835505860be416a8011066a13dc2a090e7119a182c14b40418006010405e8b51166d01060f08c488077000c15d800301be00cc0128111001e0ce40168035067e037c006833d2422000c01d86090c16046c1c290ad05ca057c6524035801a037c34e86870245003e007803a804300c4115400f806a009408780e301be39d41c1826d01be000c01f81130c160444589804103ee2ed400782bb021e044404f8041004200340c38031061a04d404380a0807f091c5894035804a00d434e82d500060aec0ec4035804a0444006800301be013c15d835705f20b5405e8aff00961ddc0e786891db9009600180250076000c17c826b0aae037c1ab81130046115416a808b001a017434e804d010e0de431180d3000e070c2bd87110a1620841ef90c122823ddc50b86df0f1e2fbc4fa86c51821009622b8022801b009400180df05760d5c1a182d500761a6c0ec821122ca00d4109800d070636ec930809b0d660772006c00d021a000c15d803b068600d406f82d50542009434d835703b20844230811320ca00f6278830e806b0094001835705aa0aec1a1803b0d36076404582f90a7e037c08986230c7e00d49308b7b04e6049c60a8dee806b009400182bb05aa0d0c01d869b03b20be46dd803d0205003601d80030576009416a83430d36076434b81050c22) (ReplayFast.packedGroup 0 0x4e000c01480310c0a000c000803112e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28393 : (runProg 6 (evenMask 217) (s28393,get4 s28393 0) p28393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h14 h20 h40 h60 h63 h64 h78 h79 h80 h84 h88 h96 h103 h104 h107 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s28393 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3811,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z942 20),(R (R Z5111 u14 14) u78 78),(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6414,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2628,(R Z7446 u80 80),Z2628,Z2628⟩⟩,⟨⟨Z163,(R (R (R Z4160 u14 14) u78 78) u103 103),Z163,Z163⟩,⟨(R Z1145 u88 88),(R (R Z5247 u79 79) u96 96),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1948 u40 40),Z6753,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7554,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z370,(R (R Z4754 u14 14) u78 78),Z370,Z370⟩,⟨Z1336,(R (R Z5655 u96 96) u103 103),Z1336,Z1336⟩,⟨Z2253,(R Z6959 u88 88),Z2253,Z2253⟩,⟨(R (R u60 Z3074 60) u64 64),Z7699,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z579,Z4953,Z579,Z579⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z6122 u88 88),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2435,(R (R Z7240 u40 40) u104 104),Z2435,Z2435⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z994 20),(R (R Z5133 u14 14) u78 78),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1762,(R Z6478 u88 88),Z1762,Z1762⟩,⟨Z2731,(R Z7468 u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z226 65),(R Z4208 u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1194,(R (R Z5288 u79 79) u103 103),Z1194,Z1194⟩,⟨(R Z2001 u40 40),Z6795,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z7597 u40 40) u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z455,(R Z4780 u79 79),Z455,Z455⟩,⟨Z1370,(R (R Z5728 u96 96) u103 103),Z1370,Z1370⟩,⟨(R u107 Z2277 107),(R (R Z7070 u80 80) u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3198,(R (R Z7733 u40 40) u104 104),Z3198,Z3198⟩⟩,⟨⟨Z611,(R Z4991 u96 96),Z611,Z611⟩,⟨(R u93 Z1490 93),Z6224,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2505 49),(R (R Z7312 u40 40) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3990,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1010 20),(R (R (R Z5157 u14 14) u78 78) u103 103),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1828,Z6544,Z1828,Z1828⟩,⟨Z2768,(R Z7500 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R Z295 u78 78),(R Z4428 u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u20 Z1212 20),(R Z5465 u103 103),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2156,(R Z6822 u88 88),Z2156,Z2156⟩,⟨(R u60 Z2961 60),(R Z7633 u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4850 u96 96),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1404,(R Z5970 u80 80),Z1404,Z1404⟩,⟨(R u109 Z2317 109),(R Z7113 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3319,Z7776,Z3319,Z3319⟩⟩,⟨⟨Z782,Z5040,Z782,Z782⟩,⟨(R u29 Z1509 29),(R Z6308 u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2522,(R (R (R Z7403 u40 40) u80 80) u104 104),Z2522,Z2522⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4134 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1099,(R Z5210 u79 79),Z1099,Z1099⟩,⟨(R Z1865 u104 104),(R (R Z6622 u40 40) u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2787,(R (R Z7523 u40 40) u104 104),Z2787,Z2787⟩⟩,⟨⟨Z329,(R Z4546 u96 96),Z329,Z329⟩,⟨(R u93 Z1281 93),Z5557,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u107 Z2219 107),(R (R Z6859 u40 40) u104 104),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R (R (R Z7666 u40 40) u64 64) u88 88) u104 104),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4911 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u20 Z1421 20),Z6020,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2335 45),(R (R Z7150 u40 40) u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3430,(R (R (R Z7817 u40 40) u64 64) u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5091 u14 14) u78 78) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),Z6360,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2575,(R (R Z7428 u80 80) u88 88),Z2575,Z2575⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z980,(R (R Z5117 u14 14) u78 78),Z980,Z980⟩,⟨Z1730,Z6428,Z1730,Z1730⟩,⟨Z2660,(R (R (R Z7453 u40 40) u80 80) u104 104),Z2660,Z2660⟩⟩,⟨⟨Z178,(R (R Z4169 u14 14) u78 78),Z178,Z178⟩,⟨Z1154,(R (R (R Z5260 u79 79) u96 96) u103 103),Z1154,Z1154⟩,⟨Z1967,Z6768,Z1967,Z1967⟩,⟨Z2844,(R Z7567 u88 88),Z2844,Z2844⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4758 u14 14) u78 78),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1349,Z5675,Z1349,Z1349⟩,⟨Z2257,(R Z6976 u88 88),Z2257,Z2257⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7707 u40 40) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z583,Z4964,Z583,Z583⟩,⟨(R u29 Z1469 29),Z6146,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2460 u40 40) u64 64),(R (R Z7249 u40 40) u104 104),(R (R Z2460 u40 40) u64 64),(R (R Z2460 u40 40) u64 64)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z998 20),(R (R (R Z5139 u14 14) u78 78) u96 96),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1788,Z6496,Z1788,Z1788⟩,⟨Z2748,(R (R Z7478 u64 64) u80 80),Z2748,Z2748⟩⟩,⟨⟨Z247,(R (R Z4222 u79 79) u103 103),Z247,Z247⟩,⟨(R Z1198 u88 88),(R Z5305 u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2090 45),Z6801,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u49 Z2907 49),(R (R Z7606 u40 40) u104 104),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z479,(R Z4805 u103 103),Z479,Z479⟩,⟨Z1382,(R Z5743 u96 96),Z1382,Z1382⟩,⟨Z2286,(R Z7078 u80 80),Z2286,Z2286⟩,⟨Z3209,(R (R Z7743 u40 40) u104 104),Z3209,Z3209⟩⟩,⟨⟨Z615,(R Z5003 u96 96),Z615,Z615⟩,⟨(R u93 Z1494 93),(R Z6246 u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2509 113),Z7350,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4052 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1044 29),(R (R Z5163 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1838,(R (R Z6570 u40 40) u104 104),Z1838,Z1838⟩,⟨Z2772,(R Z7505 u88 88),Z2772,Z2772⟩⟩,⟨⟨(R Z299 u78 78),Z4474,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1216,(R Z5483 u103 103),Z1216,Z1216⟩,⟨Z2164,(R (R Z6828 u64 64) u88 88),Z2164,Z2164⟩,⟨Z2979,(R Z7638 u88 88),Z2979,Z2979⟩⟩,⟨⟨Z512,Z4861,Z512,Z512⟩,⟨Z1408,Z5980,Z1408,Z1408⟩,⟨(R u109 Z2321 109),Z7128,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3335,(R (R Z7799 u40 40) u104 104),Z3335,Z3335⟩⟩,⟨⟨Z786,(R (R (R Z5061 u14 14) u78 78) u79 79),Z786,Z786⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R (R Z6318 u40 40) u80 80) u104 104),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u49 Z2530 49),(R Z7408 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4142 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1111,(R Z5215 u79 79),Z1111,Z1111⟩,⟨(R Z1869 u104 104),Z6648,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u63 Z2801 63),Z7536,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4668,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨(R u93 Z1293 93),Z5577,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u107 Z2224 107),(R Z6873 u64 64),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u107 Z3045 107),(R (R Z7672 u64 64) u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z567,(R (R Z4916 u14 14) u78 78),Z567,Z567⟩,⟨Z1425,(R Z6042 u80 80),Z1425,Z1425⟩,⟨(R u109 Z2358 109),(R Z7173 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3463,(R Z7831 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z900,(R (R Z5095 u14 14) u78 78),Z900,Z900⟩,⟨(R Z1628 u64 64),(R (R Z6370 u40 40) u104 104),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2589 49),(R (R (R Z7433 u64 64) u80 80) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z984 u84 84),(R (R Z5122 u14 14) u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1749,(R Z6450 u88 88),Z1749,Z1749⟩,⟨(R Z2677 u84 84),(R (R Z7460 u64 64) u80 80),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4174 u14 14) u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1169,(R (R Z5266 u79 79) u96 96),Z1169,Z1169⟩,⟨(R Z1972 u104 104),(R Z6782 u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7575 u88 88),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4763 u14 14) u78 78),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1355,(R (R Z5709 u96 96) u103 103),Z1355,Z1355⟩,⟨(R u60 Z2261 60),(R (R Z7009 u40 40) u104 104),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R (R Z7711 u40 40) u64 64) u104 104),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z593,Z4972,Z593,Z593⟩,⟨(R u29 Z1477 29),(R Z6174 u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2482 u104 104),(R (R Z7266 u40 40) u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3882,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z1002 20),(R (R (R Z5144 u14 14) u78 78) u96 96),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u107 Z1800 107),Z6508,(R u107 Z1800 107),(R u107 Z1800 107)⟩,⟨Z2754,Z7490,Z2754,Z2754⟩⟩,⟨⟨Z276,Z4320,Z276,Z276⟩,⟨Z1203,(R Z5432 u96 96),Z1203,Z1203⟩,⟨(R u109 Z2116 109),Z6807,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2934 113),(R (R (R Z7611 u40 40) u64 64) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z488,Z4819,Z488,Z488⟩,⟨Z1388,(R Z5789 u103 103),Z1388,Z1388⟩,⟨(R u45 Z2299 45),Z7089,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3304,Z7751,Z3304,Z3304⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z5008 u96 96),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1498 93),Z6270,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2513 113),Z7364,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4080 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z5170 u14 14) u78 78) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,(R (R Z6606 u40 40) u104 104),Z1848,Z1848⟩,⟨Z2776,(R Z7510 u88 88),Z2776,Z2776⟩⟩,⟨⟨Z310,(R Z4518 u96 96),Z310,Z310⟩,⟨(R u20 Z1220 20),Z5527,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2181,Z6832,Z2181,Z2181⟩,⟨Z2991,(R (R (R Z7644 u40 40) u88 88) u104 104),Z2991,Z2991⟩⟩,⟨⟨(R Z534 u43 43),(R Z4881 u103 103),(R Z534 u43 43),(R Z534 u43 43)⟩,⟨Z1412,Z5990,Z1412,Z1412⟩,⟨(R u109 Z2325 109),(R (R Z7137 u40 40) u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3359,(R (R Z7803 u40 40) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z796,(R (R (R (R Z5065 u14 14) u78 78) u79 79) u103 103),Z796,Z796⟩,⟨(R u29 Z1556 29),(R Z6328 u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2551 113),(R Z7417 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4147 u14 14) u78 78) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1127,(R (R Z5224 u79 79) u96 96),Z1127,Z1127⟩,⟨(R u109 Z1905 109),(R Z6733 u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u63 Z2807 63),(R (R Z7542 u40 40) u104 104),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z355,Z4737,Z355,Z355⟩,⟨Z1321,(R Z5603 u96 96),Z1321,Z1321⟩,⟨(R u107 Z2235 107),(R Z6932 u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u60 Z3056 60),(R (R Z7686 u64 64) u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z571,(R Z4923 u79 79),Z571,Z571⟩,⟨(R u60 Z1429 60),(R Z6056 u88 88),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2382,(R Z7191 u80 80),Z2382,Z2382⟩,Z3488⟩,⟨⟨Z927,(R (R Z5102 u14 14) u78 78),Z927,Z927⟩,⟨(R Z1632 u64 64),Z6384,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2604 113),(R Z7437 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z990 20),(R (R Z5128 u14 14) u78 78),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1756,(R (R (R Z6464 u40 40) u88 88) u104 104),Z1756,Z1756⟩,⟨(R u49 Z2682 49),(R (R (R Z7464 u40 40) u80 80) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4183 u14 14) u78 78),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1173,(R Z5281 u79 79),Z1173,Z1173⟩,⟨(R Z1976 u104 104),(R Z6787 u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2871,Z7582,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z421 1),(R Z4770 u79 79),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1359,(R Z5720 u96 96),Z1359,Z1359⟩,⟨(R u107 Z2270 107),(R (R Z7014 u40 40) u104 104),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3183 u61 61),(R Z7717 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z601,(R Z4980 u96 96),Z601,Z601⟩,⟨(R u93 Z1486 93),Z6194,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z7296 u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z1006 20),(R (R Z5150 u14 14) u78 78),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1821,Z6528,Z1821,Z1821⟩,⟨Z2760,Z7495,Z2760,Z2760⟩⟩,⟨⟨Z286,(R Z4378 u96 96),Z286,Z286⟩,⟨(R u20 Z1207 20),Z5438,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2138,Z6815,Z2138,Z2138⟩,⟨(R u60 Z2950 60),Z7621,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z500,Z4831,Z500,Z500⟩,⟨Z1394,Z5960,Z1394,Z1394⟩,⟨(R u109 Z2313 109),Z7101,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3314 u96 96) u127 127),(R (R Z7772 u40 40) u104 104),(R (R Z3314 u96 96) u127 127),(R (R Z3314 u96 96) u127 127)⟩⟩,⟨⟨Z746,(R Z5029 u103 103),Z746,Z746⟩,⟨(R u29 Z1502 29),(R Z6298 u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2517 113),(R Z7387 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4130 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1088 93),(R (R Z5183 u14 14) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1858,(R (R Z6614 u40 40) u104 104),Z1858,Z1858⟩,⟨Z2781,Z7517,Z2781,Z2781⟩⟩,⟨⟨Z318,(R Z4526 u96 96),Z318,Z318⟩,⟨(R u29 Z1255 29),(R Z5538 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2185,(R (R Z6848 u40 40) u104 104),Z2185,Z2185⟩,⟨(R Z2995 u124 124),(R (R (R Z7660 u40 40) u88 88) u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z546,(R (R Z4907 u14 14) u78 78),Z546,Z546⟩,⟨(R u60 Z1417 60),Z6006,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2330 45),(R (R Z7146 u40 40) u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3413,(R (R (R Z7807 u40 40) u64 64) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5071 u14 14) u78 78) u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z6348 u64 64) u80 80),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2555 113),(R (R Z7424 u80 80) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3699⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4155 u14 14) u78 78),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1141,(R Z5233 u79 79),Z1141,Z1141⟩,⟨Z1924,(R (R Z6740 u40 40) u104 104),Z1924,Z1924⟩,⟨(R (R Z2834 u103 103) u127 127),Z7546,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z361,(R Z4743 u103 103),Z361,Z361⟩,⟨Z1328,(R Z5627 u103 103),Z1328,Z1328⟩,⟨(R u107 Z2239 107),(R Z6941 u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u60 Z3066 60),Z7690,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z575,(R (R Z4929 u79 79) u103 103),Z575,Z575⟩,⟨(R u60 (R u20 Z1433 20) 60),Z6084,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z7199 u80 80),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3503⟩,⟨⟨(R Z933 u84 84),(R (R Z5106 u14 14) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6404 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2614 113),(R Z7442 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3813,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z943 20),(R (R Z5113 u14 14) u78 78),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1712,(R (R Z6418 u40 40) u104 104),Z1712,Z1712⟩,⟨(R u60 Z2645 60),(R Z7447 u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z172,(R (R Z4162 u14 14) u78 78),Z172,Z172⟩,⟨Z1146,(R Z5253 u79 79),Z1146,Z1146⟩,⟨Z1956,(R (R Z6756 u40 40) u104 104),Z1956,Z1956⟩,⟨(R (R Z2839 u103 103) u127 127),Z7555,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z379 u40 40),(R (R Z4755 u14 14) u78 78),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1345,(R Z5656 u96 96),Z1345,Z1345⟩,⟨(R u60 Z2254 60),(R Z6971 u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7702,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z580,(R Z4955 u96 96),Z580,Z580⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),Z6126,(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨(R (R Z2456 u40 40) u64 64),Z7241,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z995 20),(R (R Z5134 u14 14) u78 78),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1763,(R (R Z6490 u64 64) u88 88),Z1763,Z1763⟩,⟨Z2734,(R Z7471 u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4210 u79 79) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1195 u88 88),(R (R Z5290 u79 79) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2003,(R (R Z6798 u40 40) u104 104),Z2003,Z2003⟩,⟨(R (R Z2892 u88 88) u104 104),Z7598,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z459,(R Z4782 u79 79),Z459,Z459⟩,⟨Z1376,(R (R Z5730 u96 96) u103 103),Z1376,Z1376⟩,⟨Z2279,(R Z7071 u80 80),Z2279,Z2279⟩,⟨Z3206,Z7735,Z3206,Z3206⟩⟩,⟨⟨(R Z612 u80 80),(R Z4994 u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1491 93),(R Z6234 u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2506 113),(R Z7337 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4006 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1014 20),(R (R Z5158 u14 14) u78 78),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1832,Z6546,Z1832,Z1832⟩,⟨Z2769,(R Z7501 u88 88),Z2769,Z2769⟩⟩,⟨⟨Z296,(R Z4440 u103 103),Z296,Z296⟩,⟨(R u20 Z1213 20),Z5476,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2157,(R Z6823 u88 88),Z2157,Z2157⟩,⟨(R u60 Z2962 60),(R (R (R Z7635 u40 40) u88 88) u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z509,(R (R Z4851 u96 96) u103 103),Z509,Z509⟩,⟨Z1405,Z5974,Z1405,Z1405⟩,⟨(R u109 Z2318 109),(R Z7115 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3325,Z7779,Z3325,Z3325⟩⟩,⟨⟨Z783,(R (R (R Z5058 u14 14) u78 78) u79 79),Z783,Z783⟩,⟨(R u93 Z1531 93),(R Z6310 u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2525 49),(R Z7404 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4136 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1102,(R (R Z5211 u79 79) u96 96),Z1102,Z1102⟩,⟨(R Z1866 u104 104),(R (R Z6624 u40 40) u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u63 Z2795 63),(R (R Z7531 u40 40) u104 104),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z332,Z4596,Z332,Z332⟩,⟨(R u93 Z1286 93),(R Z5559 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u107 Z2220 107),(R (R Z6860 u40 40) u104 104),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7667 u88 88),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z4912 u14 14) u78 78),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z6024,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u45 Z2337 45),Z7152,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3434,Z7820,Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5092 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z6362,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R u49 Z2579 49),(R (R Z7429 u80 80) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3824,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z981,(R (R Z5118 u14 14) u78 78),Z981,Z981⟩,⟨Z1735,Z6430,Z1735,Z1735⟩,⟨Z2666,(R Z7454 u80 80),Z2666,Z2666⟩⟩,⟨⟨Z180,(R (R Z4170 u14 14) u78 78),Z180,Z180⟩,⟨Z1155,(R (R Z5261 u79 79) u96 96),Z1155,Z1155⟩,⟨Z1968,(R (R Z6771 u40 40) u104 104),Z1968,Z1968⟩,⟨Z2847,(R (R (R Z7570 u40 40) u88 88) u104 104),Z2847,Z2847⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4759 u14 14) u78 78),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1352,(R Z5682 u103 103),Z1352,Z1352⟩,⟨(R u60 Z2258 60),(R (R Z6984 u40 40) u104 104),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7708 u40 40) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z584,(R Z4968 u96 96),Z584,Z584⟩,⟨(R u29 Z1470 29),Z6154,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2461 u40 40) u64 64),(R (R Z7257 u40 40) u104 104),(R (R Z2461 u40 40) u64 64),(R (R Z2461 u40 40) u64 64)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z999 20),(R (R (R (R Z5140 u14 14) u78 78) u96 96) u103 103),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1789 u43 43),Z6498,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2749,(R (R Z7485 u64 64) u80 80),Z2749,Z2749⟩⟩,⟨⟨Z257,(R (R Z4224 u79 79) u103 103),Z257,Z257⟩,⟨(R Z1199 u88 88),(R Z5420 u96 96),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2107 u43 43),Z6803,(R Z2107 u43 43),(R Z2107 u43 43)⟩,⟨(R u113 Z2921 113),(R (R Z7607 u40 40) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z481 u14 14),Z4806,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1383,(R Z5753 u103 103),Z1383,Z1383⟩,⟨(R Z2294 u124 124),Z7082,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7744 u40 40) u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z5004 u96 96) u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1495 93),Z6254,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2510 113),(R (R Z7354 u40 40) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3614⟩⟩,⟨⟨⟨Z87,Z4072,Z87,Z87⟩,⟨(R u29 Z1056 29),(R (R (R Z5165 u14 14) u78 78) u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1839 u40 40),(R (R Z6572 u40 40) u104 104),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2773,(R Z7506 u88 88),Z2773,Z2773⟩⟩,⟨⟨Z300,Z4486,Z300,Z300⟩,⟨Z1217,(R Z5486 u103 103),Z1217,Z1217⟩,⟨Z2176,Z6829,Z2176,Z2176⟩,⟨Z2982,(R Z7640 u88 88),Z2982,Z2982⟩⟩,⟨⟨Z513,Z4863,Z513,Z513⟩,⟨Z1409,(R Z5982 u88 88),Z1409,Z1409⟩,⟨(R u109 Z2322 109),(R (R Z7129 u40 40) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3339,(R (R Z7800 u40 40) u104 104),Z3339,Z3339⟩⟩,⟨⟨Z787,(R (R (R (R Z5062 u14 14) u78 78) u79 79) u96 96),Z787,Z787⟩,⟨Z1553,(R (R (R Z6320 u40 40) u80 80) u104 104),Z1553,Z1553⟩,⟨(R u49 Z2532 49),(R (R Z7411 u80 80) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4144 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1114,(R Z5217 u79 79),Z1114,Z1114⟩,⟨(R Z1870 u104 104),Z6704,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u63 Z2802 63),(R (R Z7539 u40 40) u104 104),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4733 u14 14) u78 78),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1299 93),(R Z5587 u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 Z2225 107),(R Z6877 u64 64),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7676 u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z568,(R (R Z4917 u14 14) u78 78),Z568,Z568⟩,⟨(R u60 Z1426 60),Z6046,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2360 109),Z7177,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3464,Z7840,Z3464,Z3464⟩⟩,⟨⟨Z901,(R (R Z5097 u14 14) u78 78),Z901,Z901⟩,⟨(R Z1629 u64 64),(R (R Z6372 u40 40) u104 104),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2591 49),(R Z7434 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z985 u84 84),(R (R Z5123 u14 14) u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1751,(R Z6452 u88 88),Z1751,Z1751⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R (R Z7461 u40 40) u80 80) u104 104),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z189,(R (R Z4175 u14 14) u78 78),Z189,Z189⟩,⟨Z1170,(R (R Z5269 u79 79) u103 103),Z1170,Z1170⟩,⟨(R Z1973 u104 104),(R Z6783 u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z7576 u88 88),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z406,(R (R Z4764 u14 14) u78 78),Z406,Z406⟩,⟨Z1356,(R Z5710 u96 96),Z1356,Z1356⟩,⟨(R u60 Z2262 60),(R (R Z7010 u40 40) u104 104),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7712,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z595,Z4974,Z595,Z595⟩,⟨(R (R u29 Z1483 29) u61 61),Z6180,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z7267 u40 40) u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1003 20),(R (R (R Z5146 u14 14) u78 78) u96 96),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1814 u103 103),Z6512,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2756,Z7492,Z2756,Z2756⟩⟩,⟨⟨Z277,(R Z4326 u96 96),Z277,Z277⟩,⟨Z1204,Z5434,Z1204,Z1204⟩,⟨(R u109 (R u107 Z2121 107) 109),(R (R Z6810 u40 40) u104 104),(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,⟨Z2942,Z7612,Z2942,Z2942⟩⟩,⟨⟨Z489,Z4822,Z489,Z489⟩,⟨Z1390,(R Z5821 u103 103),Z1390,Z1390⟩,⟨(R u45 Z2301 45),Z7092,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3311 u124 124) u127 127),(R (R Z7769 u40 40) u104 104),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5010 u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1499 93),Z6278,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2514 113),(R (R Z7371 u40 40) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4122 u14 14) u78 78) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1077 93),(R (R Z5173 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1852,(R (R Z6608 u40 40) u104 104),Z1852,Z1852⟩,⟨Z2777,(R (R Z7511 u64 64) u88 88),Z2777,Z2777⟩⟩,⟨⟨Z314,(R Z4520 u96 96),Z314,Z314⟩,⟨Z1221,(R (R Z5534 u96 96) u103 103),Z1221,Z1221⟩,⟨Z2182,Z6833,Z2182,Z2182⟩,⟨Z2992,(R (R Z7651 u64 64) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R Z536 u43 43),Z4887,(R Z536 u43 43),(R Z536 u43 43)⟩,⟨Z1413,(R (R Z5998 u40 40) u104 104),Z1413,Z1413⟩,⟨(R u109 Z2326 109),Z7138,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3373,(R (R Z7804 u40 40) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z797,(R (R (R Z5066 u14 14) u78 78) u79 79),Z797,Z797⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z6338 u80 80),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2552 113),(R Z7419 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4148 u14 14) u78 78) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1128,(R (R Z5227 u79 79) u103 103),Z1128,Z1128⟩,⟨(R u109 Z1906 109),Z6734,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2810,(R (R Z7543 u40 40) u104 104),Z2810,Z2810⟩⟩,⟨⟨Z356,(R Z4740 u96 96),Z356,Z356⟩,⟨Z1322,(R Z5606 u96 96),Z1322,Z1322⟩,⟨(R u107 Z2236 107),(R (R Z6934 u80 80) u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u60 Z3060 60),(R (R Z7687 u64 64) u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z572,(R (R Z4926 u79 79) u96 96),Z572,Z572⟩,⟨(R u20 Z1430 20),(R (R Z6070 u40 40) u104 104),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2384 45),(R Z7192 u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3491⟩,⟨⟨(R Z930 u84 84),(R (R Z5103 u14 14) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6392,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2605 113),(R Z7438 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3863,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z991 20),(R (R Z5129 u14 14) u78 78),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1759,(R Z6470 u88 88),Z1759,Z1759⟩,⟨(R u113 Z2708 113),(R (R (R Z7465 u40 40) u80 80) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4184 u14 14) u78 78),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1186,(R Z5283 u79 79),Z1186,Z1186⟩,⟨Z1996,(R (R Z6792 u64 64) u80 80),Z1996,Z1996⟩,⟨Z2877,(R Z7587 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z434 65),(R Z4772 u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,(R Z5721 u96 96),Z1360,Z1360⟩,⟨(R u107 Z2272 107),Z7016,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3195,Z7720,Z3195,Z3195⟩⟩,⟨⟨Z605,Z4982,Z605,Z605⟩,⟨(R u93 Z1487 93),(R (R Z6202 u40 40) u104 104),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R (R Z7299 u40 40) u80 80) u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3946,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z1007 20),(R (R Z5152 u14 14) u78 78),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1822,(R Z6532 u64 64),Z1822,Z1822⟩,⟨Z2762,Z7497,Z2762,Z2762⟩⟩,⟨⟨Z289,Z4406,Z289,Z289⟩,⟨(R u20 Z1208 20),Z5441,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2150,(R Z6817 u64 64),Z2150,Z2150⟩,⟨(R u60 Z2957 60),(R Z7622 u64 64),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z501,Z4836,Z501,Z501⟩,⟨Z1395,Z5962,Z1395,Z1395⟩,⟨(R u109 Z2314 109),(R Z7106 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R (R Z3315 u96 96) u124 124) u127 127),(R (R Z7773 u40 40) u104 104),(R (R (R Z3315 u96 96) u124 124) u127 127),(R (R (R Z3315 u96 96) u124 124) u127 127)⟩⟩,⟨⟨Z747,(R Z5031 u103 103),Z747,Z747⟩,⟨(R u29 Z1504 29),(R (R Z6302 u80 80) u88 88),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2518 113),(R Z7398 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4131 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1095,(R (R Z5185 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1859,(R (R Z6616 u40 40) u104 104),Z1859,Z1859⟩,⟨Z2782,Z7520,Z2782,Z2782⟩⟩,⟨⟨Z320,(R Z4534 u96 96),Z320,Z320⟩,⟨(R u29 Z1260 29),Z5549,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2186,(R (R Z6856 u40 40) u104 104),Z2186,Z2186⟩,⟨(R Z2996 u124 124),(R (R (R Z7661 u40 40) u88 88) u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4908 u14 14) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u20 Z1418 20),Z6008,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2331 45),(R (R Z7147 u40 40) u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3422,(R (R Z7808 u40 40) u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5088 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1567 29),Z6350,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2556 113),(R (R Z7425 u80 80) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3704⟩⟩,⟨⟨⟨Z159,(R (R Z4156 u14 14) u78 78),Z159,Z159⟩,⟨(R Z1142 u88 88),(R Z5240 u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1943,Z6742,Z1943,Z1943⟩,⟨(R Z2835 u127 127),Z7547,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z364,Z4744,Z364,Z364⟩,⟨Z1329,(R Z5630 u103 103),Z1329,Z1329⟩,⟨(R u107 Z2240 107),(R Z6947 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u60 Z3067 60),Z7691,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z576,(R Z4930 u79 79),Z576,Z576⟩,⟨Z1442,Z6106,Z1442,Z1442⟩,⟨(R u45 Z2397 45),(R (R Z7207 u40 40) u104 104),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3505⟩,⟨⟨Z934,(R (R (R Z5107 u14 14) u78 78) u103 103),Z934,Z934⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6406,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2615 113),(R (R Z7443 u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3816,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z962,(R (R Z5115 u14 14) u78 78),Z962,Z962⟩,⟨Z1723,(R (R Z6420 u40 40) u104 104),Z1723,Z1723⟩,⟨(R u60 (R u20 Z2646 20) 60),(R Z7450 u80 80),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨Z174,(R (R Z4163 u14 14) u78 78),Z174,Z174⟩,⟨(R Z1147 u88 88),(R (R Z5258 u79 79) u96 96),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1957,Z6757,Z1957,Z1957⟩,⟨Z2840,(R Z7556 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z380,(R (R Z4756 u14 14) u78 78),Z380,Z380⟩,⟨Z1347,(R Z5658 u96 96),Z1347,Z1347⟩,⟨Z2255,(R (R (R Z6974 u40 40) u88 88) u104 104),Z2255,Z2255⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7705 u40 40) u104 104),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z581,Z4959,Z581,Z581⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R Z6138 u40 40) u104 104),(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨(R Z2458 u64 64),Z7245,(R Z2458 u64 64),(R Z2458 u64 64)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z996 20),(R (R Z5136 u14 14) u78 78),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1765,(R (R Z6492 u64 64) u88 88),Z1765,Z1765⟩,⟨Z2743,(R (R Z7473 u64 64) u80 80),Z2743,Z2743⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4212 u79 79) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1196 u88 88),(R Z5296 u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2083,Z6799,Z2083,Z2083⟩,⟨(R u49 Z2895 49),Z7599,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z469,Z4799,Z469,Z469⟩,⟨Z1380,(R Z5733 u96 96),Z1380,Z1380⟩,⟨Z2281,(R (R (R Z7074 u40 40) u80 80) u104 104),Z2281,Z2281⟩,⟨Z3207,(R (R Z7741 u40 40) u104 104),Z3207,Z3207⟩⟩,⟨⟨(R Z613 u80 80),Z4997,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1492 93),Z6238,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2507 113),(R (R Z7345 u40 40) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4020 u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1015 20),(R (R Z5160 u14 14) u78 78),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1833,Z6560,Z1833,Z1833⟩,⟨Z2770,(R Z7503 u88 88),Z2770,Z2770⟩⟩,⟨⟨(R Z297 u78 78),Z4444,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u20 Z1214 20),Z5479,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2160,(R Z6824 u88 88),Z2160,Z2160⟩,⟨Z2965,(R Z7636 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R Z510 u78 78),(R Z4852 u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1406,Z5976,Z1406,Z1406⟩,⟨(R u109 Z2319 109),(R (R Z7117 u64 64) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3331,(R (R Z7797 u40 40) u104 104),Z3331,Z3331⟩⟩,⟨⟨Z784,(R (R (R Z5059 u14 14) u78 78) u79 79),Z784,Z784⟩,⟨(R u93 Z1533 93),(R Z6314 u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2528 49),(R Z7405 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4138 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1107,(R Z5212 u79 79),Z1107,Z1107⟩,⟨(R Z1867 u104 104),(R (R (R Z6626 u40 40) u64 64) u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u63 Z2796 63),Z7532,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4624 u103 103),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R u93 Z1287 93),(R Z5561 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u107 Z2222 107),(R (R (R Z6862 u40 40) u64 64) u104 104),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7668 u88 88),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z565,(R (R (R Z4913 u14 14) u78 78) u103 103),Z565,Z565⟩,⟨(R u60 Z1423 60),(R Z6026 u64 64),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2356 109),(R Z7162 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3460,Z7821,Z3460,Z3460⟩⟩,⟨⟨Z883,(R (R Z5093 u14 14) u78 78),Z883,Z883⟩,⟨Z1623,Z6366,Z1623,Z1623⟩,⟨(R u49 Z2586 49),(R (R Z7430 u80 80) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z982,(R (R (R Z5119 u14 14) u78 78) u103 103),Z982,Z982⟩,⟨Z1736,Z6434,Z1736,Z1736⟩,⟨(R Z2675 u124 124),(R Z7455 u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z182,(R (R Z4171 u14 14) u78 78),Z182,Z182⟩,⟨Z1158,(R (R Z5263 u79 79) u96 96),Z1158,Z1158⟩,⟨Z1969,Z6772,Z1969,Z1969⟩,⟨Z2853,(R Z7571 u88 88),Z2853,Z2853⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z4760 u14 14) u78 78) u103 103),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1353,Z5688,Z1353,Z1353⟩,⟨(R u60 Z2259 60),Z6994,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7709 u40 40) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z585,Z4969,Z585,Z585⟩,⟨(R u29 Z1473 29),Z6156,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2467,Z7259,Z2467,Z2467⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z1000 20),(R (R (R Z5141 u14 14) u78 78) u96 96),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1791 u43 43),(R (R Z6502 u40 40) u104 104),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2750,(R (R Z7487 u64 64) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z263,(R Z4228 u79 79),Z263,Z263⟩,⟨Z1200,(R Z5423 u103 103),Z1200,Z1200⟩,⟨(R u109 (R u107 Z2110 107) 109),(R Z6805 u64 64),(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,⟨(R u113 Z2927 113),(R (R Z7608 u40 40) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z482 u14 14),(R Z4815 u96 96),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1384,(R Z5766 u103 103),Z1384,Z1384⟩,⟨(R u45 Z2297 45),(R Z7083 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7745 u40 40) u104 104),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z617 u80 80),(R Z5005 u96 96),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1496 93),Z6258,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2511 113),Z7355,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3615⟩⟩,⟨⟨⟨Z88,Z4074,Z88,Z88⟩,⟨(R u29 Z1057 29),(R (R (R Z5167 u14 14) u78 78) u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1844 u40 40),(R (R Z6602 u40 40) u104 104),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2774,(R Z7507 u88 88),Z2774,Z2774⟩⟩,⟨⟨Z308,Z4494,Z308,Z308⟩,⟨(R u20 Z1218 20),Z5492,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2177,Z6830,Z2177,Z2177⟩,⟨Z2989,(R Z7641 u88 88),Z2989,Z2989⟩⟩,⟨⟨Z517,(R Z4876 u103 103),Z517,Z517⟩,⟨Z1410,(R Z5984 u88 88),Z1410,Z1410⟩,⟨(R u109 Z2323 109),Z7130,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3351,(R (R Z7801 u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z794,(R (R (R Z5063 u14 14) u78 78) u79 79),Z794,Z794⟩,⟨(R u29 Z1554 29),(R Z6322 u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2549 113),(R Z7412 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4145 u14 14) u78 78) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1116,(R Z5218 u79 79),Z1116,Z1116⟩,⟨Z1871,(R Z6719 u88 88),Z1871,Z1871⟩,⟨(R u63 Z2804 63),(R (R Z7540 u40 40) u104 104),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z353,(R Z4734 u79 79),Z353,Z353⟩,⟨Z1307,Z5593,Z1307,Z1307⟩,⟨(R u107 Z2229 107),(R Z6882 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u60 Z3054 60),(R (R Z7677 u64 64) u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z569,(R (R Z4919 u14 14) u78 78),Z569,Z569⟩,⟨(R u20 Z1427 20),Z6048,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2361 109),Z7181,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3465⟩,⟨⟨Z908,(R (R Z5098 u14 14) u78 78),Z908,Z908⟩,⟨(R Z1630 u64 64),Z6378,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2602 113),(R Z7435 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z986 u84 84),(R (R Z5125 u14 14) u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1753,(R Z6458 u88 88),Z1753,Z1753⟩,⟨(R (R Z2679 u84 84) u124 124),(R (R (R Z7462 u40 40) u80 80) u104 104),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4176 u14 14) u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1171,(R Z5272 u79 79),Z1171,Z1171⟩,⟨(R Z1974 u104 104),(R (R (R Z6785 u40 40) u80 80) u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2867,(R (R Z7577 u64 64) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4766 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1357,(R (R Z5717 u96 96) u103 103),Z1357,Z1357⟩,⟨(R Z2264 u43 43),(R (R Z7011 u40 40) u104 104),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7715,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z599,Z4977,Z599,Z599⟩,⟨(R u93 Z1484 93),Z6182,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2484 u80 80),(R (R (R Z7271 u40 40) u64 64) u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3884,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z1004 20),(R (R Z5148 u14 14) u78 78),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1818,Z6518,Z1818,Z1818⟩,⟨Z2757,(R (R Z7493 u40 40) u104 104),Z2757,Z2757⟩⟩,⟨⟨Z283,Z4336,Z283,Z283⟩,⟨Z1205,(R Z5435 u103 103),Z1205,Z1205⟩,⟨(R u109 (R u107 Z2122 107) 109),Z6811,(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,⟨Z2946,Z7619,Z2946,Z2946⟩⟩,⟨⟨Z495,Z4824,Z495,Z495⟩,⟨Z1392,Z5845,Z1392,Z1392⟩,⟨(R u45 Z2303 45),(R Z7095 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R (R Z3312 u96 96) u124 124) u127 127),(R (R Z7770 u40 40) u104 104),(R (R (R Z3312 u96 96) u124 124) u127 127),(R (R (R Z3312 u96 96) u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5016,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1500,Z6282,Z1500,Z1500⟩,⟨(R u113 Z2515 113),(R (R Z7372 u40 40) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4123 u14 14) u78 78) u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1082 93),(R (R Z5174 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1853,(R (R Z6610 u40 40) u104 104),Z1853,Z1853⟩,⟨Z2778,(R (R Z7514 u40 40) u104 104),Z2778,Z2778⟩⟩,⟨⟨Z315,(R (R Z4522 u96 96) u103 103),Z315,Z315⟩,⟨Z1225,(R Z5535 u96 96),Z1225,Z1225⟩,⟨Z2183,Z6834,Z2183,Z2183⟩,⟨(R Z2993 u124 124),(R (R (R Z7652 u40 40) u88 88) u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z541,(R (R (R Z4904 u14 14) u78 78) u79 79),Z541,Z541⟩,⟨Z1414,(R (R Z6000 u40 40) u104 104),Z1414,Z1414⟩,⟨(R u109 Z2328 109),Z7139,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3385,(R (R Z7805 u40 40) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5068 u14 14) u78 78) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1564 29),(R Z6340 u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2553 113),(R Z7420 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3684⟩⟩,⟨⟨⟨Z139,(R (R Z4151 u14 14) u78 78),Z139,Z139⟩,⟨Z1139,(R Z5230 u79 79),Z1139,Z1139⟩,⟨(R u109 Z1917 109),Z6735,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2817,(R (R Z7544 u40 40) u104 104),Z2817,Z2817⟩⟩,⟨⟨Z358,Z4741,Z358,Z358⟩,⟨Z1323,Z5612,Z1323,Z1323⟩,⟨(R u107 Z2237 107),(R Z6935 u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u60 Z3061 60),Z7688,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z573,(R Z4927 u79 79),Z573,Z573⟩,⟨(R u60 (R u20 Z1431 20) 60),(R (R Z6072 u40 40) u104 104),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R (R Z7194 u40 40) u80 80) u104 104),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3495⟩,⟨⟨(R Z931 u84 84),(R (R (R Z5104 u14 14) u78 78) u96 96),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6398 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2612 113),(R Z7439 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z992 20),(R (R (R Z5130 u14 14) u78 78) u103 103),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1760,(R Z6472 u88 88),Z1760,Z1760⟩,⟨(R u113 Z2713 113),(R (R (R Z7466 u40 40) u80 80) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4200 u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1187,(R (R Z5285 u79 79) u103 103),Z1187,Z1187⟩,⟨(R Z1998 u40 40),Z6793,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z2889 u88 88) u104 104),Z7588,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4773 u79 79) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1362,(R (R Z5725 u96 96) u103 103),Z1362,Z1362⟩,⟨(R u107 Z2273 107),Z7017,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3196,Z7721,Z3196,Z3196⟩⟩,⟨⟨Z606,(R Z4983 u103 103),Z606,Z606⟩,⟨(R u93 Z1488 93),(R (R Z6204 u40 40) u104 104),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2491 49),(R Z7300 u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3978 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1008 20),(R (R Z5153 u14 14) u78 78),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1826,(R (R Z6538 u40 40) u104 104),Z1826,Z1826⟩,⟨Z2763,Z7498,Z2763,Z2763⟩⟩,⟨⟨Z292,Z4424,Z292,Z292⟩,⟨Z1209,(R (R Z5456 u96 96) u103 103),Z1209,Z1209⟩,⟨Z2151,(R Z6818 u88 88),Z2151,Z2151⟩,⟨(R u60 Z2958 60),(R Z7629 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4838 u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1396,Z5966,Z1396,Z1396⟩,⟨(R u109 Z2315 109),(R (R (R Z7110 u40 40) u88 88) u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3316 u96 96) u124 124),(R (R Z7774 u40 40) u104 104),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨Z748,(R Z5032 u103 103),Z748,Z748⟩,⟨(R u29 Z1505 29),(R (R Z6304 u80 80) u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2519 113),(R (R Z7399 u80 80) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4132 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1096,(R (R Z5188 u14 14) u78 78),Z1096,Z1096⟩,⟨Z1860,(R (R Z6618 u40 40) u104 104),Z1860,Z1860⟩,⟨Z2783,(R Z7521 u64 64),Z2783,Z2783⟩⟩,⟨⟨Z321,(R Z4536 u96 96),Z321,Z321⟩,⟨(R u29 Z1261 29),Z5552,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2187,(R (R Z6857 u40 40) u104 104),Z2187,Z2187⟩,⟨(R Z2998 u124 124),(R (R (R Z7662 u40 40) u88 88) u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4909 u14 14) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1419,Z6012,Z1419,Z1419⟩,⟨(R u45 Z2332 45),(R (R Z7148 u40 40) u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3424,(R (R Z7809 u40 40) u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5089 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6354 u88 88),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2557 113),(R (R (R (R Z7426 u40 40) u80 80) u88 88) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R (R Z4157 u14 14) u78 78) u103 103),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1143 u88 88),(R Z5242 u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1945 u40 40),Z6748,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2836 u103 103),Z7549,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z365,(R (R (R Z4751 u14 14) u78 78) u79 79),Z365,Z365⟩,⟨Z1333,Z5633,Z1333,Z1333⟩,⟨(R u107 Z2241 107),(R (R Z6951 u40 40) u104 104),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u60 Z3068 60),(R (R Z7697 u40 40) u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z577,(R Z4935 u79 79),Z577,Z577⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R Z6110 u80 80),(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z7227 u88 88),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3506⟩,⟨⟨Z936,(R (R Z5108 u14 14) u78 78),Z936,Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6408,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2616 113),(R Z7444 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3821,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z979,(R (R (R Z5116 u14 14) u78 78) u96 96),Z979,Z979⟩,⟨Z1729,Z6426,Z1729,Z1729⟩,⟨(R u60 (R u20 Z2648 20) 60),(R (R Z7452 u64 64) u80 80),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z176,(R (R Z4164 u14 14) u78 78),Z176,Z176⟩,⟨Z1148,(R (R Z5259 u79 79) u96 96),Z1148,Z1148⟩,⟨Z1960,(R Z6764 u80 80),Z1960,Z1960⟩,⟨Z2841,(R Z7565 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R (R Z4757 u14 14) u78 78) u96 96),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1348,Z5667,Z1348,Z1348⟩,⟨(R u60 Z2256 60),(R Z6975 u88 88),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7706 u40 40) u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z582,Z4962,Z582,Z582⟩,⟨(R u29 Z1468 29),(R (R Z6140 u40 40) u104 104),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2459 u40 40) u64 64),Z7246,(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,Z3530⟩⟩,⟨⟨⟨Z35,Z3876,Z35,Z35⟩,⟨(R u20 Z997 20),(R (R (R Z5138 u14 14) u78 78) u96 96),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1787 u43 43),Z6494,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2744,(R Z7476 u80 80),Z2744,Z2744⟩⟩,⟨⟨Z244,(R Z4216 u79 79),Z244,Z244⟩,⟨(R Z1197 u88 88),(R Z5303 u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2089 45),Z6800,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u49 Z2901 49),(R (R Z7605 u40 40) u104 104),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z475,(R Z4802 u96 96),Z475,Z475⟩,⟨Z1381,(R Z5736 u96 96),Z1381,Z1381⟩,⟨Z2283,(R Z7075 u80 80),Z2283,Z2283⟩,⟨Z3208,(R (R Z7742 u40 40) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R Z614 u80 80),Z5000,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1493 93),Z6242,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2508 113),Z7346,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4050 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1042,(R (R Z5161 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1834,Z6564,Z1834,Z1834⟩,⟨Z2771,(R (R (R Z7504 u40 40) u88 88) u104 104),Z2771,Z2771⟩⟩,⟨⟨(R Z298 u78 78),(R Z4470 u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1215,(R Z5481 u103 103),Z1215,Z1215⟩,⟨Z2162,(R Z6826 u88 88),Z2162,Z2162⟩,⟨Z2978,(R Z7637 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R Z511 u78 78),(R Z4854 u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1407,Z5978,Z1407,Z1407⟩,⟨(R u109 Z2320 109),(R (R Z7120 u40 40) u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3333,(R (R Z7798 u40 40) u104 104),Z3333,Z3333⟩⟩,⟨⟨Z785,(R (R (R Z5060 u14 14) u78 78) u79 79),Z785,Z785⟩,⟨(R u93 Z1535 93),(R Z6316 u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2529 49),(R Z7406 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4139 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1108,(R (R Z5214 u79 79) u103 103),Z1108,Z1108⟩,⟨Z1868,(R (R (R Z6628 u40 40) u64 64) u104 104),Z1868,Z1868⟩,⟨Z2797,Z7533,Z2797,Z2797⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4630 u103 103),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨(R u93 Z1292 93),(R Z5564 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u107 Z2223 107),Z6863,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u107 Z3041 107),(R Z7671 u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z566,(R (R Z4914 u14 14) u78 78),Z566,Z566⟩,⟨(R u20 Z1424 20),Z6030,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2357 109),(R Z7169 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3462,Z7830,Z3462,Z3462⟩⟩,⟨⟨(R u20 Z894 20),(R (R (R Z5094 u14 14) u78 78) u103 103),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1627,Z6368,Z1627,Z1627⟩,⟨(R u49 Z2587 49),(R (R Z7431 u80 80) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3827,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z983 u84 84),(R (R Z5120 u14 14) u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1737,(R Z6446 u64 64),Z1737,Z1737⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7458 u80 80),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z185,(R (R Z4172 u14 14) u78 78),Z185,Z185⟩,⟨Z1167,(R (R Z5264 u79 79) u96 96),Z1167,Z1167⟩,⟨(R Z1971 u104 104),(R (R Z6781 u80 80) u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7572 u88 88),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4761 u14 14) u78 78),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1354,Z5700,Z1354,Z1354⟩,⟨Z2260,Z6995,Z2260,Z2260⟩,⟨Z3158,(R (R Z7710 u40 40) u104 104),Z3158,Z3158⟩⟩,⟨⟨Z591,(R Z4971 u103 103),Z591,Z591⟩,⟨(R u29 Z1474 29),Z6170,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2473,Z7262,Z2473,Z2473⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1001 20),(R (R (R Z5143 u14 14) u78 78) u96 96),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u107 Z1799 107),(R (R Z6504 u40 40) u104 104),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2753,(R Z7489 u88 88),Z2753,Z2753⟩⟩,⟨⟨(R Z273 u14 14),(R Z4236 u79 79),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u20 Z1202 20),Z5426,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u109 Z2115 109),(R Z6806 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2933 113),(R (R Z7609 u40 40) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z485 u14 14),(R Z4818 u103 103),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1385,Z5779,Z1385,Z1385⟩,⟨(R u45 Z2298 45),(R (R Z7087 u40 40) u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z7747 u40 40) u64 64) u104 104),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5007 u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1497 93),(R (R Z6262 u40 40) u104 104),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2512 113),(R (R Z7362 u40 40) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4078 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z5168 u14 14) u78 78) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1847,(R (R Z6604 u40 40) u104 104),Z1847,Z1847⟩,⟨Z2775,(R Z7509 u88 88),Z2775,Z2775⟩⟩,⟨⟨Z309,(R Z4516 u96 96),Z309,Z309⟩,⟨(R u20 Z1219 20),(R Z5521 u96 96),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2178,(R (R Z6831 u40 40) u104 104),Z2178,Z2178⟩,⟨Z2990,(R (R Z7642 u64 64) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z518,(R Z4879 u103 103),Z518,Z518⟩,⟨Z1411,Z5988,Z1411,Z1411⟩,⟨(R u109 Z2324 109),Z7131,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3352,(R (R (R Z7802 u40 40) u64 64) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z795,(R (R (R Z5064 u14 14) u78 78) u79 79),Z795,Z795⟩,⟨(R u29 Z1555 29),(R Z6326 u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2550 113),(R Z7416 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4146 u14 14) u78 78) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1117,(R Z5220 u79 79),Z1117,Z1117⟩,⟨(R u45 Z1873 45),(R (R Z6723 u40 40) u104 104),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u63 Z2805 63),(R (R Z7541 u40 40) u104 104),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z354,Z4736,Z354,Z354⟩,⟨Z1316,(R Z5601 u96 96),Z1316,Z1316⟩,⟨(R u107 Z2232 107),(R (R Z6893 u40 40) u104 104),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u60 Z3055 60),(R (R Z7684 u64 64) u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z570,(R Z4922 u79 79),Z570,Z570⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z6054 u88 88),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u109 Z2363 109),(R (R Z7190 u80 80) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3467⟩,⟨⟨Z926,(R (R Z5100 u14 14) u78 78),Z926,Z926⟩,⟨(R Z1631 u64 64),Z6382,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2603 113),(R (R (R Z7436 u40 40) u80 80) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z988,(R (R (R Z5127 u14 14) u78 78) u96 96),Z988,Z988⟩,⟨Z1755,(R (R (R Z6462 u40 40) u88 88) u104 104),Z1755,Z1755⟩,⟨(R (R Z2680 u84 84) u124 124),(R (R (R Z7463 u40 40) u80 80) u104 104),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4182 u14 14) u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1172,(R Z5278 u79 79),Z1172,Z1172⟩,⟨Z1975,(R Z6786 u80 80),Z1975,Z1975⟩,⟨Z2868,(R (R Z7580 u40 40) u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u1 Z420 1),(R Z4769 u79 79),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1358,(R Z5718 u96 96),Z1358,Z1358⟩,⟨(R u107 Z2269 107),(R (R Z7013 u40 40) u104 104),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7716,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z600,Z4979,Z600,Z600⟩,⟨(R u93 Z1485 93),Z6192,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7295 u80 80) u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z1005 20),(R (R (R Z5149 u14 14) u78 78) u103 103),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1820,Z6524,Z1820,Z1820⟩,⟨Z2758,Z7494,Z2758,Z2758⟩⟩,⟨⟨Z285,Z4372,Z285,Z285⟩,⟨(R u20 Z1206 20),Z5436,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2136,Z6812,Z2136,Z2136⟩,⟨(R u60 Z2947 60),Z7620,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z499,(R Z4830 u103 103),Z499,Z499⟩,⟨Z1393,Z5954,Z1393,Z1393⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7099 u40 40) u104 104),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R Z7771 u40 40) u104 104),(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R (R Z3313 u96 96) u124 124) u127 127)⟩⟩,⟨⟨Z729,(R Z5021 u103 103),Z729,Z729⟩,⟨(R u29 Z1501 29),(R Z6294 u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2516 113),(R (R (R Z7376 u40 40) u64 64) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z4124 u14 14) u78 78) u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1083 93),(R (R Z5176 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1854,(R (R Z6612 u40 40) u104 104),Z1854,Z1854⟩,⟨Z2780,Z7516,Z2780,Z2780⟩⟩,⟨⟨Z317,(R (R Z4524 u96 96) u103 103),Z317,Z317⟩,⟨Z1254,(R Z5537 u96 96),Z1254,Z1254⟩,⟨Z2184,(R (R Z6840 u40 40) u104 104),Z2184,Z2184⟩,⟨(R Z2994 u124 124),(R (R Z7659 u64 64) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4906 u14 14) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1416,Z6004,Z1416,Z1416⟩,⟨Z2329,(R (R Z7145 u40 40) u104 104),Z2329,Z2329⟩,⟨Z3395,(R (R Z7806 u40 40) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5069 u14 14) u78 78) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1565 29),(R (R Z6346 u64 64) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2554 113),(R (R Z7423 u80 80) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3688⟩⟩,⟨⟨⟨Z141,(R (R Z4152 u14 14) u78 78),Z141,Z141⟩,⟨Z1140,(R Z5231 u79 79),Z1140,Z1140⟩,⟨(R Z1920 u103 103),(R Z6736 u88 88),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2820,(R (R (R Z7545 u40 40) u64 64) u104 104),Z2820,Z2820⟩⟩,⟨⟨Z359,Z4742,Z359,Z359⟩,⟨Z1327,Z5620,Z1327,Z1327⟩,⟨(R u107 Z2238 107),(R (R (R Z6938 u40 40) u80 80) u104 104),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u60 Z3062 60),(R (R Z7689 u40 40) u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z574,(R Z4928 u79 79),Z574,Z574⟩,⟨(R u60 Z1432 60),Z6082,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2386 45),(R Z7195 u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3500⟩,⟨⟨(R Z932 u84 84),(R (R Z5105 u14 14) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6402 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2613 113),(R Z7441 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z993 20),(R (R Z5131 u14 14) u78 78),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1761,(R Z6476 u88 88),Z1761,Z1761⟩,⟨(R u113 Z2719 113),(R (R (R (R Z7467 u40 40) u64 64) u80 80) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4204 u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1193,(R (R Z5287 u79 79) u103 103),Z1193,Z1193⟩,⟨(R Z1999 u40 40),(R Z6794 u88 88),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7589 u40 40) u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4777 u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1363,(R (R Z5727 u96 96) u103 103),Z1363,Z1363⟩,⟨(R u107 Z2275 107),(R Z7069 u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3197,Z7730,Z3197,Z3197⟩⟩,⟨⟨Z607,Z4984,Z607,Z607⟩,⟨(R u93 Z1489 93),Z6210,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2498 49),(R Z7308 u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3980 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1009 20),(R (R Z5155 u14 14) u78 78),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1827,(R (R Z6540 u40 40) u104 104),Z1827,Z1827⟩,⟨Z2764,Z7499,Z2764,Z2764⟩⟩,⟨⟨(R Z294 u78 78),(R Z4426 u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1210,(R Z5459 u96 96),Z1210,Z1210⟩,⟨Z2152,(R (R (R Z6821 u40 40) u88 88) u104 104),Z2152,Z2152⟩,⟨(R u60 Z2959 60),(R Z7631 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z507 u78 78),Z4844,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1401,Z5968,Z1401,Z1401⟩,⟨(R u109 Z2316 109),(R Z7112 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3318,(R (R (R Z7775 u40 40) u64 64) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z750,(R Z5034 u103 103),Z750,Z750⟩,⟨(R u29 Z1507 29),(R Z6306 u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2521 113),(R Z7400 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4133 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1098,(R Z5208 u79 79),Z1098,Z1098⟩,⟨Z1864,(R (R Z6620 u40 40) u104 104),Z1864,Z1864⟩,⟨Z2785,Z7522,Z2785,Z2785⟩⟩,⟨⟨Z323,(R Z4538 u96 96),Z323,Z323⟩,⟨Z1278,Z5554,Z1278,Z1278⟩,⟨(R u107 Z2217 107),(R (R Z6858 u40 40) u104 104),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z2999,(R (R (R Z7663 u40 40) u88 88) u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u107 Z554 107),(R (R (R Z4910 u14 14) u78 78) u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u60 Z1420 60),Z6016,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2334 45),(R (R Z7149 u40 40) u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3427,(R (R (R Z7816 u40 40) u64 64) u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5090 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6356 u88 88),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2558 113),(R (R Z7427 u80 80) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R (R Z4159 u14 14) u78 78) u103 103),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1144 u88 88),(R Z5245 u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1946 u40 40),(R Z6749 u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7553,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z367,(R (R Z4753 u14 14) u78 78),Z367,Z367⟩,⟨Z1335,Z5645,Z1335,Z1335⟩,⟨Z2242,Z6952,Z2242,Z2242⟩,⟨(R u60 Z3072 60),Z7698,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z578,Z4952,Z578,Z578⟩,⟨(R (R Z1462 u96 96) u124 124),Z6118,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7237 u64 64) u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3508⟩,⟨⟨(R u20 Z941 20),(R (R Z5110 u14 14) u78 78),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6410,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2617 113),(R (R (R Z7445 u40 40) u80 80) u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3774⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28393 ok28393)
