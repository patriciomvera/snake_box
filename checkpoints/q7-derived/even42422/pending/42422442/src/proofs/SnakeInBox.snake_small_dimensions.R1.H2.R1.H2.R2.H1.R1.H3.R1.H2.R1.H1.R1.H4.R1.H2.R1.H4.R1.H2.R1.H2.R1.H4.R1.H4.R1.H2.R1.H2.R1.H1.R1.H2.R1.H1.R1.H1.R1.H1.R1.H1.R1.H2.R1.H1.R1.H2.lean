import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s22181 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 622659) (lf 57349) (lf 57349)) (node (lf 96218610196615) (lf 12080513076) (lf 96218610196615) (lf 96218610196615)) (node (lf 7047094345) (lf 393224) (lf 7047094345) (lf 7047094345)) (lf 16577880243)) (node (node (lf 13624254603) (lf 116558433779736) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 14227996756) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269653364884) (lf 936825693676109836) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3260681)) (node (node (lf 83418980840614172431630340) (lf 86866519457822) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362543159) (lf 882790749048438804) (lf 4362543159) (lf 4362543159)) (node (lf 6510338135) (lf 127555697705016) (lf 6510338135) (lf 6510338135)) (lf 3293509)) (node (node (lf 101715094462613) (lf 864785691555921964) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953575607) (lf 114359611818032) (lf 12953575607) (lf 12953575607)) (node (lf 16040927463) (lf 1107999865461932080) (lf 16040927463) (lf 16040927463)) (lf 819744752580083736))) (node (node (node (lf 7158066364012550996100) (lf 11275468878) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127554691580068) (lf 105558351347776) (lf 127554691580068) (lf 127554691580068)) (node (lf 100344827939109294114947084) (lf 1062940778772611080) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 134705476960436)) (node (node (lf 702640716170477700) (lf 6715398554930970476572) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 31339638464533) (lf 108862053597192) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510272597) (lf 140747018207246) (lf 6510272597) (lf 6510272597)) (lf 3522845)) (node (node (lf 6641530511650192507012) (lf 94569274900524) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 864792845495992472) (lf 1098963531296833558) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 140752589652176) (lf 135253218738246) (lf 140752589652176) (lf 140752589652176)) (lf 3391835)) (node (node (lf 10478164998020038606868) (lf 954857686519414828) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1153027620231151800) (lf 891820488761327684) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 128108541542568) (lf 8560181070686570725444) (lf 128108541542568) (lf 128108541542568)) (lf 819744752982736926))) (node (node (node (lf 13221666949) (lf 9664593992) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416781) (lf 123158187999296) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750412361) (lf 140750642249736) (lf 53331750412361) (lf 53331750412361)) (lf 974905)) (node (node (lf 96216999387271) (lf 954848888547278876) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857885867424759972) (lf 10403020812) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 761931) (lf 91269531746326) (lf 761931) (lf 761931)) (lf 3162411)) (node (node (lf 84023517546408279848181766) (lf 12215189558) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 2056383) (lf 16509747227) (lf 2056383) (lf 2056383)) (node (lf 1990819) (lf 135256305746036) (lf 1990819) (lf 1990819)) (lf 3195245)) (node (node (lf 999903581552459926) (lf 105564793733166) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97926681115941660810297348) (lf 1071965573368102982) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906717924) (lf 8781587036667273412678) (lf 15906717924) (lf 15906717924)) (lf 94568939356204))) (node (node (node (lf 13355835527) (lf 8264916047727113371672) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060967) (lf 1008922871206674508) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430134419) (lf 140753058463752) (lf 14430134419) (lf 14430134419)) (lf 17248813248)) (node (node (lf 82814444134824463330082835) (lf 774706002561171486) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135802102669491) (lf 747682759824424974) (lf 135802102669491) (lf 135802102669491)) (node (lf 1663131) (lf 129753378816036) (lf 1663131) (lf 1663131)) (lf 3359031)) (node (node (lf 6715326495144419672198) (lf 123156577517664) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094009373) (lf 91269867372582) (lf 4094009373) (lf 4094009373)) (node (lf 16443613413) (lf 891820483057057840) (lf 16443613413) (lf 16443613413)) (lf 3506557)) (node (node (lf 95119098552453) (lf 100067638165556) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535120453701) (lf 1130534364192292972) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856946225) (lf 9076870055333542608976) (lf 62129856946225) (lf 62129856946225)) (lf 98961147199523)))) (node (node (node (node (lf 1106053) (lf 14227767363) (lf 1106053) (lf 1106053)) (node (lf 100617059360903) (lf 12214403126) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 13959299080) (lf 1663051) (lf 1663051)) (lf 7852679221)) (node (node (lf 7453250302387237781643) (lf 10201464856) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62126769446957) (lf 85221546491912) (lf 62126769446957) (lf 62126769446957)) (node (lf 1761367) (lf 9002902897670079692812) (lf 1761367) (lf 1761367)) (lf 3178765)) (node (node (lf 99516339626131) (lf 10603790366) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543129) (lf 1130531059751780372) (lf 4362543129) (lf 4362543129)) (node (lf 6376054815) (lf 17181376568) (lf 6376054815) (lf 6376054815)) (lf 3227975)) (node (node (lf 101165338640532) (lf 954857684640268332) (lf 101165338640532) (lf 101165338640532)) (node (lf 12819292319) (lf 138004682096688) (lf 12819292319) (lf 12819292319)) (node (lf 16577847527) (lf 1099008059235991600) (lf 16577847527) (lf 16577847527)) (lf 10939990040))) (node (node (node (lf 2483101701) (lf 94567664582700) (lf 2483101701) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 12885491776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 61028331806735) (lf 127550328537096) (lf 61028331806735) (lf 61028331806735)) (lf 135805189939383)) (node (node (lf 774704907479523460) (lf 810733699665920028) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 93091568025198314593337380) (lf 129752774836232) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 794711) (lf 82473304375316) (lf 794711) (lf 794711)) (lf 3473695)) (node (node (lf 7822230220957683957892) (lf 11544100908) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516147) (lf 16845684774) (lf 516147) (lf 516147)) (node (lf 1892581) (lf 135253889826896) (lf 1892581) (lf 1892581)) (lf 3318163)) (node (node (lf 846763051944411276) (lf 1008900882047959084) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 565315) (lf 1130531062973005892) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 9076689904751377694788) (lf 16040960235) (lf 16040960235)) (lf 94569275613228))) (node (node (node (lf 1006706695) (lf 1179726) (lf 1006706695) (lf 1006706695)) (node (lf 130303739125901) (lf 7516831816) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843418185) (lf 1071965570347876360) (lf 62127843418185) (lf 62127843418185)) (lf 860217)) (node (node (lf 711647915559436422) (lf 85769423798300) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9002857885867424645268) (lf 828747552983023628) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810643) (lf 108861718052886) (lf 1810643) (lf 1810643)) (lf 3359023)) (node (node (lf 87421443301511) (lf 12886278208) (lf 87421443301511) (lf 87421443301511)) (node (lf 1400987) (lf 90170355744804) (lf 1400987) (lf 1400987)) (node (lf 7852597349) (lf 8707755005684329529380) (lf 7852597349) (lf 7852597349)) (lf 3457393)) (node (node (lf 352291) (lf 95665028448302) (lf 352291) (lf 352291)) (node (lf 116561454579844) (lf 1107994370387132486) (lf 116561454579844) (lf 116561454579844)) (node (lf 130307833233580) (lf 8781695123058330501190) (lf 130307833233580) (lf 130307833233580)) (lf 94568939651116))) (node (node (node (lf 891803995751956615) (lf 98966247473176) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 61026049777679) (lf 14362001484) (lf 61026049777679) (lf 61026049777679)) (node (lf 5704818709) (lf 1108016358136594440) (lf 5704818709) (lf 5704818709)) (lf 3195139)) (node (node (lf 12013723795) (lf 810734799177547806) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418967) (lf 891797947900542990) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510321741) (lf 11140464678) (lf 6510321741) (lf 6510321741)) (lf 3391803)) (node (node (lf 7896026205551489900678) (lf 783720900679024684) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953559213) (lf 1130512369261789222) (lf 12953559213) (lf 12953559213)) (node (lf 16443547813) (lf 1071964470836232240) (lf 16443547813) (lf 16443547813)) (lf 95668451541038)) (node (node (lf 99517413499013) (lf 12080185396) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436416071) (lf 1108016360619688046) (lf 5436416071) (lf 5436416071)) (node (lf 62129722695761) (lf 9076897090125446414440) (lf 62129722695761) (lf 62129722695761)) (lf 100066497790006)))) (node (node (node (node (lf 1597573) (lf 1335408) (lf 1597573) (lf 1597573)) (node (lf 8486322021408760414342) (lf 7896161326730020814902) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928820162629) (lf 16375513096) (lf 59928820162629) (lf 59928820162629)) (lf 7852564533)) (node (node (lf 9887797121270128132100) (lf 86871887822876) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1466419) (lf 90170355646472) (lf 1466419) (lf 1466419)) (node (lf 65426780905495) (lf 1153051256375050252) (lf 65426780905495) (lf 65426780905495)) (lf 3522835)) (node (node (lf 117108525703317) (lf 10603839518) (lf 117108525703317) (lf 117108525703317)) (node (lf 106115288719529) (lf 747682760361295894) (lf 106115288719529) (lf 106115288719529)) (node (lf 14967038111) (lf 129755526299716) (lf 14967038111) (lf 14967038111)) (lf 3490125)) (node (node (lf 237595) (lf 954857684640301100) (lf 237595) (lf 237595)) (node (lf 11806208975238779568176) (lf 138005219033136) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16577781927) (lf 1108019656671526960) (lf 16577781927) (lf 16577781927)) (lf 783715955829489692))) (node (node (node (lf 4630618117) (lf 11678122030) (lf 4630618117) (lf 4630618117)) (node (lf 11745452171) (lf 12885524544) (lf 11745452171) (lf 11745452171)) (node (lf 61028197523471) (lf 135247849455624) (lf 61028197523471) (lf 61028197523471)) (lf 1112522164304265398)) (node (node (lf 43433863536651) (lf 100066027552796) (lf 43433863536651) (lf 43433863536651)) (node (lf 134702322573461) (lf 134150821412872) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510256201) (lf 134150351650836) (lf 6510256201) (lf 6510256201)) (lf 3195173)) (node (node (lf 47830836387863) (lf 95668786823214) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564861) (lf 13154607172) (lf 1564861) (lf 1564861)) (node (lf 1876131) (lf 134155988795496) (lf 1876131) (lf 1876131)) (lf 3514795)) (node (node (lf 1302559) (lf 7822230230848925761582) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 1130534361507938372) (lf 1614019) (lf 1614019)) (node (lf 9224444023324234301610) (lf 9002947964452679057476) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 11275624524))) (node (node (node (lf 1543626759) (lf 1179760) (lf 1543626759) (lf 1543626759)) (node (lf 846771849111306380) (lf 14227767368) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1712272) (lf 1044949469739221000) (lf 1712272) (lf 1712272)) (lf 208914994790492)) (node (node (lf 783713206178758790) (lf 8265105201110486532124) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424767508519) (lf 1044920335097200652) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827027) (lf 130851950936086) (lf 1827027) (lf 1827027)) (lf 3522863)) (node (node (lf 118207768879239) (lf 11275206728) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548349) (lf 891802896575283236) (lf 1548349) (lf 1548349)) (node (lf 7315693605) (lf 1153056755543883812) (lf 7315693605) (lf 7315693605)) (lf 3449251)) (node (node (lf 1400995) (lf 116559910174766) (lf 1400995) (lf 1400995)) (node (lf 47834058006599) (lf 1062977065811017832) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129856700463) (lf 9003074066341757288518) (lf 62129856700463) (lf 62129856700463)) (lf 864786796906020910))) (node (node (node (lf 1188989885655097350) (lf 954846689523990552) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 96218744414351) (lf 116555749425230) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470319301) (lf 9395634188) (lf 134704470319301) (lf 134704470319301)) (lf 3350935)) (node (node (lf 1220629) (lf 8264952079822667284510) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 1130534357884059662) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761941) (lf 135251071254566) (lf 761941) (lf 761941)) (lf 3408193)) (node (node (lf 1677910037) (lf 8264952087519248678956) (lf 1677910037) (lf 1677910037)) (node (lf 12684992669) (lf 1071947981182058534) (lf 12684992669) (lf 12684992669)) (node (lf 7986815079) (lf 936857579513495600) (lf 7986815079) (lf 7986815079)) (lf 10939924592)) (node (node (lf 8412526037914533249156) (lf 12080218164) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4899528713) (lf 738668406630367240) (lf 4899528713) (lf 4899528713)) (node (lf 13577312605488510992464) (lf 1153052362329145452) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 12885450816)))) (node (node (node (node (lf 1597575) (lf 92369581113374) (lf 1597575) (lf 1597575)) (node (lf 128105521160359) (lf 8265105215404137693238) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928551661581) (lf 1062939679260966920) (lf 59928551661581) (lf 59928551661581)) (lf 134706416615636)) (node (node (lf 86321394720901) (lf 92369446633500) (lf 86321394720901) (lf 86321394720901)) (node (lf 12282388627) (lf 16844718088) (lf 12282388627) (lf 12282388627)) (node (lf 999917328870719638) (lf 130851414065166) (lf 999917328870719638) (lf 999917328870719638)) (lf 3277079)) (node (node (lf 99516339626117) (lf 123155906297886) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288703129) (lf 891797948437413910) (lf 106115288703129) (lf 106115288703129)) (node (lf 141302345474257) (lf 17181474884) (lf 141302345474257) (lf 141302345474257)) (lf 3539279)) (node (node (lf 1302683) (lf 1008900880974069804) (lf 1302683) (lf 1302683)) (node (lf 1441187618913452080) (lf 1130531062167699512) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 13282160193960349040712) (lf 9076843020541638803512) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 10940022812))) (node (node (node (lf 10000375941) (lf 12214992950) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 7896161332227578953792) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 1044942872669356040) (lf 1712209) (lf 1712209)) (lf 974965)) (node (node (lf 9961593105863866925062) (lf 954848888547246108) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 134702591025317) (lf 17181925384) (lf 134702591025317) (lf 134702591025317)) (node (lf 794697) (lf 9003083046053221351444) (lf 794697) (lf 794697)) (lf 3162407)) (node (node (lf 47832446984211) (lf 954862088324022324) (lf 47832446984211) (lf 47832446984211)) (node (lf 2056381) (lf 16846225512) (lf 2056381) (lf 2056381)) (node (lf 1892515) (lf 135255768875116) (lf 1892515) (lf 1892515)) (lf 3178857)) (node (node (lf 10551960982613777399822) (lf 7896026214343152943150) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 46734412161093) (lf 1130538759554515012) (lf 46734412161093) (lf 46734412161093)) (node (lf 7584194605) (lf 1153049061109858372) (lf 7584194605) (lf 7584194605)) (lf 878297596391964716))) (node (node (node (lf 4764917767) (lf 86871619387416) (lf 4764917767) (lf 4764917767)) (node (lf 1062952877763625100) (lf 917576) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430150867) (lf 1107999865461932040) (lf 14430150867) (lf 14430150867)) (lf 1711431637323710524)) (node (node (lf 114358941237388) (lf 774711505488019486) (lf 114358941237388) (lf 114358941237388)) (node (lf 93696104730989123407855654) (lf 1107970729880502284) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728715) (lf 11006246948) (lf 1728715) (lf 1728715)) (lf 3309873)) (node (node (lf 118209782145171) (lf 1376334) (lf 118209782145171) (lf 118209782145171)) (node (lf 532541) (lf 1071946881670430756) (lf 532541) (lf 532541)) (node (lf 15906709733) (lf 7305793449980110340134) (lf 15906709733) (lf 15906709733)) (lf 3391869)) (node (node (lf 10773348923200854310916) (lf 123156980039726) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 126458200121538) (lf 1130537662458789992) (lf 126458200121538) (lf 126458200121538)) (node (lf 16040935598) (lf 8781695128555888640080) (lf 16040935598) (lf 16040935598)) (lf 95665028186147))) (node (node (node (lf 2885787659) (lf 10201169944) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664260774) (lf 15033172046) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510330671253) (lf 135249326424076) (lf 121510330671253) (lf 121510330671253)) (lf 3547567)) (node (node (lf 46731190542357) (lf 100066161770526) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953558581) (lf 738675560972320788) (lf 35737953558581) (lf 35737953558581)) (node (lf 761885) (lf 15972810800) (lf 761885) (lf 761885)) (lf 3547567)) (node (node (lf 31337759285257) (lf 819749695282135084) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592287) (lf 107762541953072) (lf 4362592287) (lf 4362592287)) (node (lf 7449927719) (lf 1098987168514752560) (lf 7449927719) (lf 7449927719)) (lf 92369916723224)) (node (node (lf 10846928735012479320070) (lf 116560312827956) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120437257) (lf 9932275720) (lf 44535120437257) (lf 44535120437257)) (lf 16577896691) (lf 589891))))) (node (node (node (node (node (lf 90117) (lf 639043) (lf 90117) (lf 90117)) (node (lf 127005338443943) (lf 864791191529979958) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436416009) (lf 12348489736) (lf 5436416009) (lf 5436416009)) (lf 16309182643)) (node (node (lf 11476787339) (lf 963853890657894424) (lf 11476787339) (lf 11476787339)) (node (lf 35737416622125) (lf 123159664394326) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098995421161226388) (lf 8707691942095406694412) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293449)) (node (node (lf 86321931657363) (lf 86866653675550) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953542169) (lf 891797948303196180) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510338127) (lf 129754720993336) (lf 6510338127) (lf 6510338127)) (lf 3342661)) (node (node (lf 101165338640532) (lf 864785693971841068) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953575599) (lf 127553751547952) (lf 12953575599) (lf 12953575599)) (node (lf 16577798375) (lf 140751447654448) (lf 16577798375) (lf 16577798375)) (lf 83567716098072))) (node (node (node (lf 1089541) (lf 1376400) (lf 1089541) (lf 1089541)) (node (lf 127555698237606) (lf 954868679756546112) (lf 127555698237606) (lf 127555698237606)) (node (lf 100344827939109294114897932) (lf 107756703318024) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2023543)) (node (node (lf 774698310208405636) (lf 7895990175650529263644) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64325255864357) (lf 138001997414408) (lf 64325255864357) (lf 64325255864357)) (node (lf 712789) (lf 9003074035555431710734) (lf 712789) (lf 712789)) (lf 3359007)) (node (node (lf 7822122132367603810436) (lf 94569274916908) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 833265998702641304) (lf 1107970730551590934) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 843877) (lf 17181491270) (lf 843877) (lf 843877)) (lf 3473755)) (node (node (lf 10478164998020038606860) (lf 116559775957036) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 140750441922748) (lf 1130512371275055172) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638249640) (lf 8707755023276515573828) (lf 15638249640) (lf 15638249640)) (lf 954852741804097566))) (node (node (node (lf 13221798021) (lf 1179720) (lf 13221798021) (lf 13221798021)) (node (lf 59926403915789) (lf 12885819456) (lf 59926403915789) (lf 59926403915789)) (node (lf 62127843434569) (lf 936857579513495560) (lf 62127843434569) (lf 62127843434569)) (lf 958569)) (node (node (lf 96217938927759) (lf 963856087936237596) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857885867424759956) (lf 738675560435449868) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761883) (lf 10066722838) (lf 761883) (lf 761883)) (lf 3375405)) (node (node (lf 87421443301523) (lf 105564391178304) (lf 87421443301523) (lf 87421443301523)) (node (lf 1466539) (lf 16846340214) (lf 1466539) (lf 1466539)) (node (lf 8929278100447367282850) (lf 17181868148) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309933)) (node (node (lf 999903581552459918) (lf 11677532206) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 97926681115943859833552900) (lf 1130534361642156102) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 130307833233580) (lf 9002947965552190685254) (lf 130307833233580) (lf 130307833233580)) (lf 107213927055404))) (node (node (node (lf 11208417415) (lf 94568200896536) (lf 11208417415) (lf 11208417415)) (node (lf 61026184060943) (lf 116555749425228) (lf 61026184060943) (lf 61026184060943)) (node (lf 16309182611) (lf 1071986461069115400) (lf 16309182611) (lf 16309182611)) (lf 17248813248)) (node (node (lf 10134659219) (lf 774706004842872862) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 85221681004558) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956932425629850) (lf 134151425392676) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3408183)) (node (node (lf 7895918115861830975622) (lf 15033761888) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499757) (lf 882796796832153638) (lf 499757) (lf 499757)) (node (lf 15906676933) (lf 936856480001851440) (lf 15906676933) (lf 15906676933)) (lf 3539325)) (node (node (lf 125905692598437) (lf 105565196386356) (lf 125905692598437) (lf 125905692598437)) (node (lf 4899528773) (lf 1099008059235991579) (lf 4899528773) (lf 4899528773)) (node (lf 62129856913489) (lf 1153052360450097232) (lf 62129856913489) (lf 62129856913489)) (lf 954862087988478004)))) (node (node (node (node (lf 1138821) (lf 14362632278) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 1008906378532192310) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302231115) (lf 15570108424) (lf 5302231115) (lf 5302231115)) (lf 7852679221)) (node (node (lf 1155085) (lf 6641539521041959993372) (lf 1155085) (lf 1155085)) (node (lf 1369155862660497452) (lf 85221680726024) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 7986667591) (lf 9076689873965052117004) (lf 7986667591) (lf 7986667591)) (lf 3244301)) (node (node (lf 117108525670547) (lf 1008893184392658974) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115288719541) (lf 1071941933398343700) (lf 106115288719541) (lf 106115288719541)) (node (lf 6375989279) (lf 108864805060676) (lf 6375989279) (lf 6375989279)) (lf 3293511)) (node (node (lf 12349284502) (lf 963864884029227052) (lf 12349284502) (lf 12349284502)) (node (lf 12819226783) (lf 134148203610139) (lf 12819226783) (lf 12819226783)) (node (lf 16040911047) (lf 140753326932016) (lf 16040911047) (lf 16040911047)) (lf 10201096216))) (node (node (node (lf 4630585349) (lf 11543904300) (lf 4630585349) (lf 4630585349)) (node (lf 11745468587) (lf 105558351380544) (lf 11745468587) (lf 11745468587)) (node (lf 43435743043599) (lf 129749620228104) (lf 43435743043599) (lf 43435743043599)) (lf 135805928259798)) (node (node (lf 1171471) (lf 810733699934355484) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 138004547862536) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 712777) (lf 101165002326036) (lf 712777) (lf 712777)) (lf 3490079)) (node (node (lf 7822230220957885309060) (lf 95668786495534) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 516139) (lf 1269808) (lf 516139) (lf 516139)) (node (lf 1925349) (lf 17181573200) (lf 1925349) (lf 1925349)) (lf 3375457)) (node (node (lf 990878240020267148) (lf 123156845821996) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 581699) (lf 1062957274601717828) (lf 581699) (lf 581699)) (node (lf 15906726091) (lf 1153030369411907652) (lf 15906726091) (lf 15906726091)) (lf 95668787241006))) (node (node (node (lf 1543577607) (lf 14228258900) (lf 1543577607) (lf 1543577607)) (node (lf 103915460010125) (lf 639048) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192781) (lf 1098987168514752520) (lf 62128917192781) (lf 62128917192781)) (lf 1693418338862825528)) (node (node (lf 783705509597364358) (lf 10469621788) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1499191) (lf 882790748511567884) (lf 1499191) (lf 1499191)) (node (lf 1810635) (lf 114359276273686) (lf 1810635) (lf 1810635)) (lf 3408175)) (node (node (lf 100615985504407) (lf 116559507521608) (lf 100615985504407) (lf 100615985504407)) (node (lf 2056363) (lf 828752501791981604) (lf 2056363) (lf 2056363)) (node (lf 7047258181) (lf 1153051257985663012) (lf 7047258181) (lf 7047258181)) (lf 3482023)) (node (node (lf 417827) (lf 11677581358) (lf 417827) (lf 417827)) (node (lf 125357547602052) (lf 1130538759688732742) (lf 125357547602052) (lf 125357547602052)) (node (lf 15906668716) (lf 9076843028238220197958) (lf 15906668716) (lf 15906668716)) (lf 107213927350316))) (node (node (node (lf 1188963496369373188) (lf 100065759117336) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 91277957880799342247591950) (lf 123152819290188) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 7852433429) (lf 140753461166088) (lf 7852433429) (lf 7852433429)) (lf 3219847)) (node (node (lf 14161207443) (lf 810734799445983262) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 936833944174329870) (lf 135801968320663) (lf 135801968320663)) (node (lf 794717) (lf 107763280150566) (lf 794717) (lf 794717)) (lf 3473723)) (node (node (lf 7896026205551422750854) (lf 810742495758942252) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953559197) (lf 936839992360697894) (lf 12953559197) (lf 12953559197)) (node (lf 15369543845) (lf 1098986069003108400) (lf 15369543845) (lf 15369543845)) (lf 100066498052150)) (node (node (lf 6641602578041397330052) (lf 954862082686812212) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729796874311) (lf 1130538762373087342) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129722695729) (lf 1153055660595642472) (lf 62129722695729) (lf 62129722695729)) (lf 12215148598)))) (node (node (node (node (lf 1138823) (lf 917571) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 8265096208204882935862) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388872717) (lf 16509747208) (lf 44535388872717) (lf 44535388872717)) (lf 7852433461)) (node (node (lf 86321394720907) (lf 810740302372831260) (lf 86321394720907) (lf 86321394720907)) (node (lf 3691421747) (lf 137999715434504) (lf 3691421747) (lf 3691421747)) (node (lf 118211661586583) (lf 82472901722126) (lf 118211661586583) (lf 118211661586583)) (lf 3178773)) (node (node (lf 99516071190661) (lf 116558836432926) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288719513) (lf 85222217875478) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843297) (lf 130855037943876) (lf 1843297) (lf 1843297)) (lf 3539277)) (node (node (lf 253979) (lf 963864884029259820) (lf 253979) (lf 253979)) (node (lf 1441187619047702584) (lf 17180262427) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15503777959) (lf 140753863868464) (lf 15503777959) (lf 15503777959)) (lf 878297595318222876))) (node (node (node (lf 2483200005) (lf 954862086713409588) (lf 2483200005) (lf 2483200005)) (node (lf 15772016811) (lf 1008911876090347584) (lf 15772016811) (lf 15772016811)) (node (lf 100949364644900102929465414) (lf 17180262408) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 135805122822326)) (node (node (lf 25840603750407) (lf 864776895597117468) (lf 25840603750407) (lf 25840603750407)) (node (lf 103916265447589) (lf 138005084798984) (lf 103916265447589) (lf 103916265447589)) (node (lf 794709) (lf 135249863294996) (lf 794709) (lf 794709)) (lf 3227941)) (node (node (lf 47832447000599) (lf 11678318638) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548467) (lf 13288824902) (lf 1548467) (lf 1548467)) (node (lf 1925351) (lf 135255500439656) (lf 1925351) (lf 1925351)) (lf 3539297)) (node (node (lf 10551816850382935736334) (lf 8264952088618760306734) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1630403) (lf 1098986071620747332) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 9076734940747651481668) (lf 1941613) (lf 1941613)) (lf 11275624560))) (node (node (node (lf 2617368583) (lf 702645109585575960) (lf 2617368583) (lf 2617368583)) (node (lf 1062952877763674276) (lf 117655261069384) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1728595) (lf 1062963868517138440) (lf 1728595) (lf 1728595)) (lf 208914994790460)) (node (node (lf 114908697059469) (lf 117658213859356) (lf 114908697059469) (lf 114908697059469)) (node (lf 30239992635415) (lf 1062934733606715404) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827019) (lf 134150485868566) (lf 1827019) (lf 1827019)) (lf 3178801)) (node (node (lf 118209782161559) (lf 1376328) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362575925) (lf 1130512369127571492) (lf 4362575925) (lf 4362575925)) (node (lf 7852564549) (lf 882796790993518630) (lf 7852564549) (lf 7852564549)) (lf 3187075)) (node (node (lf 1466531) (lf 8265105211006091182126) (lf 1466531) (lf 1466531)) (node (lf 98531217785703672605851654) (lf 1130533264412213352) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040935654) (lf 1153051260267364422) (lf 16040935654) (lf 16040935654)) (lf 107214061240366))) (node (node (node (lf 1188989885655097348) (lf 1008889885857742872) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 131403384971407) (lf 14227767374) (lf 131403384971407) (lf 131403384971407)) (node (lf 117112149942421) (lf 107761535320076) (lf 117112149942421) (lf 117112149942421)) (lf 3449251)) (node (node (lf 15944596496403) (lf 98966650126366) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653869361651826838) (lf 1107970730014720014) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820701) (lf 13288128560) (lf 6241820701) (lf 6241820701)) (lf 3473729)) (node (node (lf 31337759301641) (lf 810742498443296812) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564735) (lf 1098969578946330662) (lf 1564735) (lf 1564735)) (node (lf 7047274567) (lf 1044943972181000240) (lf 7047274567) (lf 7047274567)) (lf 9664593987)) (node (node (lf 8412526040113556504708) (lf 1008905279020580916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259986953) (lf 78068546912264) (lf 57729259986953) (lf 57729259986953)) (node (lf 13577312605488242360368) (lf 1153056760509939822) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 13086851144)))) (node (node (node (node (lf 1204363) (lf 86871082893342) (lf 1204363) (lf 1204363)) (node (lf 128105521160357) (lf 117659958689846) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344827939109294114947140) (lf 91262686642184) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 134706416615604)) (node (node (lf 95117487743109) (lf 11275567132) (lf 95117487743109) (lf 95117487743109)) (node (lf 8929043885775664726162) (lf 101165472088072) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108007568553951382) (lf 135249460641806) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3375389)) (node (node (lf 117108525670533) (lf 10604118046) (lf 117108525670533) (lf 117108525670533)) (node (lf 101716973658265) (lf 936833944711200790) (lf 101716973658265) (lf 101716973658265)) (node (lf 123709958095056) (lf 114362497499206) (lf 123709958095056) (lf 123709958095056)) (lf 3244369)) (node (node (lf 1269907) (lf 94565516820524) (lf 1269907) (lf 1269907)) (node (lf 141300197744825) (lf 1071957876786708536) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638249700) (lf 9076897063737167347768) (lf 15638249700) (lf 15638249700)) (lf 10469531676))) (node (node (node (lf 11074117765) (lf 12886081600) (lf 11074117765) (lf 11074117765)) (node (lf 33538393350181) (lf 116561118134336) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535523156041) (lf 1062957271447273480) (lf 44535523156041) (lf 44535523156041)) (lf 7986913337)) (node (node (lf 87420906365067) (lf 85769423749148) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702591025301) (lf 698136016963354636) (lf 134702591025301) (lf 134702591025301)) (node (lf 794649) (lf 1153055654958497812) (lf 794649) (lf 794649)) (lf 3211559)) (node (node (lf 30238650327047) (lf 1008905283852566580) (lf 30238650327047) (lf 30238650327047)) (node (lf 1564851) (lf 15838961772) (lf 1564851) (lf 1564851)) (node (lf 1990891) (lf 17181802604) (lf 1990891) (lf 1990891)) (lf 3211625)) (node (node (lf 86441664369572064459407374) (lf 100067235512366) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 42336097181701) (lf 936857584546742342) (lf 42336097181701) (lf 42336097181701)) (node (lf 62129722466349) (lf 1153051260133146692) (lf 62129722466349) (lf 62129722466349)) (lf 810742501865848876))) (node (node (node (lf 4765048839) (lf 810740302104395800) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 123151745400908) (lf 1433647) (lf 1433647)) (node (lf 16309199059) (lf 1062977062656868360) (lf 16309199059) (lf 16309199059)) (lf 2105568)) (node (node (lf 13959831694) (lf 92369580556318) (lf 13959831694) (lf 13959831694)) (node (lf 93696104730989123407855638) (lf 698140415144149006) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056403) (lf 107763145932836) (lf 2056403) (lf 2056403)) (lf 3391797)) (node (node (lf 100615985488007) (lf 1008922876038611028) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094074925) (lf 1130534359360454692) (lf 4094074925) (lf 4094074925)) (node (lf 16443580645) (lf 7674737338654227218470) (lf 16443580645) (lf 16443580645)) (lf 3416479)) (node (node (lf 10773348927598900822020) (lf 11677859886) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117661100425350) (lf 1108013062084804712) (lf 117661100425350) (lf 117661100425350)) (node (lf 16040902830) (lf 1153049061915164752) (lf 16040902830) (lf 16040902830)) (lf 95668451278894))) (node (node (node (lf 80396297311661228071944203) (lf 10201186328) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1071952929991475342) (lf 917582) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704470204565) (lf 17181016076) (lf 134704470204565) (lf 134704470204565)) (lf 3178761)) (node (node (lf 46732801155093) (lf 8265006123018195828766) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772813337) (lf 747682760227078164) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101305045) (lf 16375513136) (lf 15101305045) (lf 15101305045)) (lf 3178821)) (node (node (lf 1677893641) (lf 819749697698054188) (lf 1677893641) (lf 1677893641)) (node (lf 4228309039) (lf 138001863180336) (lf 4228309039) (lf 4228309039)) (node (lf 7986798663) (lf 1107994367903711280) (lf 7986798663) (lf 7986798663)) (lf 774708756306296856)) (node (node (lf 10847144907794593103878) (lf 8265105214304626065460) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7047028805) (lf 10066509832) (lf 7047028805) (lf 7047028805)) (lf 16443662547) (lf 1597512))))) (node (node (node (node (node (lf 155655) (lf 116555749425219) (lf 155655) (lf 155655)) (node (lf 127005875314855) (lf 105565330604086) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874249) (lf 13153894408) (lf 57729796874249) (lf 57729796874249)) (lf 9224480056519836713138)) (node (node (lf 13624270987) (lf 117657945423896) (lf 13624270987) (lf 13624270987)) (node (lf 62125695688749) (lf 14362214486) (lf 62125695688749) (lf 62125695688749)) (node (lf 9003002017000365523092) (lf 9076680866765797359628) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326217)) (node (node (lf 99516071190675) (lf 954849988058873886) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543157) (lf 936833944576983060) (lf 4362543157) (lf 4362543157)) (node (lf 6510338079) (lf 134152767569976) (lf 6510338079) (lf 6510338079)) (lf 3162439)) (node (node (lf 10268885140) (lf 105564659515436) (lf 10268885140) (lf 10268885140)) (node (lf 12953575583) (lf 129752774836272) (lf 12953575583) (lf 12953575583)) (node (lf 15638257863) (lf 1071984262045827120) (lf 15638257863) (lf 15638257863)) (lf 954852741401444376))) (node (node (node (lf 872488965) (lf 94567664287788) (lf 872488965) (lf 872488965)) (node (lf 127555698237604) (lf 963875879145504832) (lf 127555698237604) (lf 127555698237604)) (node (lf 61028331806791) (lf 108856349163528) (lf 61028331806791) (lf 61028331806791)) (lf 7986896951)) (node (node (lf 774704907479523466) (lf 783712104586002460) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 64324987297813) (lf 114359611817992) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167513) (lf 1153052356020912142) (lf 5839167513) (lf 5839167513)) (lf 3408159)) (node (node (lf 7822230220957885309074) (lf 1008900885806055468) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 516157) (lf 11007123492) (lf 516157) (lf 516157)) (node (lf 843843) (lf 127557308317776) (lf 843843) (lf 843843)) (lf 3490139)) (node (node (lf 85837127663780156267462668) (lf 963864885774172204) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 140750441922744) (lf 936856485035114564) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638233256) (lf 8781541999571487998020) (lf 15638233256) (lf 15638233256)) (lf 10940039198))) (node (node (node (lf 882795696851353733) (lf 9664593996) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 90673421238059478307651596) (lf 7516815432) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62128917192783) (lf 1044943972181000200) (lf 62128917192783) (lf 62128917192783)) (lf 7852597305)) (node (node (lf 96217938911371) (lf 85769423781916) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002839869819446395028) (lf 747682759690207244) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12765570287955020955674) (lf 101165136543766) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3457325)) (node (node (lf 100615582834835) (lf 1008911880922333248) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466523) (lf 2097403) (lf 1466523) (lf 1466523)) (node (lf 1876069) (lf 891802890870849572) (lf 1876069) (lf 1876069)) (lf 3285391)) (node (node (lf 303139) (lf 1008901980485681198) (lf 303139) (lf 303139)) (node (lf 125908377182341) (lf 1098987171132375110) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307833233580) (lf 9076734941847163109446) (lf 130307833233580) (lf 130307833233580)) (lf 107213927071788))) (node (node (node (lf 13355901063) (lf 95667712540696) (lf 13355901063) (lf 13355901063)) (node (lf 25841409253391) (lf 14227767372) (lf 25841409253391) (lf 25841409253391)) (node (lf 1744981) (lf 1099008059235991560) (lf 1744981) (lf 1744981)) (lf 3162371)) (node (node (lf 12013707411) (lf 94568603549726) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 828747553117241358) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 135250937036836) (lf 1810525) (lf 1810525)) (lf 3424567)) (node (node (lf 7896026205551489900690) (lf 1376368) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 499741) (lf 1130511269750145062) (lf 499741) (lf 499741)) (node (lf 15906676901) (lf 1044942872669356080) (lf 15906676901) (lf 15906676901)) (lf 3383707)) (node (node (lf 99517145063557) (lf 954862082686779444) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259987013) (lf 1099009161364930670) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856913457) (lf 1153051262549065832) (lf 62129856913457) (lf 62129856913457)) (lf 12080930868)))) (node (node (node (node (lf 1204357) (lf 14362001475) (lf 1204357) (lf 1204357)) (node (lf 8486322024707362447522) (lf 12214435894) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5302214667) (lf 15838576648) (lf 5302214667) (lf 5302214667)) (lf 958549)) (node (node (lf 42334217805837) (lf 711654508266242076) (lf 42334217805837) (lf 42334217805837)) (node (lf 1369155863667154990) (lf 85222083428360) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 5839052823) (lf 8707800028486463782924) (lf 5839052823) (lf 5839052823)) (lf 3162383)) (node (node (lf 86321931657349) (lf 10603823134) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107974313) (lf 10403102742) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101321431) (lf 114362363281476) (lf 15101321431) (lf 15101321431)) (lf 3342663)) (node (node (lf 12349284500) (lf 94565516771372) (lf 12349284500) (lf 12349284500)) (node (lf 1581121) (lf 138005084799024) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 1108016358136594480) (lf 16040911015) (lf 16040911015)) (lf 92369916755996))) (node (node (node (lf 1409392645) (lf 95667175915566) (lf 1409392645) (lf 1409392645)) (node (lf 11611234443) (lf 963875879145537600) (lf 11611234443) (lf 11611234443)) (node (lf 61029271330887) (lf 130849266073608) (lf 61029271330887) (lf 61029271330887)) (lf 135805928259766)) (node (node (lf 25840603750411) (lf 810733702350274588) (lf 25840603750411) (lf 25840603750411)) (node (lf 101716973740197) (lf 130852286480392) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839069209) (lf 107762072190996) (lf 5839069209) (lf 5839069209)) (lf 3522847)) (node (node (lf 1237015) (lf 95668786544686) (lf 1237015) (lf 1237015)) (node (lf 417835) (lf 2056240) (lf 417835) (lf 417835)) (node (lf 1990885) (lf 129757942218856) (lf 1990885) (lf 1990885)) (lf 3408225)) (node (node (lf 990895282651873428) (lf 11543642156) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 614467) (lf 1130533261996294212) (lf 614467) (lf 614467)) (node (lf 15906726059) (lf 8560226106682844512324) (lf 15906726059) (lf 15906726059)) (lf 98967322124340))) (node (node (node (lf 2617319431) (lf 14362476630) (lf 2617319431) (lf 2617319431)) (node (lf 130304812884133) (lf 1008922871206674504) (lf 130304812884133) (lf 130304812884133)) (node (lf 12396716473473078755400) (lf 1107994367903711240) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 2056435)) (node (node (lf 783713206245908618) (lf 954848890426392604) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 31339772796967) (lf 891797947766325260) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056413) (lf 127553416003606) (lf 2056413) (lf 2056413)) (lf 3457327)) (node (node (lf 118208171548823) (lf 117659019165768) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056347) (lf 882795697320525860) (lf 2056347) (lf 2056347)) (node (lf 7047258149) (lf 1153052357497307172) (lf 7047258149) (lf 7047258149)) (lf 3252619)) (node (node (lf 1351843) (lf 7896161322331974303790) (lf 1351843) (lf 1351843)) (node (lf 1026937276495052932) (lf 1044949473161969744) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1957999) (lf 1153049061244076102) (lf 1957999) (lf 1957999)) (lf 11544059948))) (node (node (node (lf 1188989884648439812) (lf 7896071238244798824472) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 91277957943850287122169870) (lf 15033172044) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327135043605) (lf 140753998102536) (lf 64327135043605) (lf 64327135043605)) (lf 3227907)) (node (node (lf 14161436819) (lf 810734799580200990) (lf 14161436819) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 1044920335231418382) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321693) (lf 130853024677926) (lf 6510321693) (lf 6510321693)) (lf 3350935)) (node (node (lf 1253401) (lf 810742496027377708) (lf 1253401) (lf 1253401)) (node (lf 12685058221) (lf 1044926383417786406) (lf 12685058221) (lf 12685058221)) (node (lf 1892455) (lf 1107993268392067120) (lf 1892455) (lf 1892455)) (lf 9664266307)) (node (node (lf 8412526040113757855906) (lf 1008905279020564532) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535120453641) (lf 76969035268104) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129722499121) (lf 1153056760107286632) (lf 62129722499121) (lf 62129722499121)) (lf 105564055928896)))) (node (node (node (node (lf 1204359) (lf 10201727000) (lf 1204359) (lf 1204359)) (node (lf 101716168335525) (lf 954863184077553718) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928820162573) (lf 2097160) (lf 59928820162573) (lf 59928820162573)) (lf 7852564533)) (node (node (lf 95117487743115) (lf 92369446305820) (lf 95117487743115) (lf 95117487743115)) (node (lf 12282405043) (lf 137999849668616) (lf 12282405043) (lf 12282405043)) (node (lf 135804116066455) (lf 91268994875406) (lf 135804116066455) (lf 135804116066455)) (lf 3195157)) (node (node (lf 117108257235077) (lf 8265105202209998159902) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107875993) (lf 882790749182656534) (lf 101717107875993) (lf 101717107875993)) (node (lf 1585320401457348688) (lf 134153572876356) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3359055)) (node (node (lf 221203) (lf 1008900880974053420) (lf 221203) (lf 221203)) (node (lf 1441187619047702576) (lf 882806692436803640) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1908841) (lf 140753998102576) (lf 1908841) (lf 1908841)) (lf 810737553593761820))) (node (node (node (lf 4630683653) (lf 12080775220) (lf 4630683653) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 105560633098304) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100948774286038799349235726) (lf 891820483057057800) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1112522164304265398)) (node (node (lf 43433863667727) (lf 105563585773596) (lf 43433863667727) (lf 43433863667727)) (node (lf 103916265447573) (lf 135250333057032) (lf 103916265447573) (lf 103916265447573)) (node (lf 696393) (lf 17181081620) (lf 696393) (lf 696393)) (lf 3309861)) (node (node (lf 30238650327059) (lf 98967321378868) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548459) (lf 16845946950) (lf 1548459) (lf 1548459)) (node (lf 1990887) (lf 17181769832) (lf 1990887) (lf 1990887)) (lf 3162467)) (node (node (lf 10551960965571011592206) (lf 810743597954924590) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1663171) (lf 1130537660042870852) (lf 1663171) (lf 1663171)) (node (lf 7584194667) (lf 8707908145663846449220) (lf 7584194667) (lf 7584194667)) (lf 1376419))) (node (node (node (lf 4764852231) (lf 85772107743256) (lf 4764852231) (lf 4764852231)) (node (lf 1062944631225090188) (lf 14362001480) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5839167571) (lf 1071971067906097160) (lf 5839167571) (lf 5839167571)) (lf 208914994659388)) (node (node (lf 9731948684) (lf 123155772080156) (lf 9731948684) (lf 9731948684)) (node (lf 34638307581975) (lf 1071941932861472780) (lf 34638307581975) (lf 34638307581975)) (node (lf 2056415) (lf 135249997512726) (lf 2056415) (lf 2056415)) (lf 3211569)) (node (node (lf 100615985488019) (lf 123156577386572) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575917) (lf 1044925283906158628) (lf 4362575917) (lf 4362575917)) (node (lf 7852564517) (lf 891803990382477350) (lf 7852564517) (lf 7852564517)) (lf 3219847)) (node (node (lf 1351717) (lf 117659421818926) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 1071984265065775208) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407344877742) (lf 9076870049835984470086) (lf 131407344877742) (lf 131407344877742)) (lf 107214061273134))) (node (node (node (lf 1138699) (lf 83570400493592) (lf 1138699) (lf 1138699)) (node (lf 131403384938639) (lf 117655261069390) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470319253) (lf 114358605185036) (lf 134704470319253) (lf 134704470319253)) (lf 3482023)) (node (node (lf 29139004465171) (lf 819741998432305182) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653868811560468630) (lf 698140415546802196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761933) (lf 13959299120) (lf 761933) (lf 761933)) (lf 3506497)) (node (node (lf 1677910025) (lf 98967589650476) (lf 1677910025) (lf 1677910025)) (node (lf 4362592311) (lf 1107976778201088038) (lf 4362592311) (lf 4362592311)) (node (lf 7047274535) (lf 1062958370958917680) (lf 7047274535) (lf 7047274535)) (lf 1335440)) (node (node (lf 1368103) (lf 12080234548) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 1062927584632881160) (lf 5436416069) (lf 5436416069)) (node (lf 13577312604388730732592) (lf 1153056760912593012) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 5235081283)))) (node (node (node (node (lf 1335435) (lf 10604380190) (lf 1335435) (lf 1335435)) (node (lf 101166412513444) (lf 123157516910646) (lf 101166412513444) (lf 101166412513444)) (node (lf 100344237589254090412032012) (lf 882796790993436680) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 134706416484532)) (node (node (lf 95118293082253) (lf 774704902915325980) (lf 95118293082253) (lf 95118293082253)) (node (lf 1482805) (lf 107762541953032) (lf 1482805) (lf 1482805)) (node (lf 1108003719927611542) (lf 1153012773601722382) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3391773)) (node (node (lf 117110136348821) (lf 783720904437121068) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115288604825) (lf 1044920335768289302) (lf 106115288604825) (lf 106115288604825)) (node (lf 140752589668572) (lf 127556637229126) (lf 140752589668572) (lf 140752589668572)) (lf 3490133)) (node (node (lf 1269899) (lf 11543363628) (lf 1269899) (lf 1269899)) (node (lf 141300197728441) (lf 1130538758749208632) (lf 141300197728441) (lf 141300197728441)) (node (lf 128108541542568) (lf 1153056756886061112) (lf 128108541542568) (lf 128108541542568)) (lf 878296495940796446))) (node (node (node (lf 13221601413) (lf 9664299080) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 963875880890449984) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412365) (lf 1071964470836232200) (lf 53331750412365) (lf 53331750412365)) (lf 974953)) (node (node (lf 96216999387275) (lf 10469572636) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702322458773) (lf 698139315498287116) (lf 134702322458773) (lf 134702322458773)) (node (lf 598041) (lf 1153056754470141972) (lf 598041) (lf 598041)) (lf 3309863)) (node (node (lf 47832447049751) (lf 12080971828) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564843) (lf 15973179502) (lf 1564843) (lf 1564843)) (node (lf 1925315) (lf 135255903092846) (lf 1925315) (lf 1925315)) (lf 3309929)) (node (node (lf 855771350710796430) (lf 8265006131814288850990) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 55531042086981) (lf 1044943975603830854) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315497005) (lf 1153052359644790852) (lf 7315497005) (lf 7315497005)) (lf 864785697394393132))) (node (node (node (lf 10134610055) (lf 92369178198040) (lf 10134610055) (lf 10134610055)) (node (lf 26941189349415) (lf 7516831820) (lf 26941189349415) (lf 26941189349415)) (node (lf 14295916691) (lf 1071984262045827080) (lf 14295916691) (lf 14295916691)) (lf 2105536)) (node (node (lf 13959831692) (lf 11275583518) (lf 13959831692) (lf 13959831692)) (node (lf 101717107957927) (lf 10403037198) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728667) (lf 108862657576996) (lf 1728667) (lf 1728667)) (lf 3424565)) (node (node (lf 118208171532423) (lf 117659019378774) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094074909) (lf 1098968479434702884) (lf 4094074909) (lf 4094074909)) (node (lf 15638241477) (lf 1153052357631524902) (lf 15638241477) (lf 15638241477)) (lf 3441021)) (node (node (lf 88255274414894044026257412) (lf 819754093328646196) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 126457193447558) (lf 1130538761970434152) (lf 126457193447558) (lf 126457193447558)) (node (lf 62129856946281) (lf 1153051260938453072) (lf 62129856946281) (lf 62129856946281)) (lf 95665028358190))) (node (node (node (lf 9597722763) (lf 8265096191712208519192) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260750) (lf 117661971955796) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098999269653364932) (lf 7305649320498383061004) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3211529)) (node (node (lf 29139004465157) (lf 864777997390446622) (lf 29139004465157) (lf 29139004465157)) (node (lf 3825655861) (lf 85222083657748) (lf 3825655861) (lf 3825655861)) (node (lf 15101304989) (lf 16509747248) (lf 15101304989) (lf 15101304989)) (lf 3195205)) (node (node (lf 3825410069) (lf 100067101294636) (lf 3825410069) (lf 3825410069)) (node (lf 4228309023) (lf 108862053597232) (lf 4228309023) (lf 4228309023)) (node (lf 7986798631) (lf 140750776483888) (lf 7986798631) (lf 7986798631)) (lf 783715955561054232)) (node (node (lf 10847144912192639614982) (lf 117659824472116) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4899512329) (lf 1062931982679457800) (lf 4899512329) (lf 4899512329)) (lf 16443662515) (lf 5235114019))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 14228414548) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127004935774343) (lf 963870381587365942) (lf 127004935774343) (lf 127004935774343)) (node (lf 7047028745) (lf 13288128520) (lf 7047028745) (lf 7047028745)) (lf 2007157)) (node (node (lf 13624500363) (lf 123155503644696) (lf 13624500363) (lf 13624500363)) (node (lf 62126769446959) (lf 15033303136) (lf 62126769446959) (lf 62126769446959)) (node (lf 1098999269653250196) (lf 8707754992490189996044) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3457291)) (node (node (lf 117108257235091) (lf 963857187447832606) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825639449) (lf 1044920335634071572) (lf 3825639449) (lf 3825639449)) (node (lf 6376054863) (lf 135252279214136) (lf 6376054863) (lf 6376054863)) (lf 3211591)) (node (node (lf 101165338640532) (lf 94563100852268) (lf 101165338640532) (lf 101165338640532)) (node (lf 12819292335) (lf 130852286480432) (lf 12819292335) (lf 12819292335)) (node (lf 15638257831) (lf 140753058463792) (lf 15638257831) (lf 15638257831)) (lf 89620399128600))) (node (node (node (lf 1409359877) (lf 954857688666898476) (lf 1409359877) (lf 1409359877)) (node (lf 3154485291) (lf 105560633049152) (lf 3154485291) (lf 3154485291)) (node (lf 44535523106831) (lf 114354578391048) (lf 44535523106831) (lf 44535523106831)) (lf 7986667575)) (node (node (lf 774704907278172292) (lf 95667980976156) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93089501971846011145191444) (lf 138004279394312) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510272585) (lf 1153056754067488782) (lf 6510272585) (lf 6510272585)) (lf 3440927)) (node (node (lf 7822230218758660702340) (lf 94569275195436) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 499755) (lf 11141341222) (lf 499755) (lf 499755)) (node (lf 106994141370981130044981282) (lf 129756331606096) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3539291)) (node (node (lf 103914386137229) (lf 117659287601196) (lf 103914386137229) (lf 103914386137229)) (node (lf 140750441906360) (lf 1044942876092203076) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449976939) (lf 9002902928456405270596) (lf 7449976939) (lf 7449976939)) (lf 10603749406))) (node (node (node (lf 1105927) (lf 1179724) (lf 1105927) (lf 1105927)) (node (lf 130303739125925) (lf 622664) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750395977) (lf 1062958370958917640) (lf 53331750395977) (lf 53331750395977)) (lf 958521)) (node (node (lf 6420178585566483398790) (lf 10469605404) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857884217955877012) (lf 85221546786828) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827037) (lf 107762206408726) (lf 1827037) (lf 1827037)) (lf 3522861)) (node (node (lf 118207768879251) (lf 105564391473216) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056371) (lf 747687708499165220) (lf 2056371) (lf 2056371)) (node (lf 7315726437) (lf 7305793448880598712356) (lf 7315726437) (lf 7315726437)) (lf 3408241)) (node (node (lf 319523) (lf 11677564974) (lf 319523) (lf 319523)) (node (lf 125358554259650) (lf 1130537660177088582) (lf 125358554259650) (lf 125358554259650)) (node (lf 15906717868) (lf 8707908146763358076998) (lf 15906717868) (lf 15906717868)) (lf 954857689941966892))) (node (node (node (lf 13356032135) (lf 810731500642664472) (lf 13356032135) (lf 13356032135)) (node (lf 34637770711055) (lf 117655261069388) (lf 34637770711055) (lf 34637770711055)) (node (lf 7852433477) (lf 140753326931976) (lf 7852433477) (lf 7852433477)) (lf 3187075)) (node (node (lf 14161191059) (lf 95668115193886) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 882790748645785614) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321749) (lf 17181212708) (lf 6510321749) (lf 6510321749)) (lf 3359035)) (node (node (lf 7896026202252887867526) (lf 783720898263105580) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953559221) (lf 891803996086911014) (lf 12953559221) (lf 12953559221)) (node (lf 16443547845) (lf 1062957271447273520) (lf 16443547845) (lf 16443547845)) (lf 11275624592)) (node (node (lf 125906229469349) (lf 98963563282484) (lf 125906229469349) (lf 125906229469349)) (node (lf 40136939708425) (lf 1130537662861443182) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856716849) (lf 1153052362060709992) (lf 62129856716849) (lf 62129856716849)) (lf 12080144436)))) (node (node (node (node (lf 1335429) (lf 15033172035) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 12214452278) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128656485138570) (lf 15972810760) (lf 128656485138570) (lf 128656485138570)) (lf 958517)) (node (node (lf 9887652997285959254020) (lf 8264852999531353325596) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1369155863667154988) (lf 1269768) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 47834326425623) (lf 9003074034455920082956) (lf 47834326425623) (lf 47834326425623)) (lf 3244303)) (node (node (lf 99516339658901) (lf 954849988058923038) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107974297) (lf 738675561106538518) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101321375) (lf 127556503011396) (lf 15101321375) (lf 15101321375)) (lf 3457357)) (node (node (lf 1269787) (lf 11543314476) (lf 1269787) (lf 1269787)) (node (lf 11806208975238779568176) (lf 135250333057072) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16577781959) (lf 140753461166128) (lf 16577781959) (lf 16577781959)) (lf 774708756574732316))) (node (node (node (lf 2483134469) (lf 95667175931950) (lf 2483134469) (lf 2483134469)) (node (lf 15772000427) (lf 1008911876090331200) (lf 15772000427) (lf 15772000427)) (node (lf 52232104501263) (lf 134148203610120) (lf 52232104501263) (lf 52232104501263)) (lf 135805928128694)) (node (node (lf 43432789794827) (lf 98966515908636) (lf 43432789794827) (lf 43432789794827)) (node (lf 101716973740181) (lf 138004682096648) (lf 101716973740181) (lf 101716973740181)) (node (lf 712729) (lf 129752305074196) (lf 712729) (lf 712729)) (lf 3178789)) (node (node (lf 30238650343447) (lf 1008901985317683246) (lf 30238650343447) (lf 30238650343447)) (node (lf 11584834534455200006170) (lf 12349300792) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1876163) (lf 130857453863016) (lf 1876163) (lf 1876163)) (lf 3490145)) (node (node (lf 990895282651873420) (lf 810743595539005486) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 680003) (lf 1071964473856475204) (lf 680003) (lf 680003)) (node (lf 16040943819) (lf 8781587035567761784900) (lf 16040943819) (lf 16040943819)) (lf 100066832859171))) (node (node (node (lf 4764803079) (lf 15033565280) (lf 4764803079) (lf 4764803079)) (node (lf 130303739076749) (lf 116555749425224) (lf 130303739076749) (lf 130303739076749)) (node (lf 1835217) (lf 140750776483848) (lf 1835217) (lf 1835217)) (lf 2056427)) (node (node (lf 783713206245908614) (lf 116558702215196) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 31339772698647) (lf 936833944040112140) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810587) (lf 129752439291926) (lf 1810587) (lf 1810587)) (lf 3506479)) (node (node (lf 100615582834823) (lf 123156577386568) (lf 100615582834823) (lf 100615582834823)) (node (lf 9224227824150015983770) (lf 1130511269615927332) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7315693637) (lf 1153055656032239652) (lf 7315693637) (lf 7315693637)) (lf 3424633)) (node (node (lf 1368227) (lf 954858786031042606) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 1071971070926241872) (lf 1630279) (lf 1630279)) (node (lf 62129856897071) (lf 8781713137456840015942) (lf 62129856897071) (lf 62129856897071)) (lf 819750800632234030))) (node (node (node (lf 9740205143286557491204) (lf 105563317338136) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 91277957943850287122137102) (lf 917580) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 102762974726246480931749908) (lf 90169349013516) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3260675)) (node (node (lf 7748434236364146507923) (lf 7822230222052832739358) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 1071941932995690510) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820749) (lf 134151559610406) (lf 6241820749) (lf 6241820749)) (lf 3375425)) (node (node (lf 13745439023113) (lf 7822230229749414133804) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058205) (lf 1062940781927301158) (lf 12685058205) (lf 12685058205)) (node (lf 7449944167) (lf 140750642249776) (lf 7449944167) (lf 7449944167)) (lf 9664299043)) (node (node (lf 8412490009117514285188) (lf 98963563315252) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047028807) (lf 1098955282677071880) (lf 7047028807) (lf 7047028807)) (node (lf 62129454063665) (lf 9003083094431732973676) (lf 62129454063665) (lf 62129454063665)) (lf 12886237248)))) (node (node (node (node (lf 1335431) (lf 10470162460) (lf 1335431) (lf 1335431)) (node (lf 128104447402149) (lf 116560447045686) (lf 128104447402149) (lf 128104447402149)) (node (lf 59929625468997) (lf 891802890870751240) (lf 59929625468997) (lf 59929625468997)) (lf 7852433461)) (node (node (lf 95118293049483) (lf 954855490448949276) (lf 95118293049483) (lf 95118293049483)) (node (lf 12148170899) (lf 10402267144) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568553951430) (lf 9529851918) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3277077)) (node (node (lf 117110136316053) (lf 117658348077086) (lf 117110136316053) (lf 117110136316053)) (node (lf 106115288703145) (lf 1130511268676403222) (lf 106115288703145) (lf 106115288703145)) (node (lf 141302345490641) (lf 135253084520516) (lf 141302345490641) (lf 141302345490641)) (lf 3457359)) (node (node (lf 1286299) (lf 11543347244) (lf 1286299) (lf 1286299)) (node (lf 1441187619047669808) (lf 891813891691561016) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7584161865) (lf 9003056044246666379320) (lf 7584161865) (lf 7584161865)) (lf 954852741669879836))) (node (node (node (lf 4630814725) (lf 100065222426678) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 12885540928) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465358) (lf 936856480001851400) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7986913385)) (node (node (lf 9961448981879698046982) (lf 85767007830044) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 101716973625493) (lf 138005219033096) (lf 101716973625493) (lf 101716973625493)) (node (lf 696345) (lf 8781713109969049321492) (lf 696345) (lf 696345)) (lf 3326245)) (node (node (lf 47830836371475) (lf 98967321411636) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548443) (lf 15570526312) (lf 1548443) (lf 1548443)) (node (lf 1892547) (lf 134156257230956) (lf 1892547) (lf 1892547)) (lf 3342691)) (node (node (lf 10551960982613777399830) (lf 98967723868206) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1613893) (lf 1107993270875504708) (lf 1613893) (lf 1613893)) (node (lf 7584194637) (lf 8781695121958818873412) (lf 7584194637) (lf 7584194637)) (lf 783720904101576748))) (node (node (node (lf 2617434119) (lf 8264852997332330070040) (lf 2617434119) (lf 2617434119)) (node (lf 1062952877763674252) (lf 15033172040) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5704933395) (lf 1098992666072973320) (lf 5704933395) (lf 5704933395)) (lf 208914457788476)) (node (node (lf 114358941237388) (lf 10469900316) (lf 114358941237388) (lf 114358941237388)) (node (lf 65424633159703) (lf 1098963530625744908) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826971) (lf 17181098006) (lf 1826971) (lf 1826971)) (lf 3244337)) (node (node (lf 118208171532435) (lf 1376332) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575901) (lf 1062939682415673380) (lf 4362575901) (lf 4362575901)) (node (lf 6778560549) (lf 140748628820006) (lf 6778560549) (lf 6778560549)) (lf 3375485)) (node (node (lf 10773132750418740527108) (lf 1008901981559586862) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127008023044231) (lf 1099005862830047336) (lf 127008023044231) (lf 127008023044231)) (node (lf 131407344877742) (lf 1153052359779008582) (lf 131407344877742) (lf 131407344877742)) (lf 1008901984982138926))) (node (node (node (lf 1006739467) (lf 10201137176) (lf 1006739467) (lf 1006739467)) (node (lf 855780147877691534) (lf 14362001486) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134705007206597) (lf 129751768203276) (lf 134705007206597) (lf 134705007206597)) (lf 3514795)) (node (node (lf 29139004497941) (lf 819741998834958366) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515577) (lf 10403086356) (lf 1515577) (lf 1515577)) (node (lf 6241755165) (lf 15838576688) (lf 6241755165) (lf 6241755165)) (lf 3522881)) (node (node (lf 3825410071) (lf 819749695013699628) (lf 3825410071) (lf 3825410071)) (node (lf 4362592303) (lf 1130538757541249062) (lf 4362592303) (lf 4362592303)) (node (lf 7449927751) (lf 1071965570347876400) (lf 7449927751) (lf 7449927751)) (lf 734172511369134104)) (node (node (lf 56628003266567) (lf 8265096207105371308084) (lf 56628003266567) (lf 56628003266567)) (node (lf 57729796874309) (lf 1098956382188716040) (lf 57729796874309) (lf 57729796874309)) (lf 1990771) (lf 7516782659)))) (node (node (node (node (lf 1335443) (lf 95668787085358) (lf 1335443) (lf 1335443)) (node (lf 1044936279962468516) (lf 12214730806) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100344827885064449117683724) (lf 936839987327189000) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1103514964915290292)) (node (node (lf 95118293049477) (lf 94568469331996) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987412501) (lf 138001863180296) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108007568553853078) (lf 882783596853985294) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3490077)) (node (node (lf 117110136283269) (lf 94569274867756) (lf 117110136283269) (lf 117110136283269)) (node (lf 864792845495992488) (lf 1071941933532561430) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 140752589668560) (lf 129755660517446) (lf 140752589668560) (lf 140752589668560)) (lf 3359067)) (node (node (lf 1286173) (lf 8265096202707324796972) (lf 1286173) (lf 1286173)) (node (lf 106115624304824) (lf 140754334187576) (lf 106115624304824) (lf 106115624304824)) (node (lf 128108541542568) (lf 7674737355146901635140) (lf 128108541542568) (lf 128108541542568)) (lf 810737553727979550))) (node (node (node (lf 11074183301) (lf 116557896908872) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416805) (lf 117660629778496) (lf 59926672416805) (lf 59926672416805)) (node (lf 62127843434573) (lf 1098986069003108360) (lf 62127843434573) (lf 62127843434573)) (lf 7986815033)) (node (node (lf 87420906365063) (lf 85767142080540) (lf 87420906365063) (lf 87420906365063)) (node (lf 6936804533563976614036) (lf 698140415009931276) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 778333) (lf 90170020102166) (lf 778333) (lf 778333)) (lf 3326247)) (node (node (lf 84023517546408279848181778) (lf 100066833006646) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 1564827) (lf 16846323828) (lf 1564827) (lf 1564827)) (node (lf 1925283) (lf 17181818990) (lf 1925283) (lf 1925283)) (lf 3342697)) (node (node (lf 999886538786652302) (lf 864786793483468846) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 97926681079912863791333380) (lf 1062958374113345606) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 110016382146554406048989228) (lf 8707800060372300988486) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 107213927022636))) (node (node (node (lf 11208351879) (lf 11275534360) (lf 11208351879) (lf 11208351879)) (node (lf 26941189316623) (lf 639052) (lf 26941189316623) (lf 26941189316623)) (node (lf 16309215443) (lf 1108013059601661960) (lf 16309215443) (lf 16309215443)) (lf 17248813248)) (node (node (lf 1543675923) (lf 6641602572536254922782) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957911) (lf 738675560569667598) (lf 101717107957911) (lf 101717107957911)) (node (lf 2056395) (lf 114360215797796) (lf 2056395) (lf 2056395)) (lf 3506485)) (node (node (lf 118209782210711) (lf 14362673238) (lf 118209782210711) (lf 118209782210711)) (node (lf 499765) (lf 1107975678689460260) (lf 499765) (lf 499765)) (node (lf 15638241445) (lf 1153056755678101542) (lf 15638241445) (lf 15638241445)) (lf 3473789)) (node (node (lf 99517413531813) (lf 8264961099116549947444) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575395639430) (lf 1071986464089030764) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129856946257) (lf 9003083079038570184784) (lf 62129856946257) (lf 62129856946257)) (lf 11678277678))) (node (node (node (lf 11476770955) (lf 954846691403137048) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664227982) (lf 123159530176596) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 990909030104334484) (lf 891789696731316236) (lf 990909030104334484) (lf 990909030104334484)) (lf 3227913)) (node (node (lf 46732801187861) (lf 105563719991326) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953558553) (lf 828747553519894548) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832803997) (lf 2097200) (lf 14832803997) (lf 14832803997)) (lf 3227973)) (node (node (lf 3825410057) (lf 864785691287486508) (lf 3825410057) (lf 3825410057)) (node (lf 4228243487) (lf 138001997414448) (lf 4228243487) (lf 4228243487)) (node (lf 6912794663) (lf 1062963868517138480) (lf 6912794663) (lf 6912794663)) (lf 810737553325326360)) (node (node (lf 100617059377319) (lf 123157382692916) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259970569) (lf 11006148616) (lf 57729259970569) (lf 57729259970569)) (lf 16577880275) (lf 116559171977292))))))
set_option maxRecDepth 524288 in
private def p22181 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xabc1a745bf8b4e16fa79fc2bb02493cf629b853900410b5e1d582d709223c7c78bcf170e153cee1d985591e7300f41e54f378b0e168279ac15303153cce027857a9e6316142cd4211839e0842039c47b0576187a038c01b014d0006038800100e53cbe17282109e5b0ea401583c09e5716042eb4f119e221702794c5870b353c9e119834e9e4b069c0944f238056127a790c1c70afa0b5c0fe4f1f838e15fc0fe4f1d876215741e64ec9838e05cc1678ec900e13c6e12f81fa9e331c2c78b81fa815300e4054457b875615ec24583d48e0f1bf43834f178e521af278ac26103f53c4e2e18f118a76186224fc3a90aa6119c1e0449d893a134424f4e8380ce3a0a787c45909353c362fc85670a853c1623483c09c1b0ec4706468385ae3c12248c57b09220f52179c7290d050bc6178833b05e53c2e2ad85a09d5307147544f05838e3c12347c74d0d1d3c26006800902c13c1e00481629e0b15d402b81fc87b30ecc1ec42c980c20f72162c2c906660b12781c4fb1e03143428d4e6380ce398a77fc14d0a22126a77ec11109fe120277dc55d0b3505a60bf817b195505960b4801502c918866a18ce7054a32d230ec0e30241172e310852d0c39171e2e5852b0b8d3be63af86c58e961b1277bc65d0a3d1b1e37c86c69deb15ac0f9475988e6138a365c26d0eb21d6c3654ef38b521752778c5f90c35084e1c4838b04253bbe1c382ec9ddb14a429585d48e7f1bb439f41d9838a00bc12181d88c6701f4051462f8c5e14d43194e2b833238ac2714ee782163b9a775c1cf0b22084a290c3831ce1147e29084c70a3d1b963a886e49dd3189c4354ee789fe0e5a772c62d0c560bac24c4ee385ce12620d7c197035d3b861c185d49dbf01f40504edd833a065c0504edb83a208b40104ec3809e3b0a76ccdff063a048276bc5810ba53b561c1839e9da715fc1e9c3ab07a5366e32186491b353b462c585d29d9f0eac02d83d49d9b0cdc1a482509d97073c2c685429d9307f4763c5d90cf53aee1f68eba9d8b096c06748338c1e18344194ec180da1ac635887550cf91b5e3a686d68e7316640fd85d90e711b4e3a986d29d773aec760806c9d870eac1e9870580da1c14760c7530cf53afe31b8b909d7b08ac13b45ff8a8619342ff84e29d770eac0e386b90e0a07f431383d483bb071472e81dc9d730ddc1c8474f86ae0e4a339c6730e9d0efe1d483be9d6f1d4c3824eb5838a0762759c2770bad3ac610085d69d5f0d7c3294ead8b02166a755c64d0bf6138a754c2a10a9a00cc0ed40a981c6048a052c0a5001602a2708c3891c213a9e0c9837d025e06da74fc19306fe02d40dc442386ee3a7a20fc3630b7a195a1d3c515072a1cbc39886f4838306640e0412b883e13042114125824a003409543a5874e0cc41d2466b80820f22334c0070cd619a2752c5af081d0f7e03283b3092a163c1ef4ea38aba0f1a2cfc2170b3d3a862a681d888ef11c423b84e29d3f0d641ca4e9d8762073402180209d37158c1e346958eaa1a52578caf115de138a74cc56b00860f2a380c7290e013a5e3aa86b09d2b0a741904e938b0a3a4235bc0e5069d19c633886b68113067404443db87660f6a748c3b307b93a3e2c58e8d8b2609e2741c3b31d053a2e0f080208cf31ab428a86790e6539de00d816a8d4739dc3514e89886a1aa633a86a89d0f16a42e94e85886a1c543ab4e838b260f72740c591042139fe0e782129cfb03a40b04e7b81c6058273cc371035939de3b2872a9ceb046c08580209ce7041c08a80209ce308ac13e41ad89fe06b2737c3b307bd39b61d9859307bd39ae0e78593042539a61b583a29ccf1bfc345c74d0d15397e0cb8e5e8e2b1d9438a46978e8a1a5a732c5f90c311bf63aa86fc9cc7164c10847178d3a1cb233ac6750e2d3986703872c9cbf0dac0d74e5d8e021ca435a4e5b86d238da064c199033a032272cc60f06be195272bc5a90b85395611582789ca7160c2cd4e518ab6186c29a859a9a0314a43164a4f896e293a2d2c6430c8e34022d1c5a30a521692727cd050c9234c2726c5350a76174a725c5290a56174a148c2910551392633b87609c8f022c2d98e369c8b162431647498cea1d22712c3611c49390e7038e309c830da41cf4e3186ba38c271fc3691c7b0c741cf4e3b863237f271cc1d103a60d3a71bc22b04ad38d60a981849c670cd413c4e3189f2183c32a4e1986ea3862717ce1d07251b06378869d8eb61a72333ce1d072108a633386c1045138b60ef836d04a138ae07581c08db71d6c36d47478e8e17d2714c0f10c0e1202713c5b90489389627c85b90cad388e14a8e2184560db41a74e1f832213e40d04e1d9c0e1bc270dc36f021e0e5a70cc29305b5385e18a818a9c2b13e432a4e13822e0632708c19902960702707c55b0b3538362b383cc8bb71abc2ecc7530d71033e2ec85330bb503360668013019d1bde33c86f68da319e436847358cce1cd429346cd8e961b32364c7650d91382e0718020838706640e14e0988b212023a3c7471c0f1d6c3ac4e058dde380e3b286a28d571cc43554e0186660bba6ffc3171bfb0d9c1cf4dfb86da094a34fc32b048919de33b869e873311142818514835b065c08881ac872f065c0d6432587320c941cb4df9832213b41ab81a09bef064c2828379036d17ce14385d10be516c62d8834909c5) (q (ReplayFast.packedGroup 6 0xb4e024806a847705e47ca86b1000101ee0e283ab0cfa19ec74b85d91d6e3ad478f83d307aa08ec11c82d505a604e41978669081a01ea705c05d1c153f862bf81fa9fbf3b047cb4f8180be3e027eec0e702413f6e0148ec11f8d3f667c0827502be0342366c575009a3aec0fe829306f609b4366832e9faf15d42a685ef0b313f560308f629e2f00ec06e455388da154a375c48905963c5a33ac6fd009a071c015854b0cd20f041df840d09de10dc33a86ea9fa700e479281291c72393a7e8c36b073d099e09a866884cb15340148575009219f433d8e970bb21c840ed87291d7607f4149835b04ca099c361c6990d8609127e7c02707fa3e1a0ebc2a103ad3ebe01f8fae9f9b17f414d4f2580723c927e5c06305c608427e4c03d07913f1e2a68f969f7715ac7dd4fc58ae60fcc0148fc38a9a3ee27e0c02b00dd3efe0128fbd809201b27ddc04307993ee639f806c9f6f152c7d84fb58ad60ad27d9c55d056938360208e0c9f630f041df84ef08aa108438786ea9e2b15e478a4faf8436157c7d6c2b703e13eae2bc87269f4b0a8c7d24fa980ca3a4a7d3c557077d3e862bc80251f413e962aa81da9e33155c78c4fa38b0a0b227d0c2691f3f01b47cecec703f516862c285a09f3717bc1f585989f33199434480909f2f00bc11e8eb49f2b00d415081da9f2715a40f84f0b8b0e3c2a7c8c4c709353e3e0a380ee9f1b3a5c39d85989f17134428d4f8980b615fc78a4f8788d20f027c2c56b03dd3e0e74b81da8dc71b8c16d4f59809a3d6234bc57f00b6098421286969f0309d42c68e7e88c7118c30080ee891b01642464f7f86260e7a124c24900ff16b403f470987020e8202ac0551e66098c3844f7d852a0afa7bdc2330a853de6131882e846b14cc2e0407f80fe08d27bbc3850745399e2a78077006209040488e67077d3dd6268847e9ee71604503c5590b39241e19a81ae85bf0b7c0b348f589f611fa392c5a90e49154e2a983c0826704cc483812f140d04ce099813111e93c5e0fe8f1707a93dc609983d49edf152c39c466d86620bd205cc66d01713db62c085a09ed70dac1cb4f5d870a06f2347c29701dd19b6347866c9eaf1c1c1ea471b8e361bfa7a0c50f037d383623d8e0c9e3715741e54b5396a22d4c2714f1988260efa1dac08107693c36750854b006a1cec37e83c09dcb014c7ab4ebb8aea07ea750c54b0b311a5e34b8ea49cdb158c1e54e4f81260082713ce4b1d5938667268f5c8ecb143c0e1475b9c96166a3a9c5811d0d1d4627e836f035d1d3627e81aa8d2f1c3435f81fa800f1a5c003474b8afa3aea3a2c5911dc91ce62ba87388e6f151c3a247318aee3c622d8c64f0b611cbe1b18e268b4b1694727472980923d5a2dfc5e10b7d1c9e0268f1a8e4b0ec478642d780b60b5a248c3ab09211c8e02d8f408e43071475041a1832206820d9c193036506e60c981b883af07140eb41db838a076a0d1c191034506960c881a487870ea41e1471f85f238620ddc193037506de0c981b6836b064c0da41f9838e07e21eac3ab07a907ee0e381fa8df30fec73640e18df20382356c6f90d591a8637c86a08d231cc4348471d8e621cba388c7310e391bb639887108d0b1bb4342470b8e521c2a03dc74b00f51c3e3a5870e8dbb1d4436e46878eb61a1a337c75b0cdd1ba63b286e88dc31d94370471b8e9a1c6a332c7530cc9149e39b8526898b1c9c26246eb8e461312374c71f09891a4639284c48d0f1c84262432f8dd60cba337c6e9065d038634880e080f71a1c03d40078cde001a336c66d000d199633280069e2715847894f438afe016c21383d28da7065c3694f3380aa3d0a78fc05b1e3d3bd61f88f3285930ecc1644213839e084a769c1cd1de907662a881d89d4b016c76943b5876a3a9274fc50b1d3d19ae1d8866a9ed30e0c7204e9b87623a6a751c3b11d4503be0cd80ee8c0b1934302423583a208d2107c1cf041d103e1da840e8353065c0d441ab832e06aa0f9c1cd03e507c60e681f083db07340f641ef839a07ba1e4c3b107910a6e0e9829a83d707340f541bf833206fa0dec199037938561b28e1487970ec41e543c787620f1a740c0631d0139ae0338e6a9d330ec474c4f6784ea033a7b2c459092d09660a1802084ab095419a82589cdb00d47364f638b163a427b0c5630569388e1c38e228d7f1bb435f4f5f8992125a7aec5890c551ce60e382610bca1ce2740c1cf05d63a02106c1cf05ca16441064f2f839e3cba782c29d020139b61d4854b1e090e3e360838e891b0eac246475980ce39b223cc4790eb13d6e0e3826903f50f061d483c083fb071c0fe4f19838e3d0c1348f189ccb15847324e63839e398a7acc02702f601ba246c48d07a93c560e38f149cc70b8c7314f578aea3c6a7aac08109c53d4e0308e6e9ea3152c2b785e50b3101ce2fc856700e53cbe2c88f2e9e9f16443154f4d8b56138a7a5c5a90b811cfe342873f0b311d5639f86848e8b17ac2cc43dd8b0a0ecc03383dc8e831d543a0468d8ea61a322dfc2410a9e10642df46e78d720a2a34cc7650dce0cba340c6990e8a1a027a4c5851df53d1e1b682c69e37071c78d4f458ab2395a7a1c57708620f4a7a0c2cf1e3d3ce62fc862c890f073c73144838906132424343cd87620f32384c0b90d1e1c22369c4ff03551ae636986b8856b0ec479c42af856a) (ReplayFast.packedGroup 6 0xbcc036446d833a066c74e8acb007e2a2455e83ff1e1a1664236873d15ae0bcc2b4800102f22b2410a82b903d9413e04681a2a09b07fc18a8222a097158c2b0847ca09313ac7178656a08f13fc042807d09c60ce40d7504589da3faa0aec15702ba0082821c23104f94106274900aa07f0e24288815f0381187e29a85290c3d40f61c4814b037940ee288814d037d40e6288814d038140de1c4815b037940d62d5840e865b13d4644832ca06715a40f9427f8402087213dc27f067a09ea818c1110da540761b7901c88ab1154374502f822211fa816c55f03e540ae27e8e1aa0530e0c13c502788c203ba812c3831c79408e14282270b76023412250218a16292a80fc65b0749407608781a88da302d4136c26d0da210da466c0f11199406e1c18e3aa03313d432b50178576186a361c2270d854056100820906451b3e17180631cf506ee05a81ba8d5709b435586cea02713ec4f3501183fe09e2807c5890ba940360678de6883f089c1428244865b16f427a8658855313d420f4239865a08e4154500b88161082804c2091ddd3dfe1c08f7e9fdf1d8c7f746a78c1e1a9a803c311073d40160ef8297057d400e04d80950041400633386549fff185c16d4ff19c3a195a372c6ed08351a9e14982db86be3fc20ddc37d0a1204f431381bb05b61b943534ffd8ace0f2a7fdc05f04f93fd61b88ff49ff311740774ff78412030413b4ff589fa320a7f9c56503e13fc615586dd0eba1952744c7470ca1276e1b48f6a931b116424c48cd8c0e0b0a462c09d0351220e205843690eb017c01042d98c1a183c4f2425d84ba0b6220ec4f11cb108162878e10834b0e2c4c64083919a0da4102808309ca146427d84fd074a0e8c17b833d083a280446b8a1f15020a4c1af861701fe0aac36f86dd0cee1d740d28659011616cc12b441d810614641d284fb10e9020e4668369040a10e46418883118a276c28b8e89140229bc46b8a1f14f6246c1af82931cb20bf4307840b070a1d743af87650dba1c3c06980830556107407880ff09062a02744c193118a280453788d7143e29ec1af82931cb2102c28582fd0c1e1d5c3ae875f0dd21b7438784530556107407880ff08fe2a024edc8cd06d2081421c8f6b1eee0e8c1b98a6f14b2287c53d89db1236102c05a8e8913ce2a12744c50b027a0f4474481ba9fd703dc0d04fe98ab217046f7c5330b35231627a84f9118929c67038e589107220c1d2831712c9220e53788cd0872145c4418a81096a2962441c88314f52976163834304a5220e20584f506d2320c46b819106ca220c3038e150eae1d7c3b0870f0cee107452e847f08a6116437485071509297607881a09107102c27a88831d321074387875f0cae16cc12a8253012a0d0c1a4834b045e103c23c82c6910711f42418459022e220a522c45908f910761db841d0b66106a20ec3b71d3210740458254919b10e45228feb0a3223345374a4989e2183432a48cd86ce13d44668fed135a107c3af870f14f616f427a840b1bdd23367f48a49081626b44668a589493266c5388a5d0b7a0d8c5244fef8c1a38527f5cfeb14dd3fb608e83969fd73fac27d85c713ce08143178a85135a287c2de86271a713fae52283a510eb0c6443a4fe9872e043c43a4a4989ea183432c875f0e1e1084095840b077229227f3c3d11ba93dae1c183a2948b29145374dfd89fa3daa522ca7b135a28041b185bd09ea102c21c8a450c1e19643af870f1bdf37bc2104a7585261a62522c3630b7a13d421c84fd06d606bc04584210e1e1d7c307865893cf143428e498d81861d9245dc4fb0a39217618e83a48da31b4438c44098c9619cc3ae42058702081421c8dfd0a32145c42e839f066e0ce41b48a6f081226b427a85bd083e1bb445d44098812102c2718a49095612d453a845914e122ee210808b01a921766fe851912ba10e41898311073a279c42e84bd11762914524898d035e13d42de840b0116322420f46ed8dda1d827eec56903d9279e6418889117712f452284f513ce22ec755c35f1cb203dc3b08677034137f61d283131bfa147427d88749bfb14344414dd18b7a249a647c40f09c532263af870f0841320e04e81ae840b0e04102836919120e7a529c251149f08bc2e049c9890211f443fc0411cd921d64e48875096a21fa4e4c4bd149d254601f8fdc910722b443a84ab110522b625784bd14a5020e2fd825704aa020c11785690692103c755861a8bf7158430d853b0b8108164e480d314de323c28c8fe312ba171c4a88311044608941028e99059222b42e5856903e6186c01f85fb08fd25761c0830b1bf9254664183130316054c4a884ab12b9323e1d28c8986260c44641c85d097a25425f7c03f03d527261c08fe5074a0e7c28c85a3066a0d9c1b4836b1392034c7d18a6f1ca2171c456cbef135a023445d88ad0b7a183c63283f11ba12fbe64185bd131a25cc3078bef07e23222641cc830c8e323a6f7c08d11ad272672885c708721d9406a808b1f6629bc651891b13922802651c1ff04ed27260678fe7133627242de860f1b1237bc1318ca29fcf064c285840b09ea39643ab875f0dd21c3c229841d084211f42de898d07722682466c5bd09ea107c3af870f0842106c04683b911993f9618885a29fc713f472f4a5d9336297404688c8881b13f40d7432f80ca0f6a16ac5571f2d))) (q (ReplayFast.packedGroup 6 0x2f923dfc5611cca3d2c5f4479d8b523b2a3c9cbc91cca2f1239fc17500011b56172862c8d6307a4128468b82fe01ba2d8c19b033a3cf22a3c5590b35047e2ae8f3681e71ac403540119656004459d408f809605bc03540318aa217ac2b983ef1f1a0762008ca8f158200440188023066e0d2412b811f0daa013c04780f315da2e1412d827516da15fc0fd905f0d760f9c74b8ba703b2010c5aa40f3809e17ac2a383f30ae63ee2047c04f0756090401180770e7e16c45d3804300822d5458381c503b21abc35986b50cca1a2c179808f01e601aa2d8c3e70b611cfe2f5854707e615cc39f8fbe8dab008c7b18241177a17ac3c9867d0d761b54145825b0f3a01045818b8515d23b941698b6702de05e42c68e7f16320b8c5cb479d974210641ff89868f27151c270819b09ae133c26e819d0dfa3a5c0ec8b531d3a2e8420c83ff077d16fe2028fd51779047e08f85511f2e1ad417980110062008c0ce81991d261e4c7ef8fbf009e013457485bf16cd1e4e3c9858107e215447cb86b50e02008c5e28efb1742106430683c28e87160477d411f802200c408f855f1d59047e12083370692095c3c98b5d0e86160477d860f0c1a01144b6811f13211e4e2ad8eac8e87160420c8efb16991d062db89208db306740cc85bf84ea03422d8c4191ccd0046008825b006216c455685bf151119fe74b86d48b7f1784120828b0daa1d0474b85bf03b22a740218a908b630d2419f801104f209f412d8031004619fc82885b10aa23ad435986d7051617ac2f08bd515aa161c7d18bc1009e3f7c1f38efb175d19fe1a4833f002209e413e8031066e095c01f819d03363a7412d802303321d0c3ce85e10cfe1e4c120828b0daa1b643a082f30b7e01ac580816d02de05e458a8b950f730b8c784479395960f9c3c9467f8bc206740cd8e9d00da19f433f86fd0dae0a2c1208acb157a153c2a98ad71e1a2b4410b8f0a8f3b2b545d78241083224840f281ff042a25b44bc82fd17351d0e0ce819b1d3a013c3c987430e6e2f023c9c73715991d0e2f0824105161b543a085bf17421cde2c982c88b63008c27084d7099e13748288ac316b217842d8828b0daa1b643a082f30b7e2d340208af908da01ac027873688db066c0cc816d02f205bc5a58b0f05c60582008c46d00222c9239bc2c916a516c62b685930b0e2d445aa804f0a8e0fcc7dc42a38eaa01b2008c01108da2cf482885e103b21acc36b86b9033a06640688adc80230cdc1a48257006211b459e9051099e135c27084dd0b62008c5618a890aa23ad435785d90e6e004456282a1809a3c52008c5a70bc22b0c2a880231d6a3a5c39d86b505e61abc0e2800f00220cdc1a2874315a2161c10c8ac905422b2c1d487930e6a17dc2a1855b15ae0b0415189728f2715dc5668fa3157605fc16942a195922b0c19b834500822af415f82a112e91d0e2b784070b311cde19b834904ae06740cc906112391ae6131828a88db2cf40ce819b1d3a00c401f83370692095c2f086b90e6e2b2c5448abd0a9e1e4c562820f0ada161c2368ad08e6f090439b8419132d1cde1208a9d0e6e2d8c10785930b0e2e845d383f3123d1cde130891c8d73178401f819d03363a7401181e50f3a09043a18a9d16021cdc5b182610af2013414586b903f51cde0ce819b1d3a085410b8b95174e05e42b784070e6e1d5400047438482065c20c854f0b7e259c44e896d0e86098438083bf078603fc57d8a8d042e0ffc583479d8bc200fc0ce819b1d3a2b2c5448abd0a9e1e4c562821715a215bc236479384c215e402681fb0d761bf47e74031866e0d2412b819b067e067482b87b9039a075474e905b0fe600841d9879d006209043df8ad515962b34562827904c22a241f387d280630ecc1a48197067e2b4c5ef8bab177e00c413c8b6f04c21f540468792806315dc018821715522f441f3804f00da17943aa8ea08f3b2cec19b834904ae06740cd87b9039a00843f981d520ae0cfc3df82790f391ee682b83370692095c0cd833f033a2a5c82887c10f7209e40e7802116ae414c56a85e10f95414e1d8841916612d5e569905316ad1ee6828819b033a1ee4831879d17be2d5c1308b6f039e414c010479d8f7206740cc80d10336067482c81cf00420ec43ce50638f7206740cc8ad520c3098c0688abaa0a341848288ad2a0c308f41208b56a0b34164131825f16e1416627084d7099e1374570826115e12e160ce819901a12a5e19b834904ae2e145638b490486066c0ce87c1083241645bc47f3958e2e140cd819d039a3a740108b79076610645be87f307ce2a5a82dc19b033a416a82fc19d0332034412d8f9ea0bb3b1c036505b83de07342978020a0af066c0ce87c5004214dc82b47c58a7214fc2e947c386f20e4a3e0c19b033a1f043e180208f3b06643e287c30f3a02d45738419157541661d880210a620f2a82bc53d0ba5414e1d88bab0aae00c41d98bbf15520f9c82950559f1a1c82829c04f1fbd1efe29783b30762414c12087c308322d345d081ef042e2a745d383f30f7d414e0cd819715962b34561854f03de085410b8ac915122b4401583ff009e17ac2b985990e761cf437e82f3078201bc232816d02f2048c55e47b9833606743dc87b70041414611f8ac29e1b06740cd8e9d159615bc0e7846d00420ecc56683e50b322a2439e802b009e) (q (ReplayFast.packedGroup 6 0x2c4c03b8669026e02da2aac54d0fe615cc59d818f1fb617bc55d8e6f152d081e5de8b7d15fe1c845a8406b802201ac1108207008e1ae459d81d7123a01b433d8eb70aaa1c9449687f316ae3f6c2f28ad48e4b3bcc59d4555802208841038063008e1ae459d81d7123a01b433d8eb70cfa3a5c00b8b8316aa2b445768b1d05aa3f7c3c98491174e15545ea8bdb0e4a2f5a48ec011001222742038bbc80d71ae476681d70022002459d8199160e2d5c035889d15fe2ba4590891c913b0fcc1f38e6d174d01ae0eb86b9160e2d5c27084d71d9a004402384cf09ba01b433d8eb7124601ac44e892d16a5227600880470d7201b433e8e9716ae22742e882850e422f5244ececd0022011c0cc889d1fb608f45908aec925b2b7c7998b5892471ae4491892d136a08f4142889c96af2d5c5be8ae317062e1c2b78f1988623b0a583cecd167616a42eb85291cad075e00880671e56088419f8061069209dc023800916763c2c73681d716da2d1c5b08ac5160e2d8a0ebc011008e075c5c38bd516b22b545d78b0787fe3f6a0ebc6b91d9a00440238f3d0d7a0bcc0368f1904d2247479f81d707fe2c1a79fcb8307fe2de279ec5791e2a07ec79bc26915c53cae19f801100c20d240338277008e2cec7858e991e562e1c5bc8b6115c62e0c56383ff1f413cae7958f3715de2bb45708f6f15cd3cde786867b05e6176439e8f2f0e523eac5ea4f2f96da2dc47a88b629e573a6420383fd174d3c6657683ff15cd14965758b1b159e2dac786802500ee097c2924f0d9f7e2b02785c5a90b16175a77ac58d1d0d3b0654e8b609d1b00ec7464e9d86920cfc1068ffb1e5d3a362b2824f03dd14f60cd819d0a7a14fc0104e6784b6399a737c04f005601b4761867d0cf610bc21586fd1d6e3ec439f4e678bb207ea292c5250cf5168610d85a09ccb097c0b982cf05a63b1c0fc45db8bb63ad2731c349066e065c0ce80a1014a00ec1294e5d833606740e78067004137be2ab80371d823ad2292c1c70d1a17640fd81f9016e149409a866497cb10142ba8fc2905b097c4164b8580c22e122dfc3ed0b7d2f7e00480d08e371c6c1df46b380be0342151c6b305462e925c0cb81179e3c545b54bd189f20d9432b4bbf970210945be4bab9d3e2dbe702839296af2e0c1f98b7c8853207c214842717812d2e27c8656904310a456a481f89c2135c26784dd15d62bc42128ae89033066440c84e10692135c19f84cf09ba09f4410881f016a2b8c5758af120b210940338ae8913b22745684b2f9f8e0a2e33f828a9643236405a89228dcf09843738f14800f001c0804b0795a208f45aa41d783ae2b2a57fc4e109ae133c26e8acd047a2d4a569cb4704be2b7a55ac5a91e552a461a4833f1521075e11e8b4c81e703cc0eb4ab18e061a140364aad804a01b2552c67d00d92a860bf8afe8313054c0c447dd80da3b1c78a45b1804a16c45b58b63168e0b5472e8f188b630094026806d0cfa19ec74b85d91e2a2d6416a8bae80d7035440f401180d62cdc0088349066e15643ee82510b3616c40f085a2953b2b145b88b670f262b82548c27917092a2e012802b15952a2659883e7166526d65ac8b5112cf15dc76148a58ab237bc2e247dd8b8e00422cfc5870b3d1ae601480251585127e02787051de901ae008834903360cdc0ce849f00d61ae474e825112cd1ae67b186b907fe0fcc54d46b995420f9454e46b38d660ffc2028ba48d672a941fb8a9c80d7127c203806b093e2cac5448aad1522179411e8fc70d661b5c35c8a8b0fb20fbc550406b893e066c0ce8e9d00d60fec54e406b833a066c74e81cd16560ffc1f98acb175e2e842f283b3004201ac3ecc349067e06740cc80d11d1a0b22035c03f160200945d78349032e0cfc13e8ae700ee012413187dd126222943ec81e5136a03d407b86690cfa01aa554cf511e662b9a54dcf6317412a5e56589678ac6395a490cba10fe62d3248fc68500010a8e1518ea0913b2b0c56687f3809e3f123e5c06d009e2cca3e0c05b0e711e4e03b805588620152367c5891d0d127e24f80110692066c19b819d0c92190c31e86cf1d3a09442e346cf899e13745ca8bb30d9e2eda24fc011076e1924321863d093e133c26e8a9b15622ad4367c5611cca17e480b847e893f0044595863d0c86192401587c1093e1bec37e8eb70e763d443c987d30d9e1f2c027873f095e01ba3e5c7cb17891f563ea858d0b122dd23eacbe90b222dc2367c6cf0b16163c5f447d3809a01b23c9cb2b002219243e0849f0dfa1cec7a8863d0c860edc26784dd0ada15cc2ba879308fa1b3c3e5c4d709ba2f245b385f90e891e4e00886cf0f251f06015863d0c86152c33e82f30dfa1cf41e08f5109461f2c2b687c08f970bcc39e8f510056152c33e86fd078211943e9867b1d6e1cfc3e587928fa72fa47328be48f97162c179873d1ea219f437e87c18a961f0239fc04f07a91b3e26b84dd033a39bc3678b7509362fa456c8fd91f7e2bca367c3df1d0e1cfc58f449f8056152c1db86f90782127c2328b2f000201b40b686cf009a065c5b98f3f15f51b3e036804f000205d40b6819b033a073c3e982150d9e2c0c02287ca8d9f065c0cc86ce8fa7065c0cc800100da05b40ba804f0fa61b3e367812505762c823e9cb031cc62bd23e5c3b300411f060158f23078211943dfc7bf1d0e) (ReplayFast.packedGroup 6 0x93c063cf61169902a606380a90cfa1f2a054c08b167613840cb84d7099e13740ce86fd1d2e033459880a7046e093c39080a916a503367b08b3a818f2cec2d480cd0076002411b809b018e3a5c3908b24818f2a940ce8199009e01340248b6715d209d406340cd807600e401e808b0332033433e806d0002013c026804b02da2e845818b5116ce2c642a5823b0f722e5a066cb3b1d2e03345808b4d0a9a076c2e282a50ac22eca066c6fd167602a45818553178a15842e240a9831e013c2b9806d1d8619ec1798eb70e7a10c41ea407396762df4027807300da19f474b85c7167608dc1278721169101ce0cb819d03ad0156035819b032e066403981cf019a01542138bc10ade17942158f510a961cec39e86fd05e60f04036800108ca011c025816d163205841718b9702f202a4581442b9676066c0ce8ba1076200f4010842b008e3f0a213cb3b032e067402785731d8601b433e867b05e61bf474b8eb70e7a0f54217848d084e1c84247c237014d10c628385730a963e6c21883be891b141c2b9808b031e00f401d8baf16b2152c7d38f9b0863102c7d8442f9676179421884251ea21fcc217803d00762482217c197033a0b5c05080a701a6093c66f4055839e2cec0cd8197033a008c001802b0052109c2f2842b00aa0b5c02f80210762081c490442b89c2065c26b84cf09ba06741038b52884f065c0ce820716b10b5e0cb819d040e2b7a066c07300d62cec0cb819d16fa2e1c2b980cd16ae075e01182d6819b2df40e7805f019a3b0c5df813981a60322066c19b033a008c015802107622de2039c06b16760d240cb833f033a09e4039804d0aea04e45be8b870e622b8c0eb80cd1d860b5e0148b49040f093c05340cd83322efc06980cc83af0134004802320bd04e6039806b167a01340cb819d0bca3c5437386bd046e0bcc0368023014d01ce0358b3b032e06745b08b6716e217943f98b47049e00ec053406b96760044004804703ae01ac02f82d7123a01cc5b08ac5004a01b4179873d1cda3cba039c01100d6017c16b8b3b03ae2474213805d008e15d409c8a8b004a009c5638acd157e081c56a8abd0f823b242a48ac900e62b5a09cc5750022011c0048b3b00da19ec17985d90e7a3aec09c826116fa3b0c2e88e6d1d422de209cc011008e15d4036867b0bb207f475b867d06920cfc02f827900ba02ac0048b3b031e06645e08b1f07563b0c1ea8507091e04e406680dd087239b433a8bae884f00440238b8315a22db45ea80250fb90b5e0eb8b3b123a01ac59d85a90022017402f81d7008e0b5c2138acd16ce2c64012806d0cf6176475d868304b6403c5e444278022011c0eb806b00be017459d85a9084e0b5c004842b0d9e081a215c573015600940368ec30cfa19ec2ec8eb708562c447628eba885715cc1ea8507075610e459d85a90b9a063c248848f08563aec78f825b0272403c33a8e6d176d10ae2e68b3b0faa3a1a16bcbbd15a22db458e80250afe0b5c0368bdb0cf6399c8074427967616a4008806b00ba017c0eb842b085e109c5de8b6d163a0b5c8078bda884f075c035842b0022017402384270d7a0bcc385806d004a2b3455f85730919109e0eb806b085610bc59d85a90022017402f8ef3201e109c5b38b190d062f22213c01100d6017402f80470012109a217c01100be011c12d80c1085e2ef45b3849f1d7510be0088047085e2b445b680250afe3e7a217c011008e10bc24f8ebb16c217bc420449f8022011c35e82f300da0094560442f959e2dac012905d1d7510ae2df8bcd07e62eea213cb3b040e0094213889d16da2c7416b8bda884f0fcc036867b1d6e109c5888b1b0e962c8a213c56d0919081e5688abf158a2b641f982d680d7075c0358207177a2ba45be8acd167610ac7df867b0bb23b945b3801100123bd45668ae91782109c215c3ff1d322e82213cb3b1f7e0bcc39e8f511cda2e82103cb3b00d6075c00880470012081c1f98573093e109c012806d1d8619f433d82f30dfa3adc39e842f15c610ac5778e6d155110ae0318adb0b9a10aa217c01100c62cec218842b1dea2c7a215c573008e0f542448491085607d43ea8009167639b47438bae885707d43ea8b3b0aca002400c834509ba152c1e08465085e10ac10a81f105721914302879d17d1191670c8e9c885f1f5459d86450f7d10ae7438b9a884f15cc1f98b3b031e2aec786867d0cf61bf475b83d307aa10ac21784271cda2a2c7db8aca893f00440048b3b093e39b4545449f867e0d2413b801107e6011c59d84e109ae133c26e806d0cf617643928ae315c23c54578849f15e61624779472587e60044023806d0cf63adc2ec833f069209dc59d8f330e4a2e1c2d4900f093e2e3a392c3f31dca033c54e42078022011c0048b3b17062b445768025113a01b433d85d9040e2c740318b6d0aab15fc393420797062bb4568801103ae04b40348b3b001222743c98bd50b1a04de7438b3a80d7075c008804716760d2419f81991d9a1ae448e806d0cfa19ec74b8eb7040e0eac035825b04ee082413e8063040215545c18b5515a22bb458e81c51fbe08f403b86690a46236409b83d48aab0eac00880470d7201b433d868d1d6e3b342b983d50aaa2b7c5618b0f00ee02dc09b813d0f5e19922aac011008e01b433d8eb70ae60f541d5868d0cfa07142aa8ae3158e)))) (q (q (ReplayFast.packedGroup 6 0x1cc72e834904ee2cac0ce819b027200840e6853d0032015459d8f3b0b0a175c01241db832e06740648b468273006402a8b3b1e760ecc0398e5d16560d240cb833f033a011c03082770272081c01241398b0a3bca012c137004a2e945c0802b20b904de0cb819d16b22ebc064c48f1bdd00960cb819d0bce123c3738b471bde2d8a00cc0c7165601cc59d80550ab20d2419f8011003203240128e5d00c20f2c09b827701ae3b347a290590b6220bc4108aba804b01cc59580c7002203240238b3b00aa2b34012806d0cf6176409c818f80be2d9c78a8753178104e61a4833f15d2035c0fa8bc1085209f47bc413780e62cac06380110192011c00c8b3b00aa15641a4833f1cba019403083cb04ee035c545806d0cfa076c09b8ac5157e2aec7328ac8826f0d1419f82ed033204dc5b18b1115c20ea420980770ede206c1338836826f063c09b8b1502722b6a0edc0111676086c7b98818831f2e545728139882620b209bc33f068a0bdc1678e6505da2b9c20988368193011c00c8bbb1cba01940308524818f01cc02a819b032e03240128027018e1ae455e8faf159204e409482bd026d04e602a80c7019200940138abd15161ae47d78ac908f604de3238ad6818f2cec06480290056031c59d8073032e067410340cd805200ac0cb819d1cda2a2c1038b4c8193013c0398b3b032e06740ed8137019239b476e80d3014e08dc127806d0cf63adc4968def15ce3ccc5d740c9826e076c02783cf165601cc02a8b3b027208ec066806d0cf63adc064881f08523ccc5e740c9809e01b40cb819d091e0322066cb3b0476073c045819b033a017c01083b1019a013c036867b1d6e19f437e818f179e2e9466f85771f4e155c76183d5081610b47d8423b842e3a3209cc04f00da19ec2ec8138826f01542c0813683eb16042d48349067e3acc7b985810b523ac400841db967601543a9804f00da19ec2ec8b2b0ab2076c79483cf1d8241647f041db809e01b433d85d90022017c09ccb3d1e2a2c9a039c0731655032633e867b1d2e3adc1e985230aee3ad45ac4073967601540648072819b2cf421289668193161c2a34073819201cc59d80550ea60024008803d16c62d9c1f3802316e22a442bb8f1915c103260398b3b00aa0324066875303ea008c0048a9102722ba4575869715dd04e602681f500da19ec2ec8eb71e2a2e047a18bc0819b00240088559019903260048011007a156406480cd8a8e14cc2e2809b08a1032606483e707f22eea064cba107da2e92054c5571f2902962c2854680e70024749805580aa101c59b406b839a00ec0104055966e01ac59d8055076601cc052805500d62cec05480cd019204e406683b3079e397401e8a9a819301ac02a80a90766032472e803d007200ec5bc8baf0bca0a92064c06b00aa029405480cd16763d845bc8b63019201340368b7920b2076a066cb3b0116063c0cb819d0012011c0338061014e093c7368b4d00da2d8c1328ae6815301540358b3b0692065c19f819d076e03340548009008e018413b8f0b014e08dc127806d1bde2d2456981da81530334052805500d62cec054813982722dac026823a82730d2419f8f0b027209da11dc57516760d2419f8f0b20be09da054c0cd0a960edc0528055076601ac1a4833f04f202a45b08b87009a08ec01d82210fb23cdc495423b8336065c0ce8021014e073411b8def169102a606490590152012403681db8cf60bcc2ec873d1d763cba054cae10152013439c40c98156032405480d30ade17945b5804d0545033603580550766397401d80390b26152c59d8427019a2bf47a88e8716150336066867d0dfa1be2066c17b000102a627084d7099e13745788139179d029602a806b019a02a4004803d007200ec16b8b2b0bde029436c82a50a96109c7a88ea116b22c2c2b8823b17d22e6c1728eeb04b61be437f87030dae1a14338828d0002076c1c6816d1d29109e00481990e761cf437e8e9705e60f040368001009605b42138af50f722a82213c42f08d90a960cc8b4d160215345d7856f0b321cec39e8e9705e63aa4000808f172a05b43dc8b14814b17bc01e803b00720ecc59d80a5169a2c04573854d009201b433e82f31d2e1cf40ed8599054a15c42b78bb3176e109c5d740a58bde00ec01c843907662cec0cb843101b6029411b848d0cfa0bcc74b873d0e423d447508af90ae2154c215448d80da012456e443183321c0c37e86850e7601b40008ea10092012c0b6857115b62bcc1758f08885f03ec0ed442b96b22d7c5ae84278b5217e42b08eca85af01ac0548039019a0b5c0368001009a05ec57d42d780d602a401d8039007a003c066805501160bcc39e82d708560134213442b85e61cf433e86fd07662cec5b08b631e5e2bec2f785a90b16154c7508b730ae215845ba85f90a85109e2a6867d1d2e076c390835b05e61cf433d85d9031e3f5c5f28ebb0bc6089c13286cc85af2d345a48b470a9617bc2ba8598815301541d98e5d019a01ac0cb819d014e08dc05487210d6a0bcc03681d7809a2c9a054cb3b033a065c053824f076639745a48b47009a01b433d85d90e5202a475d40cd80aa0ecc0358b3b00e7008c0158029004e39747b0807281530b5c12d8b8480e72d3458085651d1a093c0f982b7044501560358b3b00aa01cc0548023005600a40cb819d014e) (q (ReplayFast.packedGroup 6 0x1a2a156c2b305592c4602e805f05d92c3e74c82b909052c2e131825f19d920fe25984b9107d1fce0e681d30fe523361ac88cd0edd1fce2a085310fe5063e0c783591c5d2c1e28283790d47145435181b8944712e42598a2296071324077432d8b7a0d8c1964aff802a002409446c1867e1b044904afb86f2246257cc257007e3fca57ac31307492b7e1b2869d1c0e04e45a5808b15bd0b761a782dd04ed0b7e0638ec705bd2bce2b4861a95d3183c574446d89fe11b2578c4ff035d2bbe188831705352bb604f810d03510c86173832085d30ba4576421f8b36087a576c0e90c01079618d81e504391806300829a88b7051422d4aeb9c3a3ae2342c5110d092ba630689f694d716e45354ae784d2355a38fc12d0e3d2b9661483ef184917fe2c785fe95c70df450e466f844e0d6c3374ae186d63dda535c60f0ca519661af86589353392c7a54605935216dc30249a994d626a2564c35d1591097612e86988acb09442d485650b812b7e2d9825494eb0dec53a45fd8bfa186a56ecaa10de12b6e301846105352b660ff83871ca92b5e00d800d01410b6e30b84f101f60b6a0a0c65b13b504fe1c09006800b0504002813e95ab0d7c27044f389e6392420e4ad3860621042174acd959a2762568c3851c7918461c283690745182627c8eaa8a4f18243088526959f16142a14acd8f7e2a1a565c1db0686099a564ce430de22b1e1828392958b0be450e445b8532099a195c45d08b60a6a137c31107490826104827683e3157c0f8426b84de0cac1354ac38d421d8c72c4ac18ab6167429a861a957f157c12a44f386ba13cc07f81a0957b13e407f8ffe95771bc4554c37507252a861b284f90d3a381c5504aa58a52186a550c1391c8e195a54ec25704a600ee01d8f929537007400780a0952f00ec01c82be949b28743138a8290fb002409140a380260024051472983ca1ca2439c873097a12dc526487390fa12d44394a9186ce3b52535c5bd14d52a2e2dc8244951307440e78278936b15942e149678c9e3c9a0d9c66f036524b629985c282b7056c0aa8020925708440318276924711640b3421184fa09dc2c6821092430d541ca424586c6091477c86588baf089c2eb491d8aca395a46cc05d02c1233670e8394913b387470a47cb81f21f2a2ebc5d10bad21d61c28e3a90831b041c9482f89e620ba41bc4f306ae20be07c81a0905b053c804482186ca387a40fc3e518850bb614a82ec8e4b0d9427c87249037070402e81c2903333a464b826919f11fce30c82c08fbb191c32a45478b06151a3eac5830c591f2e1b28e1f0d423fba3dfc5d114f11ee61c18dfe8f5f13d420a86568f270dd417f83928edf0d6432a474b8cbe3422398c0cf19f11ca608982be8e4f00f423f45f58b2e17d20d9c6a5036517e60e985f88e4b195c72481388e17193c117834e84b3052412c470382863fe237fce05036d1be622c8efc8db3066c14b8e208daf13e41b281a11c923852367c10902320082366c61905891ae636083948d570de41848b6f02611a2e70281b88d0b05740e0468386860cd41a485c48ceb0d0c19a82c08ce304140104645838238ac0b341ef807e07ba302c5b9132917e614b80208baf3a7c1bf86aa8b7f09e42df827c8b8b38e47bd834e8b7f017c108456d86da15b22d8cb6f1d4d167e28581b88ae307a412a456d84a60ab6156834e854713fc151455386f206e229ec12f0365149637b83948a4704b40c3442586de1092270c5b72031135e115825281cb0f94072449f809a3992248c197208d123e1ac9048891b0134345423986b608e223dc5731f3511b622c902e886310f4820408f804e023a217c35d1fd50b7e2038f58806b00d47c3419581d20b7a070c19501c108a60e48228867f0d8419f413986ca04e2216c05b1fc110ae1fe8f22885300d42a9442786e2320a212c4ff1fd9016602c849087ab0e143b243d38c7a366a158c36b035904de2b2813681930ac406443b780863e121c7c0431da50d161c29038867f13dc82742d789ee0e3c82742d58a1e1472167c4f707261b0482742a59d323d8412842a3872e06bc03e8e74851b0d9427c869d1c0e06844668e1484cf07fc7774265813a407211dc33d0662094a103c36f0359001e03b802d000d04c62848131036d07d61438eb883b70e1c65141d7881613bc26241a784f209f403e8874831f0d64524413989f2068a09bc03b049e07ca072c02b0a9615cc072806f0cfa19ec37e8eb70782128c39f40e58ae600ac2a584b7095e3d5c1e040cd84260702038c039034e01c479240c981ca3f32063c04d1d7501ce01b8557078101ae0cd819d00d501562b08f10803300645474047863a0872012c0370aae3ad200ccb3b00e600640128e6d1511009659d80a500a9006659d80550ab23cc459d805500e600640668e6d018e2cac5d080250022011c036867b0bb2063c26b80c7099e138426e8b3b00aa01cc00c8e6d174200945668b2b019a0044023806d0cfa3a5c16a8b530cf617642ac81f517823cf42cf8b66804b2cec0cb819d1dba034c0538ae9049e01240128b508033031c00c8b32804b065c0ce80c880330064595807300aa2cec1d98e5d1e7604e401281d716620ecc72e819d033600840e681db005601b433d85d91e2a3f5409b41db83b62d8a012c3b300e63974012804d00922b82012c33f0766) (ReplayFast.packedGroup 6 0x104463b4b9787ca31825c8c019165617ac59b4b3b9a1a2cec6934b8f80b2094a5c6c05906960ce41294131826238143e14b7f9a1a346c1f28d2496fb13b41ab8b7c96f713ac1ac8b7c88670f442194b77887a1452538ca710e592da621f840b19110976149825c969310fc8054b299c3a1f0a384c30b0e1104ae27085b70ebe1c3c0954b1786b24002333c35f0cce10723c9c3590f252c263968e0708392bce2868496959f0a4c55e4ab98a1a1262559cd751a8a090c63f4a9f87063af249ac4fd0a391fee13a80ca8a5f0e2c81c41dd806e07721d9c38b03850ec63fd83b3076214bc49a894f9a16343c1f98c04926b1fec297893512730f9c1f28c0a926b1fec29783b30a6f34741ff8c068a5f14dc297859a903f0ffc40f492d96920cfa48fc28708451b9627c86e517a1225e1b383a2882b105468848938c0e03c436b485b81161c922d4c5a90b5a09f23e9c52912591d5607d80f7112d1d1649c889301f2216a0b9c04b02e51cfe2ec8eb71ee207f2386c54d0b3105ce014817300dd11ae1b58f6a88d311a46568467196111a623584691a291b9e23f8ffd090119fe2a8867e8dab1b5469283ef1a351b5620083e91a3918fe27d851a88f7153423d463b8a2e113a31bc9610b2e253a31ac3651c5e2f42245cbc309162faa2ffcb7f09162e422f7c5130cb5152602686e68a8715d42f7875489bf01347cf43cf9d062da21e0c48b16ed0e86027802702f201ba1c7c64d0b221b521a3c94b0c2e24d20f3c00d00120b8c0b3405983ce01644a942d1807e3eb215eca4b0ba229620f3c1e71d322e3a0f3c2d1057a079c2038e9917510b4615e8a9f00b20d1c1db42bd87f62ce40f3c1cd0abe2b3a02cc1e71d062cd402c81e7042a2e5455c405987e2079c10b821500b22e6415e85690c8e2f6215ec1e7042e085402c8b99009e0f3c32684d509b60b445d482bd17b218ec3a28bdc857b00ac0f38217042a2e64327864d15e618640ef82bd08ca2c240bc806f0cfa1bf45b885c917a50b460f38217042a2e642a185910c822f7202cc64903ce01642a18591042a18f45ce405983ce08545cf80e502fe0fcc2b982d100b21cfa168c91f0e19016624481e707e6016458b863f0c9a1644175863480b3122432680591e9e2ee20f3cb2903ce0e84168864315650b465d282d083cf079c35e82f30d761bf41d082d11d322e942a4804d071e00ac1ff83c1096e2e5a1c7c64317690d362a583ff1e59079e02683a105a21f4c1ff83f3174a0e3c0f3834d16f62e8c78a8b9a869b0ec42ba804d03fa0b2c32681cd171a3c541a68b691c8a2f1c31b8bca869b193c26f834d09aa13345f38bc30bfe18dc5f54b8d8c9e137c1a684d5099a2dfc5c685ff1d7d0e3e5d3838f16f52e9e78a838f17462e6e5b48bb0871f0e3c1a3c04306960ce41a347d385a219345cd83a11d322cb42a4804d1e2a15d40fe82cb018e096c5d38637175e00ac3e9867d0dfa18347964baf8c9a2ee47228bb0974f033c5f34ba58c9a2e6a3aac5990eaa1f4a5cdc2b915e52da6327834b0682162c553cfd51d651b9e2f086e687430b4410d8b38868f3ed4736825685a3088c1688b9f06820d1c54c85830b020bbc553833906822e541d08a09060228a2553c34706820bbc0e6855f159e0fc45b48bca9533157c2cd42d197362e7c553855f0b362a5454c834b06820d1c2c1858105de2adc13c82d1155d1bae2bf805b0c9a18ac375862c959f193c32683b3159d2e862c48aae973f2e545cf4b9b8b2a088a5cbc3ff1f812da61a5834104f22dfc5b48bc305a30b4413089ba972b0ce41a0839f0cb92e3e5c78a9f07e22e8a5c7c3e307fa2a8a3eac64d0fa92e1e1f78b348e37163c164456b8a5218aa2a1c64f0c9a07341d8856b0a8518fe31f8bb88a93152c2a48bb4889b10442a7871b089919fe11f8eb4851f08fc012867f051d2e162b38b62819b0b8c06648458b7216f44224b8386d606a25c0c5810b1a08825bec3790a0a0e9a2ebc0b50bad2de628284eb0d452dd61808aa896e7143c1c281c096e300ac2a783c083bb155c0ee403b857200ea5b6c02900d92dae2bf8ece8aef15dc39a46b98d7237e2578cc2307c63092531c36b15e126864d085bd14c52d9e286898c83bb07741e1487d802a21f2342c3850d092d8e27d8e0896c3412c2e0864f1e992d7e1b48f7e92430d6414485b91fe224821c8c28907212d7617c839096b316141ec4ac786a62b1a072c04f01c91f667ea87d888b70c5422d4703820e1c0a16ac4fb05a92d5e1ae904495130d2400c85b3066e095a03dc05b00f5069e54481a685af0d8416b4b4d86ae2d325aac37706ea26ea5a9c36103452d460098009014d2d3642081a2852f041414b4b4b8a0a140448b4b499c920aa2098c37902611d3e1bc874e968f3a0424b44d989b2132c2404b3d821e063259dc41918e92c8e0e68b22966311740b542cf86c20b3a593c35703452c8e0e882529643211c2238842852f118414b48b7897222da58fc15305d92c7611f823d19192c6e74c83c70cd6159c16246cf87020e0c73545f9895212cc53e42c386de17e416182c1039a1b3a58cc3590f852c4e0e68b128cf3141433c81b4944b12e45124297852e3e3a58ac37907292c3e74c8b14856f0adc5874b1588fe0af423e4671807219c2589c1cf043929761b68a5c8d170bdc1c942b386f2))) (q (ReplayFast.packedGroup 6 0x74c0e682bf8582224c15f47c986da1f32121c7990f92090a192c1d3039a0c923e4c5410a7218ac3ba81cf03a6073417b8309060a0bbc3c487c90fc91dd61ab87750fb61bc43e183930f4a0ddc0d287de8fb713e40e6869d1c0e208470a8e5901e2181c3f282c5061a1ed2121c5410a7218ac3cc835703a6073440587eb0fb613e41ba862717522d3431a87ad0de2181c307869d0fca208407882c706da1f341218ce48fb70c043f547d18cba0b523e4c33106491ef627587bb86b20c145948e58883b2d9463b8b5b171231ba16dc41d06520b6a3dbc29305b51ec6275876e8f5b22741c947a186ae1fea3cbc35707261bc434e8789106e201a06bc50509da0e4c5a686ef0dea022c701871d03721454055843901ad1e561bc83750f411e46410878581e22d8a3bdc1cf03a20e2c3bd477d8efa2d5c3c847778f2a1ddc3c247958f2a1e5c3f141b383661edc3e882890fb506ce0d987bd050e1f220d9c283050a1fb2023c1b3008d0c9615f81170fe506ce3da8317162504be2dc8e88808f0c941c287a5025e011c3da412f864a0e0c3ef87cd044e1f941ad83810fd60a4c0c983730f1204bc3d687b1015606ca3d8c3830fbe0e043f58789025e007c00b838502c2073c660825f19251eb61c087eb0f1204bc00f8017070a058466147a98b9a2b9c131826119391e3630787e4864b0a04192878d0f620e941b583670f5a2db42988541039a186c3d48d93047e353a3d6c531001e007c2a081cd008e3b6430d87ad170e33fc11f8ce68f5b07346c98d4f0f5a32ea3d8c78d07451eb611f8b6e8f1b0c940e881d30f1a0d3c3c6839f039a065c298800f003e15045928b2b047e1ea46ff80471db22e1c30d8b6f19611e3e3078b4e8f1b0e743bfcb130f691dee0618276864b006471c836b06ce073c007801f039a0c943dd87a90f1e08740238ed90f1a1dea192c36b06ce14c40e7800f003e15040e6877f043a0e7476c861b064a1eb43924325839a0c923d6c53f0a6207342e18b648f1b14fc29880f70b8632ba3bfc36b06ce1e343d684f90efe1a843b1860f0cb11dfe19f87b0808f073c0e680468eef1dfc07f87768f2f03dc3cb4bb785f22aea5d8c53f0a622eb61b88ba38b822c8a55dcadf15752e8629c80171d212e561bc87a4883b107470e8ba28f2b03e407d8794971f0d745694b89847e31c25c3c60f0f752dbe3dd877b01ee1e3a5b6c60f0f591886282850b14f10c96310879485670acc1924b6596b6338411e8cf696b7090c1208cd8969f18343f14883887e220a422c1e1043920a62c28f52904b211441285b710511e7613e879d04ed0286009800901412d165b781b6965b004c0048b2c96870ddc14186c096730e2c06181bc966b0a0c75c4b2d8a1e096405f81be96230dac27e840d072e2dcc55183d4956f0d647f88394955f03c434e88209557380c6fb4aa7861221061ac81308cab1a7470388211c521952417ce031d3d1fee420882e8bb700a402685db03f9091e123824d069d017e02f87fa954701f401c83b0952f070c0d7c331035d292603083da800f208400381388f270d645248e1d0f252a562868f648c67034c3194a938b560206040840e87630ec4705468587621a12161c3b1058519c61d8867082b70ec40ad4259876209622e2c3b10b891a0e1d8868285470ec415141a78762069a3cec3b10f3905761d8815c93df0ec4739498b876239d24b9c3b11fa524c61d890028fab0ec476d457787623b2a010c3b100410eae1d585768f973a44299840e8f831f0460383e318091f061fe83f11a151c36386896d0b6e25ca386c5bd0b7227ba140cb4505022e52375c21d0b450f3e45e89e909e629421c7c7cb14a10a061c7828116710e3e1408059071e0f3c110840712a50f3e3758281165a0e3c1e7834b068209e402c8a9504422abc2f2826112611bae5c38b2d071e18f402c8a9515262adc551854d0dd61f045d0438f871e18f45a1464f8cde1bc2326ce7b061a18722b9c5730e190ce602c834b067209447b08b8e899b08dc2e343c18bd6153c01b823f20a90a0614082190b450a065a280590c9e0d2c19c8341099a136c1e085850faa3e8c77d865d0b46166c707847d05020c5c2ac8253165a262c54b83fd00b22d945a78bb10c9a2eb24c5c059152a2a4c557864d15551f562c28aa68c9b08fc13085e112d1122e1308579009a3e745b643c18c9e3b5c3268b3509aa0d2c32787d509160d0413c84db092e2cfc1e085fe891701641a5833904a6136c26a849717122abc2458b1107e2262a2ffca7713aa174454243c18bfe0f444e5826107812cfe15e89c2962301645ad823f17c11f562ac85c08c9b135426d87d51dc619342c1862a952f172c16c8b3e84af0ec412b825300fa3a2a133c22b03b60e1c1a78267003201742d9806b04a508261d8838704560a5471186d9033a2a2454b8021162208225dac343066a0afa597c23d165d2ece1d880991c9d1d566628c0302de32aa3a2c7550e8901ae1d8806b00212ebe0068f0697530d5c5ba4ba7818640f25d2c0c3071639c25d1c35306060e4a5cfc51107652066055881896172e441a74ae799422b9c6c74819961620625cec09d04a12b8632d8ae097370dac7bf4b99848608f46bf4b8f86962e3a1f5c3eb080a30d2384c3670e112e5e6208b97189d2b461b48ad08767030c1d944138826) (q (ReplayFast.packedGroup 6 0x33f410b8ce5015219f437e8e9700e619fc0128fa508ca34e411b8f131a8102a60198d17182600ac7de81fa80bf00cc68b85a3182600ac10c8d07042e33940bc80a90d6a0bcc1698c9b080a0f9c1d040338066017c69980411e3502960528ce4811f33545518c9a80bf00cc70686431a81012e0528cf0806700cc67e40439d0633c2019c0f3011e326c0218d33196600cc037854d19e2304c08f8d390ac6017c39d8e971f8e1c8463c8237007a18cc72b8d29009634f202fcc1300de33c4699817f1a420fcc23d804f018e34a47ed85e518f234f403e80d300bd05fe037873719e1047e609806f19e234cc01985eb0cfe3a5c39d80c70e6e3482063c3f30ae5023e0478d391826010c6998e9919ca32cc019867f0d6a0bcc2038fbc811f3a64672806f19e2010c6998cb30066031c1318d3d0b1a096c2b18f6118f23f1c35a82f3079600241078e7f1826089404782e319a9031e6098049023e34e47b08c79165e3f6c06385e507e6002469e8f631a41047e2f580cb8cfe08fc14540c7965e17ac7368d38808732cc0658c9b19fa031c6908c13004e0f74678806f19ca010c7498fbb00ca119466a816f01be127c0478d070cfa086c34a8f0503e1031e67e8cb31f6631e408f8cf11d32031c672411f80de03ca065c0cb01e73a6467240cb996602946788cfd1f663e8c63c8d21018f08f40198c13009e047c10c8d0702fe03ca052ccfd00df304c0638d330196345c014806f1a4202940fd40c78196345c2ab804d00de34842ba83ff0782031c39c8d3904b63c2c69e40cb809a01bc69080cb1a66122c78a8ee51a7a3f5464d448b80521aec74b8fc70cfe31e47b08d38880b3e8c69041fb9f46326a065c06f1e923482052c25f019619fc69c80c7014a34ca063c04d07fe031c2ec8404814b01bc0528d2081971ad417983fd1f7901be03783f1182501ee33f80251f4a34e411b8d410fa6383a037cc1300de15fc02d802900f631e401784df0aa2122c12d8d39156a34f203dc02900de3ecc68b855700f61abc33f8eb5099a34e203dc57f00b6176478a81fb1d8a34f2037c05b1a66153403d8c130052150c017806f1a5101ee69983f3182501be63c854d0afe016c5a08c13005210142ec8555018e326c12d80d300fa032c02e8cd50e7e01ec0374405805219ec036404b8bca15bc0e784051f721664025873d19aa0bcc551800102f632ca38cc3130c5d06be0df81bd098e06ba366c00d0012059a35cc19b12622a22341c3b90dc919161ab86ef0de2380c34e8df702e206822ebcb991901091e02c824687ef0fdc40f4539850a175a292c04d155913ce27d8a4485db0cf417644c180c21f6225fc81b0c890b761c382dc886f0d6c535402f805e3f7a156c05905590c9e18d872885db0d2c341426d86ee12fc260843704da1c641938524858320bc395419f8f9a087c0cf41d18f52329412f8d5c833f1f340e881cd033e2c8c12a8dfb06e21f9404586b90f31067e0cf87cd0fde16cc1608769050e1dc2160c1cd03a20b14160879906a20db43f282ed06ee0a1c27c84f315a614e43c342ed839a0744162815f0f321f5c5e884f30f561d843e786770efa0c54589419f833e0bb43f746b989f22b0c09c42ed8f9a087e1b482c0833f1f3410f86b9033e0bb429f8531039a2a6c2e082548d7314fc2988bad0f310bb60e881cd058a1e641768357039a1dec56f86f1172a0e4a176c2ed05ee2c4a176c3090ef1087e3e6821f0ef61ae45ca82ed05ee1dfa176c357039a0bb41c946b9839a074416287988a731ecc3f483150d71087e0e68bb10f320d5c10f82f715761d9c18a876a843f14e429881cf039a087c3b346b98a7214c40e781cd043e1eca279c357176d0c9618d832485db2b7c37842c586e22e72160c53f0a622e8a121c819192a32641308c9683a70d5c35c41b386ae13dc0d0415f83a6090c3cc878f09e61ddc0af8775039a1fac1ab837515520b143d6415f82be0c24180878082bf0e340e781cd05820cc4176815f03661f6a00fc531001e007c2a081cd02461b32279c1d304861e64298800f003e1504279878f0f8a1e623c7c7990486074c3c783750f21057e1ba8b9502be1faa3c8c2f70f321dd43f5478f85ee0d5c1c987ad0de2181c34e882101e22d8c3cb47858c0e1e123bbc1d304861e64298800f003e1504279c61b02422d8c3bb41d384861e6429c85410f2213cc18781d30c5a2e8454a41d384861e443cc84f3061e1e3c17b83570a62150430c879509f20e4c378869d034203c40e987c7125a1ffa3cac79904861e4427982f7061e063c3c7c37320721e52279c2f70a62150430d87a50f1e0d5c27987ad06e60de481c87a289e70d5c3d684f306e60de481c879e8f4b14345b18181174226323c8c5310a821f2430d82430f321e943c887ed0ff61b5c0788b630fc613cc3f247e3860a1f8a3fdc2430f9214c42a0861b001e1e3c3f9c4fb079629123f6c4f906ae07341c987ad0c6a2d34378824115be2e1a3c8c7910f4b0dcc1bc90390f491e4627c85310a82186c1ab8395119a1bc43c7869d0f211f7e05380dc8fb713e41ab8395058a23323e4c799064a0cc40e78243163e40e43ca87c88f8b0db416046cb844e17443658e248eef1e3c3bb86d683a7074c0e68f468367073c0e881b30f8a09e2162c6070de22abc16247c989f2204449087c90583) (ReplayFast.packedGroup 6 0x106e2db85b9132504ae1bc8916805f04ac01740078256001a20ac12b0a4d104e0958664880b04ac39a4017802e2cea1ffc17519ad0f767e4866b0e990e5e1b78396878313e421743bf86ea26e21dec50314ed0ec617f85b083bb183c30681dc80ab183c02a439789fa10341cb80390712073403e8764875f0e041888fd0875b142c2e880b51d3e1aa444142bf86da077c14a82be874f0a1c1bb83a680df0a1c037439380a202b4104c69d1c0e08221a6c37f088a02d45bc42598dde1d5c1c986470f610826095836509f220840d184e101be00b47cc404b83d63f7402541d78b2e110c2f9412b8256075c3f8835704b213b40c883af075a2004104834d04b1082637481398d361cac3ab81390f5e14520ebc3b103ae1e9c1a2820910190ec61d8825883af0964282812b09da06441d783ad06ca131434881d70d421d8439681a30a2a1ebc400425786ae04f42848b44825704ac40782570f350ede1a98b7484af095c1d8c4bb09721e0a12bc2570966202212bc2b10fe206b41a8811109d60ebc1d683b1032614141bc82570dd204b4377868b030d0ec60d68331076240e43d343b189522032151c1ad20620ccc198809901260a8a1d4c10f052e407408f81510309017e02f903b021a040c0e743418a22116427f8197037e070c54b80b106823d521d0c3711189017e0a690392076017c19d8331017e0e5c581811e87230aa41418aea869b140c401410988c2055c084868e864b060c179c145029e047a151c703039e031c0de41af835e073e05f80bb00410556136838909fe06f40e1815509a6047c0e7825e84db02fc81b425f814a1b4a12cc80f025704ac104c4ab0ff104ae406825f0fe214341d48801041213f47f1851b011610e440987f902560d7c3f384bd1c361e2a104c259100209b410482a284db200412c8773041308243cd4259900209b412c82a284db200413687728547020c78182a31009097e12f880085b7381c34e88210f0a3852169c50d1e1d0b3614084e285870f641ed852900120f2a15cc71b09310a8e25a87f684bf097c409428b8a56103a136c4490ed9097e1d483ad0b6e13d41ac84e10ebe1c3c20d825988920962104c3a9075a082212cc43f0fe901de317807684af064c1d783ad098a1ab40db421f823a2d8a10bc4fd0a35083e2db8bd0841316dc37241fb83f636e41f38dcc83f70ffc1f98daa83f30c1416d41f1850e2df20ebc3ad075e1a1a0e7c11f120e022200fcb1d0bad005e00b801e80e7016c1f1857b0e0e01ca0e6c50f01c207020e3c355072106ae14e860f0b9634120cfc14b207a060c05d80bf015103fe0cf81ab10a603fc43841ab81ee03ec45c419f9152219c07c89e482ff097c02981f8801f003c35c4173801e2cb20afc00f16210576007820882b7003c12b411f801e2eca079c00f0d090396007867081c3003c0ad40c7801e096205cc00f054502c6007815c8153003c4f740a5801e262a03dc00f12610086007802080af015c790405f835206ac19884c70381011e3318d8a801f1ed403d8047014a017c212800f061a1fbc3c487eb0f26201a052c5310a82186c3c6853f0a62073467d8ce3033e08fc11b85c91a6d023e27e8f00808f2ec4023407b80f6087c023407b8f3201ec0af87ee80f7073432f8cff19ce067c11e823f0e4901de313802a80df11142e880b504da2c1a00fc41318e500762db8634802f2cec2098414801f14c400780170a82007430c82c3003d017e1b7832480ab0c1458b404f89d62ada026c1e309ad012e1db8043807e120a019c487168d00be0288077017100ae0178d330066345c01583ff182500d67418222805700bc699802b0c92341a015c04d1a42010c0198d17005e34cc02a8d39005633941e08cfc8057013469080430066345c0178d330a9600d4609805f1a82012c37e85990e7a0bcc1a6846500560ae430f804e80ab017c6a0802f1a6600cc68b8c1300961bf41a6846500a9017e60980331a2e012c37e842a809f0b247de8c9a808700bc6998575008500d6609804b005e34cc0198d170dfa0d3423286431a82015401a8d38809b00bc69980331a2e0394609404b99fa1cec33e80331a2e304c015802f1a663d447de8d3d19363f540728d2080770a6481340358bd633f2017cc13005e33c40198d17006a341c01d83e71a4233f40378ce50abe168201dc0351a0e00bc678803b009633942af821b19fa0a847b68d3c807700bc67880a50d7a0bcc35d86fd005e33c401a8d070066345c7d7821b196610a46a0803b0a4a31e201ac02f19e200cc68b802b009a00d435e82f30919013601983fd1a2d00d60178cf1009a00cc68b802b156200d4690804f1f523352027c0351a4200bc67880331a2e00ac7d18cfd093e326a01ac02f19e201340198d1700561c140178cf11e3e0b34216825b0e46012c6728b6b1d4a00d469c8ab51a7a0a8467e4035809a00cc68b802b038e153c5b883bf006a19f424640358a0e33540e680331a2e0ea45a083bd006a32cc027803f0cd201d405883b11935013e22b80e103ad012e025802f8066345c60983fd00be32cc0198d170b46085c6728557182608646838cfd039e02a4690804f005e31e4047867d1d2e01ea047c0331a2e00ac7de8173011d01ee0198d170b46085c6728cfd182600ac10c807b1a0d02a60198d170b46304c01582191a0e))))) (q (q (q (ReplayFast.packedGroup 6 0x6da336c37909f22482057c0af00a208222e4c3330cd91006006800902d503ee20085c901f510061fa8401080630e2366cc0d02f632ba30ecca902ea2fe22dfc041079515c60058bde89c3026c2b84297928a13844b041c18d9a18720a7c22d09c505160a7814500f506fe2948e4b0b7d03be81d8297039d039606384c9098e07040df833b017e073c07280ee8e07116415c46ed96a2029c05487268d8702f482146ad86c2408a32ac2850d85193e3df89d887630dd41d8438989ee2e3a15cc2b9207509fe0548184835f02ec0cfc27f0305052618a819e811302740e781af02920222082c31b020904661b8842d013a06a406a810302f9041608c8105071117c604a809f0315050e59c80c30286052403d80d48b3f07fc22d8687062a030405e8845004104661158118891b142c05a848c838f0c140e341f5860a07d213fc1050226008208cc27f023114c618a8aca8a432b144ff44e1850e24ba16bc28905ad095e18082ce83970c0412b41c98392072c34c44558a0e115221dc6ed0ca110ce283840b087610ca20fc43f0a161ab21b2c4fb09010d0e56e8b1885f301ec12a42c786ca1952148c1df1c5a14844498bb4848f093c11040f781ee0f620aac37705f20a4c3278340823f0be412b411b805618e431e8d3081f736b41fe8c5081f30b2406d40f79492162c741827a803b221c43c801d111203dc07c8fe31bfa022c078836b0b6e13d4431836305521d7c362841f10ca0e0c76a82f710be0ebc6ff886b0d4e21a207cc863125a215207bc81510f222247fa80f70b6e2154432820f0ebe21ec3a4843f0ba217c42cb887681ef3fd47b482f704560e0c2db801906d221541b2820f0e4a1d7404586dd1cb6185c128886903aa091c307829081c315dc1a182c6800f037c003401d803a221c437887911120d6427087630dee247c43280e106f221640d2881481c313d449088151fea218a00ec01d110e21bc43c88551112083c49687570ec6218c40a8e030dee247c43281a510b20de442f86870156167c43d401d90f20074443886f10aa21ac444837509ee16dc40a8ab7034a0a1c432401d90f2216400e8855111221ec49685b7075a218c39288650456046a00ec86f10aa22242cc8531003902e605c88ab01f6230205cc0f701f227aa052c26d02aa02ec05c825f014a0ccc04c811f01c23fe237ec30b1ef90e6621e83988df3073c06a46e98c4e250203bc84d00ee20e2280c4a514e50ef628083bc8dcb111445f46458e5a1a3a08dc08b1c5a217a085c11b021605f605e80c1004105de1ab817d0c8a1f0c34d8177155505f66fc83570c8a05f43e146d1911a24b44704391872222d2365c44f01b51a4611586908d7b0dac5318ee7023d1ae604e861682730d9427481388d6f2574457467986f619e2122c08b0c1e089c1428244865b0234205843d0c1e0cb2356c285044e0dfc20585d10da11aa621e86a388962322348c36b013a0b1457c8b828bdf089c1428a8a8b4325744f845278b42149c2f7468b8a061c5c34545ef8bde1a4234acb5101a91a46289844f1a551a3e281868a81131f54044425786fa095a322c4ed0c891a2e2748b7687130db480241cd871207322ccc3790b311a1e11581da8d0b0c5c2e546179ed208ac1c18a8906d2185a33ec357157519e614286ca8ceb0d5c3d6467186f22d122b6cb8d0ad919a60b6874482bb0db40ae428f8bd60a3a293c447087a292a1b7c2ff06dd14462818910809f0ddc027422d845a08bc207439986fe0e62021c09b04aa3a640214491925a28c21c8c33f1309013e14185bd009d0dbe1ab8aa886830d5459a41098a2211640848491017e034c12f41c386b20e4208cc07b1c59042627f85110682026454b40b18a22042408c80990126073c05881be823314440848119035e02c40e781c282330dbc08c81a8867b16dc4d641c383860cf42938a9683470d940d142ad855a2a42319c0190c662a22332c585092d1586055812d0cf10a9674c82a504a507460e88ae6858f15841634649863a088a02ec05d1cf918ce2d98e628c3302a40c64617855a0942300c559157d05662968d008077056401d45f384462a6410e4097869e025c300849a82d305a45fc817d180508d629482348baf066c35b457794a60952290c1df0cea38b226dce6b1dd61272243c38306d2148454f84871c9a392c4b38576890f0e0c11582110a420054243409789b62b6c1a740898042025c04445c9880e0fec61b4399816a153a160c2c1073116c625c88428b5f116424b80651e1d168625d88788b330dd447c458d8972240a2bdcfbb04a90ae60a6851105723bfa2bacddb0bba37722b9c0a9090114de4a789390a6d15be02081848aab0de4563454f8a0a1a8a2a6c5af0a97021420745438e16103a29fc53f08d915062648f908a7f3ff437c42f5852a0bd2298c53110d60be4434453185fe0c0c4f041fb83f62e5a293c4cb011114967418fd51ca9137e00d8461191d09fe18d81df04fd131639986f7158d027e0a884c4812f025c04f44d3896612ec44044cd96121452262c1470041127e12882550ab2293a24cc5d110f50bee17d87b6813f027c010448d8ba2220a245c3872021121e726829a88f70a4c17e8abc86bb0d740d144578bf62a72217c9fd0c2e29f21dfc377077d10b61b88aec8857389477c872e885313ac28a8e610551) (q (ReplayFast.packedGroup 6 0x108c15882f48203022c0558b530d36380c08081b481bf13b428285150e5a1a7406f8b5301e2022c0c1856101a9035e0728324809f0a6c2e24001809e000441d404f8002035c02781110da6026429f84ca809f288c000c04f0002035c3de802d06b20de4259825912de380c6fb812d0699013e14e80018002141419f84e9009e00b441a855502961bd2081c1531c2d013e19f80d7009e0002037c1b90156036a027c50500de013c2148103021a014421c800582fa036a000c0d7067e0cb424480e502da00b40d182a90ec21d8c38e86f70d1e0edc1ae834d0b96243c30684b119a63044000868100090d760a988f6869b04440c241a385521d8438e81a2867f0cb406b833f005a039448687bd096627aa19fc11108da1b4c01e853e80df0de4037433d8d3e071a19dc37516b90cb619d80e501ae0444369832d005a0de4088806f0f7a27c2037c2a90b7a1d5c2478e0305ee01ba19dc02d0a2612a432f85cb085e350a196c08b121a0aa42de875f0e1e10c4488420b89ce144426640d781ae082c518868b146d0bb6262868e84af13a41cc41db89d600b40ed82570da229c43474257897224020edc32d1115068e475868f11d9035e0ed80d7040e0bb41bc84b90346291a103c02d097227a206bc1db01ae13a446340d781ae141445b82070a2a1a3c35141db81ca13ac12b81da865b237c49688ea84af144412b85150b1a10f4220890084af1cb412b88e4864b12e4484429d81ca239214ac9570a622832103c3790989076e44880e581ca16c20aac02d12e9039625480e50e060a8c01688d302aa269c534832d14ed068e18282ce82ab03bc5cf89fc81cb039442580e502aa068c07284a1109905561c680e5005a144c0aa85cb0cbe184c6a140e581ca017c2fc41a3868a20ea072c0e5107d0556016883481cb039481f85f881cb068c07284b302aa0d142fc4155947603bc0c889d11346055450b41a38966233a072c4b3005a14bc06183bd119e13b44fc80db01aa10e404585150e2e0d7206bc02d115d01de2008b511cee029a016c29d005a035c293842300ee081c4488527064a068c0ed80e501ae01dc49688da8347039414a80d700ee068a192c0d700ee2072072c0e501af149c211820701ae0bd625c88bc81af0a541ab84ed06f216c4282842308ca0a74293816d01ae07943ee42958a4e108c103901b116a149c80d849105e907963ab87611c0619dc0f240078d3a001a0f2c1b7000f380c0c981b90392001a0edc31b052a07fc22d882d03ca008405e823103b50bd625c897e85db12e44c742c1867a265a146c30f0649095e34e833f1219068e2cc88f904ae24320cfc5990729052e38e8b210a29039603b88e4818b030c36540778a4e01dc1c59039077a030c07280d501b6022c21c84eb0a2a1cb434e81a30952234a03bc52700ee0a540a5830f105a40f4062819e80ef0e2c293903900ed082e1c88a308403082c17a417782ee22120f8c5b71691074e100806883433a3c7a94177891218bc774802a8273257432f40df86c213b40d040ad8eb209ec13b8e4d1c96162c176409f84560db4358402d8952027c016836701de02b4293831901be2d2c1cf833b06e6245c469828d0d4a06dc080c12d031502b604f802d0a4e269c1d088d3125a29a204fc02d015a149c18c84e900a203bc080837f0b62027c1cc85050a4e232c09c84b31c0629cc0db81170a450406293831906ce16c404f8e3b06762444080868e815b00b4293831900a202b41bf850506ce211c04f8e3b067605dc08b8187025a06dc352828d116d05de2598a64813f043c04f901c82031cb4146889081bf09942d840ad81de2432037c5231bed00b602883a70b620ea4160802d00de29ec1ab837f1d3e380c12c406f86fe0d6412c8e031d3e2322016c37f0a0a01bc143834d09da05dc1ab81f103a60e5422586ef0de2380c34e81b91bee2c9c05680b301be00b425981010d261ff4209434d850e1aa45bd42c1858212e451342c180a20d3427682c1097228821a6c34d11650e9e07780510b620ea447f891b074e10b42c643a7911a140c22284eb06b20e9a1d4c4a70a260ea433184bb0b8e34ec20d89a5009e299a25dc4bb096621b41038a3887530ea429344a784ca149a192c10f064a40721d0c319167909ae18c8e12813f060c0498099013d014625c89c2800f014400381a0829314d455240ef8a4e03bc0a48345074107de0fb826a864f180c14d414981de05244f140ef8292149c2538875099603bc81c833b06620c9c4a444cb89522892253c527029221d441d41df8c4e20e20d7c5d1146d05260d785b10a4e077c4fa89f1127a12cc34789f90e661bdc0a48ba913c110b6281835709da19ba0efc1df074327f425389e883bf017c45740898742109c2168103099602220d7c5b103be149c0d781130e0b18bc01589bb0c4e2752372c2ff1375077e0ef85b08d531aa437241df8a4e06bc072838d0a26077c45883010e0a234c31786270cbe367418d889a8e0b0394077903906760cc4193889a83bf044c317802b04da2d0c33e84a91436257c18081de8cfb269c313897c84db29a43138a0c835f40f4187814b04da06ba0efc1df0cf9039670d901d0132024c072411381de044c371c14d030919be22283a6884712e42598a5086f70a4c1bd866f0dc50e4e1bc84230dde1bc470181b90726) (ReplayFast.packedGroup 6 0x2712097c00113ad04ae00089bc81eb00044f940d780022a1a05bc00114d902ce818811105e6061201dc1591ca5005e07a8ad9025e2b644d480f504aa3a6456c803b0d0e03747ea8537002e20f201dc0f515b207fc01d81e1016e095201dc68715b211442cf80c10186113c07a80b306e20da41158e2d03fe05f40a1812b0442088c0f18e990076172406b80eb02b623d42e5415b89060f3a01dc3211de200ec09280e709f611f201dc58908c600ec315414395b204be2c086010b3504ae3438ad903fe3f541108e990a6d047e32e8dfd0cb503d607a809d05e9040680981d281fb0ffc60a40f595b203d412581ff04422e043ad40f595b21a1c0ff822b070e03d4060800f00f60a641a78e4b1e962e3207ac0a115ae3b7c0ad81e1016f3d2c2ac8220816708ac2b28e36815f17cc2d14091804e06f203cc4f906b21d3c5a686750c6a1bbc378860b0c2a16d42db86c903921a7441080f501fa0a7c34c807901221a242098229080a02cc14385cf03ed01d605781b680db270c52383ad1495015619783db00932bfc0c2402d82fa0352013c001005a009c02489fb11a20c1471887570ec61b8437b874f068224544e98ba716722864103871e8093009c016804911a6069410289fd0fa20c140c883bf06aa0d84141822706821bbc53a866714210126013802d025627f44698305059e29a2013c00100aa00b411b865f020206c412b8305023e096c5d38b3901860ecc103862f194e035426884c718da36740248181197a12ac251802700da19ec34680b700ea1bb453f411f80020c144ec81c314d9040600082d504ad015602a802d02020d741a681a5040a2d540e386f30e920a24287863f0872097408f85bb028617d4525411f8956291a080c055040a18bc0d2817314020f6c0eb40898c1e13e40974055805a01540448101023e2444486814385120d5427b843f011a16ec20584210e261bdc363833c823f0c1428483550ce204b414482b301560de416b811f052a06ca080c28911220de40e386f30e92232c463843f0b7617d445e408980aa00b445788f305120de436089f080ab072c500402d80020404541802d0112040412c81a5040a0efc0a184f900aa0a1c4ea414391460a1c0a14259860a234c71887630dee1d3c48b414380aa13d4461410180020224016825906ae098c71887630dee04044d5814313b10d5e00082d5860a0d5c131c00111a9096601683050cba09740c88e310eae1d8c37b84a30e9e098c10281a505aa0962131c4ab1211097625588bc81132a1401688d71c621d5c3b187150dee128c12e8373000229fc1828353011210e400089ab14f229b452b81430a0e102c1e8843313b210d41318eb88113000404489aa86e7000418283579c621d8c37b874f1231097646b8e3109461d8c37b87570322072c10281a50fa20966370830506a6274450b8b551d72189c12e41cb860a235c71887630dee1d3c48d402d93fa00044ff8a01115e00b43e88258805b3bdc21c81cb005a23bc47688eb11d207962db840b0d0500b6251802d12dd072e27c835902da11940e588df12da0de428481e5041d072e232802d095623a2016c4f906b205b41bc85090396079410789370fc227742cf802d135d001e1bc84f906ae1d3c33880070ddd0d864e68acf1371075e4f089b7019e27a44fa86270ba23f9a0d9c30506a606cc47385090ce21c140968e17126506ce182835302021bbc37886f31c061a743a481d70a123a7c3388a5f025a06cc078818483af24440eb890886bb2a142558a58869b128c2558a50867f18842a942df982234c416f8cee86770cec1e98d970c8237a219dc6070c720f4c3238d98865b00044a243258002295a17ac2ed109a074c27e84511e010bb62558842853b18bc015429b8002258a13fc0011231099600089aa84b3128c4fc4257800227fa105c9a10b7216dc4c8420980022872103c001149907d62dc85b71301076e00089d883a7000442741bb85260bf40dd41bd800229020dcc001146506d603080651eb9000600085b08347161c17841878c4e28120c1c3db065e01840de415587b6031e03080d480030004293402f83220dea001c209164e000c017408981b6037405d80bf0136031c13f4051863e0632016c2870725001e00386f08003014400084b9005a02241b48a4714962a84322408989720004016814300a213b40b68a2912120d5c1bc85050f7a12cc4f481e506da1dbc3238342805b12e4044802d09720d142548a54805b12e401680899212270c5258257148d00b625c8001005a28a44e18a4714960ddc176405180020bd404e80dd0872109c272808902320354055854f06fe0142044c00105ea027406e84391cf2099404484b9120a082c474414b86a60cea086c0c103a504061a981f481df1ae434840ed89a621ca04fc09b013d039602889b281bf03b419340d98336137a06bc1810c9900b60a180ee800300b400080e508460ac40ed84eb01ae263c28284470a2a1cb47038e5902a9035e25c89868097022c21c80dc805b00b42d8401f803e337a016c0d70a0a000408684ed005a0c7406f843901ba040406d402d81ae043427680010a0a108c01684b9040e012c0a586a50e5a145421c8e310c1e1d8436b867701e22d4c04580d9015606d40dc812d06fa061c189893e82970d8434e8e0716a62d6c32b410d8002))) (q (ReplayFast.packedGroup 6 0x17a46f1414f835e27020a6c1cf1e8103661a4814e818b150478040c388b205847848e7b01b211fc29583ca817740ac00e40b7818a196c0678375016e02ac30883a51b1e02ec6eb80c31bce22946f8814d0436353411f8264829b057c0e140c387e631aa05dc1b51d223a4c3e98de70bd637c205bc0b706ea060a05bc0ab0716030c0c88e4b1c9a0534115879d0cc2113c05d8ddd0b6e02da0a6c661029a02aa0c8c66101562e940a641879b1e05ce0b982648307033c0c14173850a0a24095403b807605cc0c380c5019d061e01d8187018a0dd20c3c03b0307198469f4173807602ac1c283450306113c05d80dd01b6030c1ba80cf1b8231541f383f31b5e3ecc6ec41679b9e17ac6e4415f850a06da0a6c3410b8e113c6ee80bb88861124179403b815600bc05d805f050e069401d814d095617fa0a6c17300760f6c0d280cf1aee0fc4616412d8ba2283a089caf107fa0fc46b040ff95ca0fc42038d72817700bc01d80ba817f061c51f40bb805e02ac2558a3e815702ac192403ba07e06940b9903b029a044c15c80bb09b6118401086e3031600fc18f82211f4600ec24e4089850e0222055c1a5167e033c69f802f0cb9022659f8730808b17ac6c7402f80be0f540af80ab058e02240178597008a2b440964045834a00bc2cb8089070a0b1c6ff815f16e603fc0e080bf0b96033c59f82d9008902fe5b983d5017e022407f816701d200bc2cb8385017602ac0af805f0a1e066427d8281025a12fc1b48542825b22f4525898f0cf2282207fc1a5019e00bc2cb8385058e37fc0af805f03220b642e5812505fe011607f8cb8805f02241c282c71bfe0f54055815f00be011401789e113ea19e4457402f805e0d14044815f025a22c4304886a825b0114017835b00be089c1428385058e37fc307843703221d5c2e58b8b14e901160178345008a218c0c884b7134500be0228089070a0b1c6ff815f005e227c4be89750cfa0bf430784091c6100be02f815f16e604b41c282c71bfe0224022802f07aa02ac0ca88d30cf2286a0cac2c7034a0224067805f02be2dcc09683851bfe011401785d1050a0f546c288291aee18bc6c683d102af189c504402f94ee283c46589f5133a189c17e802e808b02241c282c707aa02fc5b9850f03320da4568839f008a06540ab84fb05020d3c11684be82af0e141638dff0c220114568801d057a06641b48b7307aa02fc1cf81950e1602ec20785cb011218bc0d280cf00be143c140834f097e146406e824902ae09b40e6843f0c72377a15ec50114ed073625e82bc82af34e407985d10b6e297a079cd8d0bda3782022cad1070a37fc1ea80bb017e057c5b9815701e606440f0812500890646140819081130b1c18883d5017607342878e11011216542cb8225007e05a443b40898a1e384481f808914aa02c625788768113017c1c282c71bfe143c708813f06d240fc0af8361088602c44fe89a711a60a140444361895629da17fc2bd097a1262163c1a500be0b1c06785a31a5e0bee2cb8952858f17444ac41e5807a0372084ce9b0af502c6256801c80bf02c402f82810212064627d83d5017602fc2878199207e1164271840f0f9614ec299862d1529042605883d50156057c0d289cb13aa270c283844307a2229c4e3820f08163a1202fc0b102be0e1402f81a5003a0e540f2810909e2271c45389bb0816083c0c8903f0eae11544ea41e593a20bec4db8dff126504260d289d08163017c00e80b1034a275425689c28163079402f80b1003a069481f89bb034a0bfc4e889c709f6116408488a706de13dc16386f085ff3c0c4e840b180be069443280b103ca06941c98399207e2d5417f8b5506c22282058c393073240fc0d280b113760bec4db4399834a27521cac1a513950e4e02f84a500390bfe17f87a1114d07960d289c080bf0e4c0d289cb072a017c45389c703ca270a1cac1a5072605cc4e189cb138e2754232820507720f441ed89d5137618bc2cb86271b963a8c6d44393834a0e4c4e881a50e0612ac4ea4393834a270a0f2c44903c90d8637287a086af183c306896e86171d1c5e842c18582066e2dc85bd14dd05e6185817903360cdc0cc817d0182004409f803911b20e4400e430b82f2066c19b819703320e0c1ab817d0182008c008839f007200f4069801d07220d8446c830b0cd2133c26e847e86c3006457e8a8d160a2c042f6836087232bdc547816f16190d5e3198825003105e60bc831d0b462e444b2417987060cdc1cf415f82be2b82072cd03181a05e465740b581ea0a0c05a80e4865b0d5c6a14189865a07da087c2ed021e0624426432d861206f20adc32d036e0a240ad4143846a281a097c12f0b6e050a022c07b0042095474d804486c30fe41b04201870e18a41004001800214821bdc00115990dd6000864e852f000414b401d800200721b9c0010c6d0d86000844c86af0004574435580022bea1a6c00115c50d060008604867b000442b432180022182179c00114b50b5e00089de85ab000450542cf80022982159c00114250a7e000888e852b00044854283800223c212ec00111f509660008a2e849700044b84229800227b2103c00113ed07de000888683c700044cc41d7800226520e5c001133d071e000893a8387000449741b7800224920d9c00112b506c6000895482b700044b041438002) (q (ReplayFast.packedGroup 6 0x8ac1b48383034a01bc016807102ca00e43dc810d001e0d3c1958033054a394423e4039803600141158369007101c600d800504560da41c18e3f0073168c019c2a50a6d006e1c180050456006c71f8369203601bc0df803309f60a042d1835d17220d3c243832b0bfa02f406085728067115c0e6401b800a3da4115836909f60e0c037828100363c0c22c8083054a11fc23e82bb01923944585402d834202b200dc1a502ca08ac27d828102ee04cc586834f054a05c415780c9065611f2002c02d00363c0c00281a500de036c138827301ee00cc0b2817702ea04cc6608ccb19861a5c66440339e0612f40bb402d80363c0c0028335204a03dc2d186d512a5006e002823104660d2c1a4833509f600cc0d2806f0a2e103c271845d08b2006c0d6802d080204540c2402d814e00b200dc4fb000a0d240198517069608cc118840f09c6116407b806f0706171c19a839f034a0e3400e81650036168c19182b706960d240b884790241006e27d8005069200cc28b834b046608c420784e308b201bc0d28165003a03dc317845d0b8e1ee408686bd004200ac0b889510072047a002c4fb00660e0c0d2806f00ee001428b82810036007403887b902e213ec0b28b630186052479c85ae80e300740b8816512560304061401b80660a0428b81a500de0e0c80d801b030a0634495839d02f203041a7813f01d207040b5401b863a0632002c07709f600cc1c18093000a406c31f8199090211fc26a85670bfa0d3c1ce818c800b01dc6fe8005003600343ef40059e0601bc0d2816500ee024c1c180330b8e13ec1c680710f720014072839d01b606840be80dd007a0a040778e51069e0c9c24240e5834a059400e85c701ca1d54183870c800b3c5c0024071812601bc1c181bf00e20ab40f6407180e2037207ec5c7083901c6781806f034a05941c185c7071a01c410881a102fa00f42d180ee81e734e407985e10bbe3602077c191023605da03bc07701de030406a40ef80ee0e0c01985c7034a01bc1c680ef003a39ec07e81bf03de03740d28517027e168c2df898d024314dc08d40fd80ee0e0c03780ef034a39ec01985c701fa00fc06e8517027e2634317802b023f107433e40fd8f7213ec03b80d5017a0044019817d01ce037428b828109c6103c29d852b0c3603f208dc133024e333a077c107022a00b203bc383034a01bc01c80710d7a029c00d80bd208608443dc8121063a062c7258e4d00ee186c0e64071870603045a88277084a0dac7e881ad202900ce03783831cd2276c1d283a3066a03bc18e803300e2041c08a817d0d2a0842038c9db07060e941d180ef0066171c18e85a3112e2fbc19a8e6900de19ac57f8071027e07ec20e889f12d6262423d897680670e941c183a301de0cd418e889700de096c137892b018204fc2d1821703f609f42e58cb502361474264811f00660d1c16f411b863a168c2868719023509f627d8f751175085e0d28217202610040df83ca84df06140774217837e0f1a08fc94b09462532077c38300de276c08f80ef112e069410b81652026172c80985c7003a1b34234820a842f00740778170827f3a3c7484127998e330c65f828f1999047e08f806f070603bc1d18335066606941e583c9202605947fc817d1c9609f208fc06f01de0694784810b82e2007207ec5bf08f903be03783831cd2225c0929013034a059407e801c811b14b42b5406f82162594077811f00de0c44189801d0c12226a037c11f0c1e0e0c037895d1ed20e7c2e382c1066a02348088e4b1de234da046cf6901de0234494410b870607fc188813f066a40447258ead044503be08f838300de188c7e883af01de0bdc085860f05823abc3ae867305f6192a085c10b1736007404184af042e1434542411f92ba047c1d7893c823f1adc4ae811f12ba049c1158974824f01bc09382e5070609dc0bc82790b120b844ae89750ba60da4385412792ba3da44ba811f925a27c2085c29b0cb609ba037c06f12ba0ae41888313003a182449e40998c120072049c17901b501be15c83111136024c17782b906222574077811f0b8e01bc500860f01320b0409340998216036a037c0990c1e0d7c16c82ef0572047c078831101de024c0d282f711ba0b0432987570eba380c36e82ab06522564285806e824f172c69b409985b23f8c04582b9062203bc4ae870d01321d7c38789f109ea2d244fa409985720c44077895d13e20aa44ba409385720c4c16c801d05de0a047f285170a320e74188895d05fa065c7f1811f0126026406982dd0466103c27180e7024e11d408d42fd897a2252177c2b9062211ac44d42d985720c4414d42c78c120cf215cced506660da415c42bd857a16e43a042bd9ba229ba15cc38705de07fc4b2838705de07fc494838705de07fc7e8808d9136255c046895884930e1c7fb41cd839a1fca0f4c5791eb50736279804116c505860b085750bbe178c6f241c39ebe14720e0ca9505d226320dac1bd06ee076a0d7c2930ca9061e1bd80cf030d03861b680e104a906561b684e103d203860708250811b13e40468194829f053c5214175981e05d4668419989923e2a0c8c19116fe0fdc1f5416f999e30340b78cae82f700ac374895e82e318740bd817117f506562db8b69041d06465bf819107f20f84622419198720fb46d0418386f640320b0cdf11bce) (ReplayFast.packedGroup 6 0x138a113c227188e047c61d4227800e04f46d1421f81d619ac06141f5842236d20e2c1c51b4e04c461f41c582ea07120bdc62f02f505de0bb8a84833707d40cd8982840304cc60341e983d2302a0b4cd191a56046c69140ed8402034200dc0ed09f6006c1e38fc9163614a406a82c90271006e07681a700360c342d1401b81da062400e84fb0036131c264816910fa3a4c55c84970c520bac05742179f9203720d3c1a70a32030a076c0ed0313054c187818a81db03b414d4139898e132410b40ed82720c3438481890e95006e27e84ff003603b210bcee3092d06e610787570e2a12340dc421581a61802108c18f023e371a102c09d093d07f642d829083f7089c142842a83f304f408f8c22834306840c8c18f032107c6602811f189d07be61e818f18b907a60c78c0483b32d8c5988364839b36cc6e2812318b10716625811b18ad05de3138a1e815b321408f8c8a80e701cc0ae810f184501ce61380071ac5016e66c81c5039a168c10c81ef00b604f40038d7b03d235546b0855b0afa3ecc3a18c7f1aee383c29985c11aea02b42a881d90b4e176c35786250809016e0bb8c1b184a30c40398639184630bc2ae8fb30e86383c5f68c2d0a66016c2e08c2a80b715fc02d81c50aa207642d386af0bb20eac31281fc83df33640e285830a8e07bc60d8c251856016c2bf811f0aa2308c7d9874317da30b40ec85a70d5e17641d581fd0bee0b2c31641ef8b0604f40038efb1ac107b6619815d1b0507a66bc86391af507362d1858519b208640e68c1b1e92308c01b85571f462fcc2cd852b0ab2156c6158c2f03d23b4461641e9838a15e402985a70d761afc20a8f82839b086400381cd1e92354a0e6c1cd000e33640e28f490b0a383c6b586391ada166c2ac8d670a5a3e8c10c8177009207a400e8c9f06360c547228d6904f615e402982690b4e1afc20a89b083d316142cd852d1c1e007418e83150c6213cc33141cd800e3d246b741c39492036a0e0c2db113d06fe2dc899c835b13f417689e7109906ae2a089e6834f34640c78d34834b13ec37341a19aca047c6b9419182663582003c3fd000d063e1fd800682f3110c0034177896a001a0bac3f9000d05961dd800682bb100c0034157895a001a09fc4ab000d04f61f8800682670fbc003413187da001a093c3e9000d048e1f3800682430f94003411f87c6001a08dc3e1000d044e203800681b30d2c06c401b851a006a084c4f503e102de7e48108804f0e34013405380a607a2017c02f016d017e02f80b68137026c2f840ff800e044c75180fe821f0fd4003410b928e16dc4a140fb8a1a070a07bc17d04f503ae0c681690039039e07380eb01df061408540e99526103c04280d481cb1f0400340df862a168a061c0fb000d02f62248006817733dc67c85df19e902c60ef884c815b2acc0568c7d047e321a056c23d04823522055c6d5000d029e0d28089816e035a03bc537000d01b61dc8006809312f4003c08914520c9402480bd000e3c0c0558450809302c406180a7117a0f044f4806d10ee02ec03b832509f6030c05388bd104203c4003804908b22c3a03bc0c3014e22f403b80f1104101de03b8a09064a01b405388bd16c6181c70a8877015a1d5a061c6a10ec6029c45e8a59041e291a05ec0b10177029c1c788bc815702ac04140b180da21da056ce0312124084753406d80da0d14003406d948e029c45e892d00ba24244c78a591086003c03640a794b20c9405380ad148e13d4058865115aa181c306800713d2087c52840b189ea3f8c045875f0e1e2d2452540ad8b6e291a053ca290113296405380891385029e52380b1014e24b445e40a7815a0c9452384f50f76029c4f440ad864a02b448440b18162210c4c78909064a3fd445e828106f22b244f4836d06860bdc180815d141101d6285837900ea154a058c325015b069442140a5861a0afa04fc38d0e060a8c013406f80de37ac31e8df480df190c31c8dec800f29540588007064a01dc102890914b2210c5af806f131e270c29c8a4a800f28a41928a55014a22f403b820512120de4564800713d2254c17b82bf013e2962052c077014a28a41d78952814b29544a9832509fa029443b8e1b015a0c544f48305035502961928aa712120e5c4f481f914a20294421400786b20de40988509031e21dc3388a51027a282405688bd1592001a056c0b305d9029e0538379084a063c52840a7861202ea04fc66d131d024e1e58b850791021e06d81d280ef0a740ab8a5480e30a0c163829e80bb196c42e829a80930d9c37e40398c1e2802019c087069d00b631083b080370c3c087400f85020e0c0378369001e1ee47b4831d1fea0014092802d003614b42d98019003a08ac1a78aef01d205c2016cf69001e0c7400e8ff5000a1ee4092822b06d20694037838304a62e3410a827702f203041a78e7d02e1006e00e81a50b66170400c85a912ce01740b8400f8502003c80d838300de08ac0df8f6906d200140d2801b02f20304292834f01be00b40c280e905d22bcc0b5402d8bae0b444b9825080373fd4115821112560122007c38300de08ac0df8f691fea001419186d9013e185c091817d034e24ac00e8f4b072215b2002c0051ed208ac1b484fb034a01bc007850d08b20a9423f847d0576052479c845705a616bc18e8e7a801f13ec00d8281000a)))) (q (q (ReplayFast.packedGroup 6 0x354000817d0532099a056c91d136a16b4051c48b000100de80f8029156a19840e985a3043a028c12781e101aa39b47d1837b006d028e01487d3015d021e0e985c1045e0b12014c6eb203e198c2af80d70b36160467f80291a7501e60fc8007184901d604480a30c1e021a016c58501f1007e02481f68007027406e4001837a035c330801f0cc206f401680ad01120824000827f03a62e4c12d80d70006098c08c82650b72171c6c540038c42035c1ac808909f219b40cf8b15027604d437786f11c06072434e807500060cfa000c0d7037a00b4056808903a60a2413f829b04ca064c08c810504c6095c0008078803f007c14381da805b02240de827f041200b40fb40db98ce37740988dd2815b0224056402d86b200b2060c1b50c6a06f2043c425050501f610e8223007e40b2030c2e71529007e067801e8037054c00d818b0626197200dc15300fa021c030850d202624d44f381ab030a19ac00d862915fe048a043c5a3062a00140874061889e018203ec10102a6074c0d689e7035606140c58139031218a457f8e9080c3021c28f8127010e04740a981d301ba036c03e80d700c238d4054810303da030414b406181ba036c03e8089029205a407c806101da0cb20a4cf61007a3c741e68e4b02c1049e0438af4821f04940d1859a810f054c043818b062604e4780865e818b0574093810f1869021e0a98e83010e0bc418980c50cbd023e33583cb051611e2043c6291d22023c1648086811f054c0478f03030a062457f41258b46001472941239d2201da08ec123023a1972091c12303a63cd418a8313061e048c560814906e6361c630818302b604f41158dcd04923a42091d0131e6a0c3c2e5411d82a60c4c0c5411b86fa14f2079c5691de102ee1bb8303175502e66be81211add02b61a6835504b9028e30689128143074c7f1808b1bfa0474423884b109213bc42881090b6e183421d40898112074a039c05f12c9016e09e8c0080af168c002859a80a708440fa81331b4500de6de8dd7024631aa014c5e11a7d00160028e830aba0392002c005017500960f8813d000e36aa007c383073e389c719400580b6156c2ac855f0052003c7d4800504320094039852d0a8a001c60c8c2117fa319401b846707861bec2ec805302fe015c63182cb1c8a34e2007c05b000e016c012855f0ab615145ff800f182101ce02d800700b600a47d180250abe15642ad854517e22fd40078bf680b7016c01480250432157c2ae85590a56344466d8ceb047e15247688d1280b7157460240298142157402d8c350ab2157c01280731b46351c014867f0d5e17641508e271b4902862ae805b027a3012039c2191ab204f460e405b800e00942af85590ab6151408f8c171896311c007c0370cfe119c35a870107860016007800503a501360568c37027a367a012c55f00b5007e1bd8d8e800b003c10c80050abe114466f801f046e009435785d9009a01cc0508e27017102867808b5880e71574039404d800a003c00f860108a214a427e84fb01423a44051800f08a2156c2ae85290c02028474881c50abe001466f8237004a1abc2ec82190ab202e4776804d06da20ca05cc0b91886307c7c48c548173048c13982a11ab5007e2af845100da15742ac855b0a52209400f40a3984e048c6b8401f81722d6474884f30146007c413400f8ab2003c13b40bd8a320b32007c5b7001d02e66df812318a502b660481231a35003e2ae855b01ae003c0568083062e00e40e240ad80da02b418a801d115a02f406b40ad801e0864002855d0ab214a429680b901e618c40bb81cd1a721064725827b01a602b2079c0d700da02f62ae855b017902e600780d700da0594002855d0ab602e40ac81cd02ee02f62798a808173197406b8eed0432157c2ae85590ab616541208159017213cc4e789a1042a074205cc17704e236546a88d5f04c2032a007c00f082e01b406b82f70aba156c29483d91f5213cc024801d06360c540c28a01142a03c4353400f8ab2001c60640058ab214a421c800514de21440078411023603e468f400f8aba02e400740bb8abe087205cc529000a214421c80f8801f30140988d0a800b001405e855d0ab2003c05c899702f202f451582891ace05d461540b9801e02f42af855d0ab2156c11b8ce11a6e0774688400f887215742f68072800b0a3c0bc80bd0aba15642ad8529000a0bcc279800f037e10e407c827c801f0a3c05e84390abe156429585290476003c7fa8dff1c7e1754092801d017602e42f685e7196d00160bc80bd05e60a3414780bd087215642ad852b0a5214b4315826d1a7203cc2dc85ed1dc2033c6c88dff000a003c1ab426d918e0ebc136428d851e10e42ae85590a5214b43158291063a17cc06d87591ece0a32148c0bd003a00ac13686090b410a3e0bc8848851b09f42f685df1ad205d4616427d84fa046c0988c3a84fb368c0ba8c4684ef30340898007027a34b46888f491a3d070670382a9038109ce09181751b8109c66f38df3011a394a137c0771cda09420e2c1c51b86315c0918db084d3369409e8c3c84a309440998113188d094662d813d1b8d09066338dd3024636ea0ddca3d11fa28d450189bf037628020a7ca1f0b6e16e44bc40bf8c5e053c05f823398d204f46ea4231846230ec0c78c5a8463001c0898db4833f1bfc0cf40338066) (q (ReplayFast.packedGroup 6 0x21fc73685631ec20124077800d00120154056805100363fa411a822100323a4417180470046248a02ac39d0aee171a028c4510159012643f80ea808f018431d8b611d35007e1648e83048e035200dc63b0b66168c0248451046a008c00c801f1d220f64000806508b2006c0c583190cb9001e0238d65000e30a2024c0490039013e0f48113000e343a01fc113040100f66978113181d00e61348007189100d60b385e50bc2371a013c09100ae04943324021892a0cea00dc009012205440c581850046031c1eb8015007a3a0c00d8aff1e4a065c05280f50502008401380f7076a000422f82211c9600d402740218046031c004801b03d604dc0104027812200540a881850046031c792828115fe03d4052819700120f240c58e830036088401a809700fe009a01ac39b063d009e16082308043008401381848043008c01a81810042041406181e50236085a010c023006a06041ef806506360a047418e91065e08842948091028e124c74c806b0232187c01081f300161f2c09184e2804301ac0f0807b00420354042800100dd009e011818b06360c7401c85350a52162c2c785930b7e0884118803f03e6029430d8051020e036c08480f7004e06ec2db813f1459014602a81290122039c24d4039804600e4748403d813a085c061403983160c7418d82f701e2008c00980150012019c11081d500b23a6411883d9012200f4094819700ba02940f9870d0336053c29583530526103c15384e30dbe1b6c22987110de2052c01c82890416265c3098050807329bc01c89a100a301b4277846e807b024406d80f31e1d008e03b8e9900a20894110831b062a0c74140806904a2008c33585bf03020444083811d004e066c12a807b021a3bb405f402380ee3a640288221044a0c5418e828100d20c6c0c280630046029c01d8e7f148614a404f83c6804701dc74c822100c60254049800b007a0354359825b0406008a04ac40102d60f24073811a8047018c12880771d32024c011803d01aa3e0404a80ff0136032c66e813d17fd026e12885eb0bc2372409e8c5c812b043c79c80e880d316cc73682351d3621fc00f8019001a00242b78e7f014e043c0b5809108ed014602880771d3201a4075866b10fe384c12882bd04aa08ec04d8e41004e042a034c05100ee3a6405580b3016e0224034863b0152025400c826f04a215bc08a83c5007a2d847a582351f96170406a8577032a11642d68331004e09e42b8803b1485025605b808906723a642d98255056a02542b3828b017a0614239847901b20cdc15240bd8b6609540c0814514ba0c7a054c0ab00d218ec03b80b3016e022419c831301060e7401d82a5069208b406c847908b20614200826f0b6e04fc5344069816601a403b80b701da1344044826f04a2045401e89c9032a17ea034c077016602dc07684d11d3202ac2d982550476034c15a803d012a159c725811b015239c40c08069041a01ba059c5c705820942028c07701ae040408882b101660142054c0a90235000605e800082571d44000412783820002091c1a7000104765b3800082370694000411991ea0002087c1d9000103ee07d80008127024c0004109829a0002082c1990001040e31f800082030f7400040f5926a0002076c8bb000103a654a800081b713cc00040d7a0560002062c40d000103067f18000816b1d9400040afa0260002056cef70001020e0418000814b3fd400040a38e9a000204ecf03000102462868000811313ec00040878a1e000203cc51d000101d628d800080c31464000405d89fa0002026c0c50099012e000807704de3a6c43f8f61001a05c407580d5175e018446c40478226063c611401f8b5603a200bc231022617740f740058b16000e0638e90800300040b6801e800307dc00b81d30002113c00140018b8e0d0402580470096035c0ad8173009600148268000802f007402e800104c6035c04481bd04fe19b413280170535001600280718b0e015a01bc07903f23582014c3811c023dfa00bc26303a6029400d8090800b074c0148005002e076c01b836b00e2086c1028341062e0c4406b808900ea139426184f51cbe075c14a822905aa022c1b1837f035d01d61a0831d003a0c5c06b84b700ea0b3c0eb8229048a298a03ac5c706820c5c18882f700ea19443ab875d0dba021c342820703960acc6c48be306be08e453a4087868219443af870f01ae298c04585ef0212078a03ac0d70c1e01d4125841f01e901c606b81b1028616dc0388319084a007425b81b280e3071c560860f1a6d00de2d180170052001401b805d06220c5c10d82630112012c0388adf0c121a9416b80b50235012e02e801c806f098c0ed8595010e00dc06b81d30b7207ec025830a806f00dc0db408781ae057c1428037862e0c7412586090641005e00280d70cc6061c014800505ee005c2d980370182098a01bc55903a60dc404e8037010d005e0e9801706e2027412a80379f5e06a200bc663002e035c69d8cff050e04ba00bc26301ae0224095825d03720962002c029006e168c10d800509ae005c1b48000800b099401485a30436001401b80d70b72196c6c58d4b047a32440e9859b0b02161413d80d301b500de14d8559006e3d142e185ad2052028a01bc0370282000201bc75315b100a60e980290b46087402c901f006e02b4127824d03c2) (ReplayFast.packedGroup 5 0x1da00ace27000a000406a801504ea088474c8076802b001400080d51dda01dc74c83cb170200240188570800f001c7138015046a015c0034015800e005c00a83c7002600d401cc2270bc200e201ac05b19e5005e0008fa301a9001e00a83c7000e011401a80170026001469785e11a59011600a8058806b005c00c8d34802f00541e38013002e006411a8f4b000602e42f28046802f005c11880130bd600140c84017802e004a00ac015006a34d40098e4b002a00d40228529009217946c58e9b000602e2024c0131c96005401a80450a5237c474d8003008f36f40908dd6808b011c2ee8044808f379c2f08d86806b14a402b40159c9614a400980190006005402b8053034217842f58035023e36da00acea3013603fa009c00101aa012402a8e990026005411082251f0209d41718eed0b7e03ba00ac00100260124002801504a2015474c8255057900564d48012800b000400240138092015402780030026008c00e8e990002005400580d5008e034402580fd0106260c4cd892711c60d6411081ff0a160ec44bd404b80260034011801d1d320be42d9804a808f000402a80150082028c024804f0006008c00e8e990026020c53780a7148600c4039889906ee2d0c1c4892701c22802018c087044208940668e7e802b00040248055009e000c00980111d320f2c1e48e6d0a56022412a841d002a238c04380a712d200c42a581cf08ba0b32018c0470485005602a8e99000239b412a841d1336020c4c183c90092013c00180130046007400a80c50256097c198835114021b0c05d8968802b020c4c18a6f113e0d6418486ab0e9e269409386f08027008c00e8e990106000400483c91cda0954009845908e60054075841d05ee260c4d2884111c5005600480150df1004e00483c90112004c1e58567000212047368e99050200c431d808f166e04cc59940319a4634d467f8c7b19ce00c469d4055809e000c024807680070004001404f809e3a0c02485910a52015402cc3c700ed0156741802301d201dc2df83cb01de079c07540518122022422c82cc809f08d40248001009e3a641108255083a249a024c0570b061614294804901f600941e385bf0796022407780eb001201e4043809501be2eba024c0830cb900fe2c28056807300e408f8268800300fc00080570b0a0392023c213016900fe0278001800200fc7d98001181604f468e4001856a14ac04085291ec23a647e48e910586024405784590002065c19b834904a62d4200fc5cd013617746b9813d1851006e11188228033006411a805701861144023823500ae171c07c801f0035011e11a805700ee00662d98e991d36))) (q (ReplayFast.packedGroup 4 0x412004c009063a004a004c003001a0024008400d801a062c0c6800305ea172c07181290082008403b401188a2087a006c18b02a606340068077092a0cec064849302a20a040488089022e045430c819d002200cc1b4801320660892009c00310450046006807700061b3c00d400d831a38342d2400b8c5e00ac2ff862702ee04b44dd40098006114413580ac800f00042284005909a18bc0ef8005189a04cc62f4005827a044c6e54003800a00040f280dd000e000c78d80aa800f02247e44005800a00040614005800200b40264003800201d404881c28003004c00080d5000a00240018037004a006401c4003800e00040018155098214cc2a580508013001400980090a5215742b1800300290026002800101aa001c00985bf0796002c004800d0a961f2c81a853309b2383c00a400d80020f2c0048011001a16fc003801300a20b0c07580ef002e007401d80df012900762df800700020f2c0048011001a014407780050112004c00e8163010e029c017805f059a01e423880190086007c67c8287050a261200fc1570bfd005e0778005000e0224009802302c6021c03c8019002b00f400f8250800b000406a8007000a153400a85a30046007400b8e991c9616fc7a583cb04aa00240088051019e029c5d782bd02dd005e00280150b46) (q (ReplayFast.packedGroup 3 0x19643af870f0002205c060808b16922122000c003000a001c41a80010131001e00188230006214400288470142205c107875f0d8a16dc18b87b910621ab40fe882a800b001c0564001801600143248009000205ea002c0050003002c004831303160e94000863b01560f7c3ac802880030004189818d17362574020818b01c604a4001845102050016005800900061d6400240018012002c03b87590c92030c000882280170034005831300e200a2005c03f0b46002418e8003001a015c7138587001e002c0588232801b0024317858300120c4c7bf818d03160da4175800d011a1672006c95d00f900260048027000e) (ReplayFast.packedGroup 0 0x6211c00284f510a216dc00388350c1e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22181 : (runProg 6 (evenMask 217) (s22181,get4 s22181 0) p22181).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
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
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h44 h60 h62 h63 h64 h68 h80 h88 h100 h102 h103 h120 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s22181 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4619 u63 63) u102 102) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z968,(R (R (R Z5649 u63 63) u120 120) u127 127),Z968,Z968⟩,⟨(R u44 Z1835 44),(R (R (R (R Z6781 u16 16) u68 68) u80 80) u88 88),(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z227 65),(R (R Z5041 u63 63) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1200,(R (R (R Z5849 u63 63) u120 120) u127 127),Z1200,Z1200⟩,⟨(R Z2185 u108 108),(R Z6974 u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3355⟩,⟨⟨Z483,(R (R Z5268 u100 100) u102 102),Z483,Z483⟩,⟨(R u60 Z1420 60),Z6194,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2383 45),(R (R Z7438 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3639⟩,⟨⟨Z594,(R Z5455 u102 102),Z594,Z594⟩,⟨(R u93 Z1580 93),(R Z6462 u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2602 113),(R Z7665 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4074⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4791 u8 8) u20 20) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1038 u68 68) u88 88),(R (R Z5709 u100 100) u103 103),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1948,(R Z6813 u68 68),Z1948,Z1948⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R Z295 u102 102),Z5103,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1321,(R Z5994 u68 68),Z1321,Z1321⟩,⟨(R u44 Z2243 44),(R (R Z7117 u64 64) u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3458⟩,⟨⟨Z506,(R (R Z5318 u20 20) u102 102),Z506,Z506⟩,⟨(R Z1462 u124 124),Z6282,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7459 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3735⟩,⟨⟨(R Z694 u16 16),(R Z5490 u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1654 u88 88),Z6534,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2678 u100 100) u124 124),Z7735,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩,Z4206⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4864 u8 8) u100 100) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1111,(R (R Z5746 u63 63) u127 127),Z1111,Z1111⟩,⟨Z2035,(R (R Z6847 u64 64) u68 68),Z2035,Z2035⟩,(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨Z332,(R Z5158 u102 102),Z332,Z332⟩,⟨Z1355,(R (R Z6042 u16 16) u80 80),Z1355,Z1355⟩,⟨(R u45 Z2299 45),(R (R Z7294 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3517⟩,⟨⟨Z537,(R (R (R Z5362 u20 20) u63 63) u127 127),Z537,Z537⟩,⟨(R u93 Z1492 93),(R (R Z6341 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2519 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3811⟩,⟨⟨(R Z773 u80 80),(R (R Z5541 u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1736,Z6586,Z1736,Z1736⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),Z7772,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩,(R Z4334 u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4961,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1155,(R Z5797 u102 102),Z1155,Z1155⟩,⟨(R u109 Z2122 109),(R (R Z6873 u64 64) u68 68),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R (R Z3314 u120 120) u126 126) u127 127)⟩,⟨⟨Z429,(R Z5214 u103 103),Z429,Z429⟩,⟨Z1390,Z6118,Z1390,Z1390⟩,⟨(R u109 Z2326 109),(R (R Z7406 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3572⟩,⟨⟨Z559,(R (R Z5408 u20 20) u120 120),Z559,Z559⟩,⟨(R u29 Z1508 29),(R Z6402 u88 88),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2553 113),(R Z7643 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3878⟩,⟨⟨Z921,(R (R Z5597 u63 63) u127 127),Z921,Z921⟩,⟨Z1819,Z6676,Z1819,Z1819⟩,⟨Z2844,Z7813,Z2844,Z2844⟩,(R Z4433 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4671 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z979,(R (R (R Z5671 u63 63) u100 100) u127 127),Z979,Z979⟩,⟨Z1871,(R (R (R Z6785 u16 16) u68 68) u80 80),Z1871,Z1871⟩,(R u60 Z2950 60)⟩,⟨⟨Z244,(R (R (R Z5053 u63 63) u120 120) u127 127),Z244,Z244⟩,⟨Z1216,(R Z5954 u68 68),Z1216,Z1216⟩,⟨Z2189,Z7006,Z2189,Z2189⟩,Z3372⟩,⟨⟨Z491,(R (R (R Z5276 u63 63) u100 100) u127 127),Z491,Z491⟩,⟨(R u60 Z1432 60),Z6212,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2395 45),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3645⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z5466 u100 100),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u93 Z1591 93),(R Z6480 u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2612 113),(R Z7679 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4809 u8 8) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1065,(R (R (R Z5716 u63 63) u100 100) u127 127),Z1065,Z1065⟩,⟨Z1987,(R (R Z6823 u68 68) u88 88),Z1987,Z1987⟩,Z3045⟩,⟨⟨(R Z299 u102 102),(R Z5117 u100 100),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1329,(R Z6010 u68 68),Z1329,Z1329⟩,⟨(R u60 (R u44 Z2248 44) 60),(R (R Z7173 u16 16) u80 80),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,Z3464⟩,⟨⟨Z510,(R (R (R Z5326 u20 20) u63 63) u127 127),Z510,Z510⟩,⟨(R u29 Z1473 29),(R (R Z6300 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2506 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3756⟩,⟨⟨(R Z718 u80 80),(R Z5499 u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6548,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2708 113),Z7739,(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4254 u20 20)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R (R Z4882 u8 8) u63 63) u103 103) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1131,(R (R (R Z5764 u100 100) u103 103) u120 120),Z1131,Z1131⟩,⟨Z2042,(R Z6852 u68 68),Z2042,Z2042⟩,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨(R Z348 u103 103),(R (R Z5168 u103 103) u120 120),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1359,Z6058,Z1359,Z1359⟩,⟨(R u109 Z2314 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3536⟩,⟨⟨Z543,(R (R (R Z5372 u20 20) u63 63) u127 127),Z543,Z543⟩,⟨(R u93 Z1496 93),(R Z6354 u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2524 49),Z7534,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3829⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5562 u103 103) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6594,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R (R Z2785 u102 102) u126 126),Z7783,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩,(R Z4354 u120 120)⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4990 u63 63) u127 127),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1167,(R (R (R Z5806 u63 63) u102 102) u127 127),Z1167,Z1167⟩,⟨(R u44 Z2151 44),(R Z6879 u68 68),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3319⟩,⟨⟨(R u65 Z446 65),(R Z5237 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1402,Z6134,Z1402,Z1402⟩,⟨(R u45 Z2331 45),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3591⟩,⟨⟨Z563,(R Z5427 u120 120),Z563,Z563⟩,⟨(R u93 Z1528 93),Z6416,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2557 113),(R Z7648 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z3994 u8 8)⟩,⟨⟨Z926,(R (R (R Z5616 u63 63) u100 100) u127 127),Z926,Z926⟩,⟨(R u44 Z1823 44),Z6694,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2852,Z7840,Z2852,Z2852⟩,(R Z4498 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4718 u63 63) u120 120) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z986,Z5687,Z986,Z986⟩,⟨Z1936,(R (R (R Z6790 u16 16) u68 68) u80 80),Z1936,Z1936⟩,(R u60 Z2961 60)⟩,⟨⟨(R Z270 u8 8),(R (R Z5072 u63 63) u127 127),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1254,(R Z5974 u68 68),Z1254,Z1254⟩,⟨Z2209,(R Z7030 u64 64),Z2209,Z2209⟩,Z3410⟩,⟨⟨Z498,(R (R (R Z5291 u63 63) u103 103) u127 127),Z498,Z498⟩,⟨Z1444,Z6242,Z1444,Z1444⟩,⟨(R u109 Z2421 109),(R (R Z7448 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3677⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5474 u102 102),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1628 u64 64),(R Z6488 u88 88),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2616 113),(R Z7685 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4134⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4825 u8 8) u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1082 93),(R (R (R Z5724 u63 63) u102 102) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1996,(R (R Z6827 u68 68) u88 88),Z1996,Z1996⟩,(R Z3049 u124 124)⟩,⟨⟨Z316,(R (R Z5137 u63 63) u127 127),Z316,Z316⟩,⟨Z1343,(R Z6018 u68 68),Z1343,Z1343⟩,⟨(R u44 Z2253 44),(R (R Z7199 u16 16) u80 80),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3489⟩,⟨⟨Z519,(R (R Z5336 u20 20) u120 120),Z519,Z519⟩,⟨(R u93 Z1484 93),(R (R Z6310 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2510 113),(R (R Z7476 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3763⟩,⟨⟨Z724,Z5514,Z724,Z724⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6556,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2731,Z7745,Z2731,Z2731⟩,(R (R Z4278 u20 20) u102 102)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R (R Z4900 u8 8) u63 63) u120 120) u127 127),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1142 u88 88),(R (R (R Z5773 u63 63) u100 100) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120),(R Z6857 u68 68),(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120),(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120)⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,⟨⟨(R Z352 u103 103),Z5178,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1369,Z6078,Z1369,Z1369⟩,⟨(R u109 Z2318 109),(R (R Z7303 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3543⟩,⟨⟨Z547,(R (R (R Z5378 u20 20) u100 100) u120 120),Z547,Z547⟩,⟨Z1500,Z6366,Z1500,Z1500⟩,⟨(R u49 Z2529 49),(R Z7566 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3861⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5571 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1770,Z6654,Z1770,Z1770⟩,⟨Z2797,Z7788,Z2797,Z2797⟩,Z4378⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R Z5014 u100 100),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1186,(R (R Z5819 u103 103) u120 120),Z1186,Z1186⟩,⟨Z2170,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2170,Z2170⟩,Z3328⟩,⟨⟨Z459,Z5242,Z459,Z459⟩,⟨Z1410,Z6156,Z1410,Z1410⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7421 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3615⟩,⟨⟨(R u44 Z569 44),Z5438,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1534 93),Z6434,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2577 49),(R Z7652 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,(R (R Z4034 u8 8) u120 120)⟩,⟨⟨Z933,(R (R (R Z5624 u63 63) u102 102) u127 127),Z933,Z933⟩,⟨(R u44 Z1827 44),(R Z6734 u68 68),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2861 u64 64),(R Z7845 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩,(R (R Z4551 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4768 u8 8) u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1024,Z5693,Z1024,Z1024⟩,⟨Z1943,(R Z6801 u68 68),Z1943,Z1943⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z284,(R (R Z5084 u20 20) u120 120),Z284,Z284⟩,⟨(R u93 Z1292 93),(R (R Z5984 u68 68) u88 88),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2237 u108 108),(R (R Z7078 u16 16) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3427⟩,⟨⟨Z502,(R (R Z5306 u63 63) u127 127),Z502,Z502⟩,⟨Z1451,Z6258,Z1451,Z1451⟩,⟨Z2475,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2475,Z2475⟩,Z3688⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5483 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6512,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R Z2651 u20 20),Z7721,(R Z2651 u20 20),(R Z2651 u20 20)⟩,(R (R Z4186 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4848 u8 8) u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1096,Z5732,Z1096,Z1096⟩,⟨Z2030,(R Z6842 u68 68),Z2030,Z2030⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨(R Z323 u8 8),(R Z5150 u100 100),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1348,(R (R Z6028 u64 64) u68 68),Z1348,Z1348⟩,⟨(R u60 (R u44 Z2259 44) 60),Z7287,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,Z3498⟩,⟨⟨Z528,(R Z5345 u20 20),Z528,Z528⟩,⟨(R u93 Z1488 93),(R (R Z6328 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2514 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3793⟩,⟨⟨(R Z748 u16 16),Z5526,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1723,Z6564,Z1723,Z1723⟩,⟨(R u62 Z2749 62),(R Z7758 u64 64),(R u62 Z2749 62),(R u62 Z2749 62)⟩,Z4316⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4936 u63 63) u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1147 u88 88),(R (R (R (R Z5785 u63 63) u100 100) u120 120) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2110 109),(R Z6861 u68 68),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z5193 u20 20),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1382,Z6094,Z1382,Z1382⟩,⟨(R u109 Z2322 109),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3550⟩,⟨⟨Z554,(R (R (R (R Z5396 u20 20) u63 63) u103 103) u127 127),Z554,Z554⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6386,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2549 113),Z7588,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3874⟩,⟨⟨(R Z906 u20 20),(R (R Z5580 u63 63) u127 127),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6664,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z7804,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,(R Z4405 u120 120)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5028 u63 63) u102 102) u127 127),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1196 u88 88),(R (R (R Z5831 u63 63) u103 103) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2180,(R (R Z6944 u16 16) u80 80),Z2180,Z2180⟩,Z3339⟩,⟨⟨Z472,(R (R Z5257 u63 63) u127 127),Z472,Z472⟩,⟨Z1414,Z6178,Z1414,Z1414⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3620⟩,⟨⟨Z579,(R Z5445 u102 102),Z579,Z579⟩,⟨(R u29 Z1556 29),(R Z6454 u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2588 49),(R Z7657 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z4058 u20 20)⟩,⟨⟨(R Z957 u20 20),(R (R Z5637 u63 63) u127 127),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1831,(R (R (R Z6749 u16 16) u68 68) u80 80),Z1831,Z1831⟩,(R u113 Z2921 113),(R (R (R Z4587 u63 63) u100 100) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4647 u63 63) u103 103) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z969,(R Z5659 u120 120),Z969,Z969⟩,⟨(R u44 Z1836 44),(R (R (R Z6782 u16 16) u68 68) u80 80),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u65 Z232 65),(R Z5043 u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1203,(R (R Z5856 u63 63) u127 127),Z1203,Z1203⟩,⟨(R Z2186 u108 108),Z6987,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3357⟩,⟨⟨Z486,(R (R Z5269 u100 100) u103 103),Z486,Z486⟩,⟨Z1425,Z6198,Z1425,Z1425⟩,⟨(R u45 Z2384 45),(R (R Z7439 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3641⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z5460 u120 120),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u93 Z1581 93),(R Z6470 u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2603 113),(R (R Z7666 u64 64) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R Z4083 u100 100)⟩⟩,⟨⟨⟨Z35,(R (R (R (R Z4798 u8 8) u20 20) u63 63) u127 127),Z35,Z35⟩,⟨(R (R Z1040 u68 68) u88 88),(R Z5710 u100 100),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z1950,(R (R Z6819 u68 68) u88 88),Z1950,Z1950⟩,Z2999⟩,⟨⟨(R Z296 u102 102),Z5109,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1322,(R Z5996 u68 68),Z1322,Z1322⟩,⟨(R u60 (R u44 Z2245 44) 60),Z7164,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,Z3460⟩,⟨⟨Z507,(R (R Z5319 u20 20) u103 103),Z507,Z507⟩,⟨(R Z1463 u124 124),Z6286,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u49 Z2490 49),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3738⟩,⟨⟨(R Z695 u16 16),(R (R Z5493 u63 63) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6536,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),Z7736,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩,Z4226⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z4867 u8 8) u63 63) u100 100) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R (R (R Z5749 u63 63) u120 120) u127 127),Z1114,Z1114⟩,⟨Z2036,(R Z6848 u68 68),Z2036,Z2036⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨Z334,(R Z5159 u102 102),Z334,Z334⟩,⟨Z1356,Z6046,Z1356,Z1356⟩,⟨(R u45 Z2301 45),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3527⟩,⟨⟨Z539,(R (R Z5364 u20 20) u102 102),Z539,Z539⟩,⟨(R u93 Z1493 93),(R (R Z6344 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2521 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3816⟩,⟨⟨(R Z774 u80 80),(R (R (R Z5550 u63 63) u100 100) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1737,Z6588,Z1737,Z1737⟩,⟨(R (R Z2782 u120 120) u126 126),Z7773,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩,(R Z4336 u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4965 u63 63) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1158,(R (R Z5798 u102 102) u120 120),Z1158,Z1158⟩,⟨(R u109 Z2128 109),(R Z6874 u68 68),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨(R u65 Z434 65),(R Z5218 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,(R Z6122 u88 88),Z1394,Z1394⟩,⟨(R u109 Z2328 109),(R (R Z7408 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3574⟩,⟨⟨Z560,(R (R (R Z5411 u20 20) u63 63) u127 127),Z560,Z560⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6410,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2554 113),(R Z7644 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3879⟩,⟨⟨Z922,(R (R Z5607 u63 63) u127 127),Z922,Z922⟩,⟨(R u44 Z1820 44),Z6677,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2846,(R Z7814 u64 64),Z2846,Z2846⟩,Z4442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4690 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z980,(R Z5675 u102 102),Z980,Z980⟩,⟨(R u45 Z1873 45),(R (R (R Z6787 u16 16) u68 68) u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u62 Z2953 62)⟩,⟨⟨Z247,Z5060,Z247,Z247⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z5958 u68 68),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u44 Z2197 44),Z7007,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3375⟩,⟨⟨Z492,(R Z5280 u102 102),Z492,Z492⟩,⟨Z1440,Z6218,Z1440,Z1440⟩,⟨(R u45 Z2397 45),(R (R Z7444 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3649⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R Z5467 u100 100),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1593 93),(R Z6481 u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2613 113),(R (R Z7681 u64 64) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4812 u8 8) u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1070 93),(R (R Z5717 u102 102) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1990,(R (R Z6824 u68 68) u88 88),Z1990,Z1990⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z300,(R Z5118 u102 102),Z300,Z300⟩,⟨Z1330,(R Z6012 u68 68),Z1330,Z1330⟩,⟨(R u60 (R u44 Z2250 44) 60),(R (R Z7191 u16 16) u80 80),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,Z3465⟩,⟨⟨Z511,(R (R Z5330 u20 20) u100 100),Z511,Z511⟩,⟨(R u29 Z1474 29),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2507 113),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3758⟩,⟨⟨(R Z719 u80 80),(R (R Z5502 u63 63) u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6550,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2713 113),(R Z7740 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4258 u20 20)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4888 u8 8) u63 63) u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1138,(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),Z1138,Z1138⟩,⟨Z2044,(R Z6853 u68 68),Z2044,Z2044⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R Z349 u103 103),(R (R (R Z5171 u63 63) u103 103) u127 127),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1360,Z6062,Z1360,Z1360⟩,⟨(R u109 Z2315 109),(R (R Z7299 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3538⟩,⟨⟨Z544,(R (R Z5375 u20 20) u100 100),Z544,Z544⟩,⟨(R u93 Z1497 93),Z6358,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2525 49),(R Z7560 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3830⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6596,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z7785,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩,(R Z4356 u120 120)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z5001 u63 63) u127 127),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1171,(R (R Z5807 u102 102) u120 120),Z1171,Z1171⟩,⟨(R u44 Z2152 44),(R (R Z6880 u64 64) u68 68),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3320⟩,⟨⟨(R u65 Z447 65),(R Z5238 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1406,Z6138,Z1406,Z1406⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7413 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3594⟩,⟨⟨Z564,(R Z5433 u100 100),Z564,Z564⟩,⟨(R u93 Z1529 93),Z6418,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2558 113),(R Z7649 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z4002 u8 8)⟩,⟨⟨Z930,(R Z5618 u102 102),Z930,Z930⟩,⟨Z1824,Z6696,Z1824,Z1824⟩,⟨Z2853,(R Z7841 u64 64),Z2853,Z2853⟩,(R (R Z4510 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4719 u63 63) u120 120) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z988,Z5688,Z988,Z988⟩,⟨Z1937,(R (R (R Z6791 u16 16) u68 68) u80 80),Z1937,Z1937⟩,(R u60 Z2962 60)⟩,⟨⟨Z275,(R Z5075 u20 20),Z275,Z275⟩,⟨(R u29 Z1255 29),(R Z5976 u68 68),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2230,(R (R Z7053 u16 16) u80 80),Z2230,Z2230⟩,Z3412⟩,⟨⟨Z499,(R (R Z5297 u63 63) u127 127),Z499,Z499⟩,⟨Z1445,(R Z6246 u88 88),Z1445,Z1445⟩,⟨Z2435,(R (R Z7449 u16 16) u80 80),Z2435,Z2435⟩,Z3679⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5475 u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6489 u64 64) u88 88),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2617 113),(R (R Z7686 u64 64) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4136⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4831 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1083 93),(R Z5727 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1998,(R (R (R Z6828 u64 64) u68 68) u88 88),Z1998,Z1998⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z317,(R Z5140 u103 103),Z317,Z317⟩,⟨Z1344,(R Z6020 u68 68),Z1344,Z1344⟩,⟨(R u60 (R u44 Z2254 44) 60),(R (R Z7200 u16 16) u80 80),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,Z3491⟩,⟨⟨Z522,(R (R (R Z5339 u20 20) u63 63) u127 127),Z522,Z522⟩,⟨(R u93 Z1485 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2511 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3764⟩,⟨⟨(R Z745 u16 16),Z5516,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6558,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2734,Z7746,Z2734,Z2734⟩,(R (R Z4298 u20 20) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4911 u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1143 u88 88),(R (R Z5775 u100 100) u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2083,(R Z6858 u68 68),Z2083,Z2083⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨Z383,(R (R Z5182 u63 63) u127 127),Z383,Z383⟩,⟨Z1374,Z6082,Z1374,Z1374⟩,⟨(R u109 Z2319 109),(R (R Z7304 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3545⟩,⟨⟨Z548,(R (R (R (R Z5381 u20 20) u63 63) u100 100) u127 127),Z548,Z548⟩,⟨(R u29 Z1501 29),Z6368,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2530 49),(R Z7568 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3866⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5572,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1788,Z6656,Z1788,Z1788⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z7790 u64 64),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,(R Z4384 u100 100)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R Z5016 u100 100),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1190,(R (R (R Z5822 u63 63) u103 103) u127 127),Z1190,Z1190⟩,⟨Z2171,(R (R Z6936 u16 16) u80 80),Z2171,Z2171⟩,Z3333⟩,⟨⟨Z460,(R (R Z5246 u63 63) u127 127),Z460,Z460⟩,⟨Z1411,Z6162,Z1411,Z1411⟩,⟨(R u45 Z2336 45),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3617⟩,⟨⟨Z573,(R Z5439 u120 120),Z573,Z573⟩,⟨Z1553,Z6438,Z1553,Z1553⟩,⟨(R u49 Z2578 49),(R Z7654 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R (R Z4035 u8 8) u120 120)⟩,⟨⟨Z934,(R Z5627 u103 103),Z934,Z934⟩,⟨Z1828,(R (R Z6736 u68 68) u88 88),Z1828,Z1828⟩,⟨(R Z2865 u64 64),(R Z7851 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩,(R (R Z4556 u100 100) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4775 u8 8) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1030,(R (R Z5697 u63 63) u127 127),Z1030,Z1030⟩,⟨Z1945,(R (R Z6806 u68 68) u88 88),Z1945,Z1945⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z285,(R (R (R Z5087 u20 20) u63 63) u127 127),Z285,Z285⟩,⟨Z1304,(R Z5986 u68 68),Z1304,Z1304⟩,⟨(R Z2238 u108 108),(R (R Z7080 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3451⟩,⟨⟨Z503,(R (R (R Z5309 u63 63) u120 120) u127 127),Z503,Z503⟩,⟨Z1453,Z6262,Z1453,Z1453⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7453 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3691⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5484 u103 103) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1639,Z6518,Z1639,Z1639⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z7730,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩,(R (R Z4187 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4858 u8 8) u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1106,(R (R Z5737 u63 63) u127 127),Z1106,Z1106⟩,⟨Z2031,(R Z6843 u68 68),Z2031,Z2031⟩,(R u60 Z3056 60)⟩,⟨⟨Z328,(R (R Z5153 u100 100) u120 120),Z328,Z328⟩,⟨Z1349,Z6030,Z1349,Z1349⟩,⟨(R u60 (R u44 Z2261 44) 60),(R Z7291 u64 64),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,Z3500⟩,⟨⟨Z529,(R Z5347 u20 20),Z529,Z529⟩,⟨(R u93 Z1489 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2515 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3794⟩,⟨⟨Z750,(R (R Z5531 u63 63) u127 127),Z750,Z750⟩,⟨Z1725,Z6570,Z1725,Z1725⟩,⟨Z2750,(R Z7762 u64 64),Z2750,Z2750⟩,Z4318⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4939 u20 20),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1148,(R (R Z5791 u102 102) u103 103),Z1148,Z1148⟩,⟨(R u109 Z2115 109),(R Z6869 u68 68),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R (R (R Z3311 u120 120) u124 124) u126 126) u127 127)⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u88 88),(R (R Z5199 u20 20) u102 102),(R (R (R Z404 u68 68) u80 80) u88 88),(R (R (R Z404 u68 68) u80 80) u88 88)⟩,⟨Z1383,Z6106,Z1383,Z1383⟩,⟨(R u109 Z2323 109),(R (R Z7401 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3564⟩,⟨⟨Z555,(R Z5398 u20 20),Z555,Z555⟩,⟨(R u29 Z1505 29),Z6388,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2550 113),Z7597,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3875⟩,⟨⟨(R Z907 u20 20),(R (R (R Z5583 u63 63) u120 120) u127 127),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6666,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z7807 u64 64),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,(R Z4406 u120 120)⟩⟩,⟨⟨⟨Z218,(R (R (R Z5035 u63 63) u103 103) u127 127),Z218,Z218⟩,⟨(R Z1197 u88 88),(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2182,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2182,Z2182⟩,Z3351⟩,⟨⟨Z475,Z5263,Z475,Z475⟩,⟨Z1416,Z6182,Z1416,Z1416⟩,⟨(R u109 Z2356 109),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3632⟩,⟨⟨(R u44 Z580 44),(R Z5450 u120 120),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1564 29),(R Z6456 u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2589 49),(R Z7658 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z4062⟩,⟨⟨(R Z959 u20 20),Z5638,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u44 Z1832 44),(R (R (R Z6764 u16 16) u68 68) u80 80),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u113 Z2927 113),(R (R (R Z4588 u63 63) u100 100) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4659 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z971,(R (R Z5662 u63 63) u127 127),Z971,Z971⟩,⟨Z1837,(R (R (R Z6783 u16 16) u68 68) u80 80),Z1837,Z1837⟩,Z2942⟩,⟨⟨(R u65 Z233 65),(R (R Z5046 u63 63) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1205,(R (R (R Z5859 u63 63) u120 120) u127 127),Z1205,Z1205⟩,⟨Z2187,Z6999,Z2187,Z2187⟩,Z3359⟩,⟨⟨Z488,(R Z5270 u100 100),Z488,Z488⟩,⟨(R u60 Z1426 60),Z6202,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2386 45),(R (R Z7441 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3642⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R (R Z5463 u63 63) u127 127),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1582 93),(R Z6474 u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2604 113),(R Z7674 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4094⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4804 u8 8) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1041 u68 68) u88 88),(R Z5711 u100 100),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨Z1983,(R (R Z6820 u68 68) u88 88),Z1983,Z1983⟩,(R u60 Z3003 60)⟩,⟨⟨(R Z297 u102 102),(R Z5111 u120 120),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1327,(R Z5998 u68 68),Z1327,Z1327⟩,⟨(R u44 Z2246 44),(R Z7169 u64 64),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3462⟩,⟨⟨Z508,(R Z5322 u20 20),Z508,Z508⟩,⟨(R u29 Z1468 29),(R (R Z6294 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2497 49),(R (R Z7462 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3739⟩,⟨⟨Z696,(R Z5495 u120 120),Z696,Z696⟩,⟨(R (R Z1657 u80 80) u88 88),Z6538,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z7737,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩,(R (R Z4250 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R (R Z4872 u8 8) u102 102) u120 120),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1119,(R (R (R Z5757 u100 100) u102 102) u120 120),Z1119,Z1119⟩,⟨Z2038,(R Z6850 u68 68),Z2038,Z2038⟩,(R u60 Z3067 60)⟩,⟨⟨Z340,(R (R Z5161 u102 102) u120 120),Z340,Z340⟩,⟨Z1357,Z6050,Z1357,Z1357⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7296 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3531⟩,⟨⟨Z541,(R Z5368 u20 20),Z541,Z541⟩,⟨(R u93 Z1494 93),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2522,(R Z7503 u88 88),Z2522,Z2522⟩,Z3823⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5554 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1758,Z6590,Z1758,Z1758⟩,⟨(R (R Z2783 u102 102) u120 120),Z7774,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,(R Z4340 u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4978 u63 63) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1160,(R (R (R Z5801 u63 63) u102 102) u127 127),Z1160,Z1160⟩,⟨Z2136,(R Z6875 u68 68),Z2136,Z2136⟩,Z3317⟩,⟨⟨(R u65 Z440 65),(R (R Z5221 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1395,Z6126,Z1395,Z1395⟩,⟨Z2329,(R (R Z7409 u16 16) u80 80),Z2329,Z2329⟩,Z3575⟩,⟨⟨Z561,(R (R (R (R Z5414 u20 20) u63 63) u120 120) u127 127),Z561,Z561⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6412,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2555 113),(R Z7646 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3881⟩,⟨⟨Z923,(R Z5610 u100 100),Z923,Z923⟩,⟨Z1821,Z6690,Z1821,Z1821⟩,⟨Z2847,(R Z7836 u64 64),Z2847,Z2847⟩,(R (R Z4466 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4691 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z984,(R (R (R Z5679 u63 63) u102 102) u127 127),Z984,Z984⟩,⟨(R u45 Z1886 45),(R (R (R Z6788 u16 16) u68 68) u80 80),(R u45 Z1886 45),(R u45 Z1886 45)⟩,(R u62 (R u60 Z2958 60) 62)⟩,⟨⟨Z267,(R Z5065 u103 103),Z267,Z267⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z5962 u68 68),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u44 Z2198 44),Z7011,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3382⟩,⟨⟨Z496,(R (R (R Z5284 u63 63) u102 102) u127 127),Z496,Z496⟩,⟨Z1441,(R (R Z6234 u16 16) u80 80),Z1441,Z1441⟩,⟨(R u109 Z2409 109),(R (R Z7445 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3651⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),(R (R Z5469 u100 100) u120 120),(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨Z1606,(R Z6484 u88 88),Z1606,Z1606⟩,⟨(R u113 Z2614 113),(R Z7683 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z4126 u20 20)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4817 u8 8) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1076 93),(R Z5719 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1994,(R (R Z6825 u68 68) u88 88),Z1994,Z1994⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z314,(R Z5123 u120 120),Z314,Z314⟩,⟨Z1335,(R Z6014 u68 68),Z1335,Z1335⟩,⟨(R u44 Z2251 44),(R (R Z7192 u16 16) u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3467⟩,⟨⟨Z512,(R (R Z5332 u20 20) u103 103),Z512,Z512⟩,⟨(R u29 Z1477 29),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2508 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3759⟩,⟨⟨(R Z720 u80 80),(R (R (R Z5505 u63 63) u120 120) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6552,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2714 113),Z7742,(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4262 u20 20)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4893 u8 8) u63 63) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1139,(R Z5769 u100 100),Z1139,Z1139⟩,⟨(R Z2056 u8 8),(R Z6854 u68 68),(R Z2056 u8 8),(R Z2056 u8 8)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z350 u103 103),(R Z5174 u120 120),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1362,Z6066,Z1362,Z1362⟩,⟨(R u109 Z2316 109),(R (R Z7301 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3540⟩,⟨⟨Z545,(R (R Z5376 u20 20) u100 100),Z545,Z545⟩,⟨(R u93 Z1498 93),Z6362,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2526 49),(R Z7563 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3854⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5566,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1762 u100 100),Z6606,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2787,(R Z7786 u64 64),Z2787,Z2787⟩,(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z5006,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1172,(R (R (R Z5810 u63 63) u102 102) u127 127),Z1172,Z1172⟩,⟨Z2156,(R (R Z6883 u64 64) u68 68),Z2156,Z2156⟩,Z3321⟩,⟨⟨(R u65 Z452 65),(R Z5239 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1407,Z6146,Z1407,Z1407⟩,⟨(R u45 Z2333 45),(R (R Z7419 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3613⟩,⟨⟨Z565,(R Z5434 u102 102),Z565,Z565⟩,⟨(R u93 Z1531 93),Z6426,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2575,(R Z7650 u88 88),Z2575,Z2575⟩,(R (R Z4011 u8 8) u100 100)⟩,⟨⟨Z931,(R Z5620 u102 102),Z931,Z931⟩,⟨Z1825,(R (R Z6719 u68 68) u88 88),Z1825,Z1825⟩,⟨Z2856,(R Z7842 u64 64),Z2856,Z2856⟩,(R Z4538 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4750 u8 8) u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1017,(R Z5689 u120 120),Z1017,Z1017⟩,⟨Z1940,(R (R (R (R Z6792 u16 16) u64 64) u68 68) u80 80),Z1940,Z1940⟩,(R u62 Z2964 62)⟩,⟨⟨Z276,(R (R Z5078 u20 20) u100 100),Z276,Z276⟩,⟨(R u93 Z1281 93),(R Z5980 u68 68),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2235,(R (R Z7069 u16 16) u80 80),Z2235,Z2235⟩,Z3413⟩,⟨⟨Z500,Z5298,Z500,Z500⟩,⟨Z1447,Z6254,Z1447,Z1447⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7450 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3680⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z5476 u102 102),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6494,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2628,(R (R Z7687 u64 64) u88 88),Z2628,Z2628⟩,Z4138⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4837 u8 8) u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1091,(R (R Z5728 u103 103) u120 120),Z1091,Z1091⟩,⟨Z1999,(R Z6839 u68 68),Z1999,Z1999⟩,(R Z3051 u127 127)⟩,⟨⟨Z320,(R (R Z5147 u63 63) u127 127),Z320,Z320⟩,⟨Z1345,(R Z6022 u68 68),Z1345,Z1345⟩,⟨(R u60 (R u44 Z2256 44) 60),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,Z3495⟩,⟨⟨Z524,(R (R Z5342 u20 20) u100 100),Z524,Z524⟩,⟨(R u93 Z1486 93),(R (R Z6316 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2512 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3765⟩,⟨⟨(R Z746 u16 16),(R Z5517 u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6560,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u62 Z2736 62),Z7754,(R u62 Z2736 62),(R u62 Z2736 62)⟩,(R (R (R Z4310 u20 20) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4920 u63 63) u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1144 u88 88),(R (R (R Z5778 u63 63) u100 100) u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z2084 45),(R Z6859 u68 68),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),(R (R Z5186 u63 63) u127 127),(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1377,Z6086,Z1377,Z1377⟩,⟨(R u109 Z2320 109),(R (R Z7305 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3546⟩,⟨⟨Z550,(R (R Z5385 u20 20) u102 102),Z550,Z550⟩,⟨(R u29 Z1502 29),Z6378,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2531 49),(R Z7569 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3868⟩,⟨⟨Z883,(R (R Z5576 u63 63) u127 127),Z883,Z883⟩,⟨Z1789,Z6658,Z1789,Z1789⟩,⟨(R (R Z2835 u120 120) u127 127),Z7792,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩,(R Z4388 u102 102)⟩⟩,⟨⟨⟨Z194,(R (R Z5017 u100 100) u120 120),Z194,Z194⟩,⟨Z1193,(R (R Z5824 u103 103) u120 120),Z1193,Z1193⟩,⟨Z2172,(R (R Z6938 u16 16) u80 80),Z2172,Z2172⟩,Z3335⟩,⟨⟨Z465,(R Z5248 u100 100),Z465,Z465⟩,⟨Z1412,Z6170,Z1412,Z1412⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3618⟩,⟨⟨(R u44 Z574 44),(R (R Z5442 u63 63) u127 127),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1554 29),Z6442,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2579 49),(R Z7655 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R (R (R Z4046 u8 8) u63 63) u127 127)⟩,⟨⟨Z936,(R (R (R Z5631 u63 63) u103 103) u127 127),Z936,Z936⟩,⟨(R u44 Z1829 44),(R Z6743 u68 68),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2866 u64 64),(R Z7852 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩,(R (R Z4559 u100 100) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4783 u8 8) u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1036 u68 68) u88 88),(R (R Z5701 u63 63) u127 127),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z1946,(R Z6808 u68 68),Z1946,Z1946⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z287,(R Z5093 u102 102),Z287,Z287⟩,⟨Z1307,(R Z5990 u68 68),Z1307,Z1307⟩,⟨(R Z2239 u108 108),(R Z7106 u64 64),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3452⟩,⟨⟨Z504,(R Z5313 u20 20),Z504,Z504⟩,⟨Z1456,Z6270,Z1456,Z1456⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7455 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3713⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1645,Z6528,Z1645,Z1645⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7732 u64 64),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4859 u8 8) u100 100) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1107,(R Z5739 u120 120),Z1107,Z1107⟩,⟨Z2032,(R Z6844 u68 68),Z2032,Z2032⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨Z329,(R (R (R Z5156 u63 63) u100 100) u127 127),Z329,Z329⟩,⟨Z1353,Z6034,Z1353,Z1353⟩,⟨(R u60 (R u44 Z2262 44) 60),(R Z7292 u64 64),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,Z3505⟩,⟨⟨Z531,(R (R (R Z5351 u20 20) u63 63) u127 127),Z531,Z531⟩,⟨(R u93 Z1490 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2516 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3799⟩,⟨⟨(R Z771 u80 80),Z5537,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1729,Z6578,Z1729,Z1729⟩,⟨(R u62 Z2754 62),(R Z7765 u64 64),(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z4326⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4948 u20 20) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1149,(R (R (R Z5792 u102 102) u103 103) u120 120),Z1149,Z1149⟩,⟨(R u109 Z2116 109),(R Z6870 u68 68),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R (R (R Z3312 u120 120) u124 124) u126 126) u127 127)⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u88 88),(R (R (R Z5207 u20 20) u63 63) u127 127),(R (R (R Z405 u68 68) u80 80) u88 88),(R (R (R Z405 u68 68) u80 80) u88 88)⟩,⟨Z1388,(R (R Z6110 u16 16) u80 80),Z1388,Z1388⟩,⟨(R u109 Z2324 109),(R (R Z7402 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3566⟩,⟨⟨Z556,(R (R Z5404 u20 20) u120 120),Z556,Z556⟩,⟨(R u29 Z1506 29),Z6390,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2551 113),(R Z7629 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3876⟩,⟨⟨Z908,(R Z5589 u102 102),Z908,Z908⟩,⟨(R (R Z1814 u100 100) u103 103),Z6668,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2841,(R Z7811 u64 64),Z2841,Z2841⟩,(R Z4407 u120 120)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5037,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1198 u88 88),(R (R Z5842 u63 63) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2183 u108 108),Z6950,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3352⟩,⟨⟨Z476,(R Z5264 u120 120),Z476,Z476⟩,⟨(R u60 Z1417 60),(R Z6186 u88 88),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2359 109),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3633⟩,⟨⟨(R u44 Z581 44),(R (R Z5453 u63 63) u127 127),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1565 29),(R Z6458 u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2590 49),(R (R Z7659 u64 64) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z4066⟩,⟨⟨(R Z960 u20 20),(R (R Z5642 u63 63) u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u44 Z1833 44),(R Z6774 u68 68),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u113 Z2928 113),(R (R Z4589 u102 102) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4670 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z972,(R Z5666 u100 100),Z972,Z972⟩,⟨(R u44 Z1838 44),(R (R (R Z6784 u16 16) u68 68) u80 80),(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z2946⟩,⟨⟨(R u65 Z239 65),(R (R Z5050 u63 63) u127 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1210,(R (R (R Z5865 u63 63) u120 120) u127 127),Z1210,Z1210⟩,⟨(R Z2188 u108 108),Z7004,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3366⟩,⟨⟨Z489,(R Z5271 u100 100),Z489,Z489⟩,⟨(R u60 Z1429 60),Z6210,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2393 45),(R (R Z7442 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3644⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z5464 u100 100) u102 102),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1590 93),(R Z6478 u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2605 113),(R (R Z7677 u64 64) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R Z4106 u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4806 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1044 29),(R (R Z5713 u100 100) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1984,(R (R Z6821 u68 68) u88 88),Z1984,Z1984⟩,(R u60 Z3009 60)⟩,⟨⟨(R Z298 u102 102),(R (R Z5114 u63 63) u127 127),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1328,(R Z6008 u68 68),Z1328,Z1328⟩,⟨(R u44 Z2247 44),(R Z7172 u64 64),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3463⟩,⟨⟨Z509,(R (R Z5323 u20 20) u120 120),Z509,Z509⟩,⟨(R u29 Z1470 29),(R (R Z6298 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2505 49),(R (R Z7463 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3741⟩,⟨⟨Z714,(R (R Z5498 u63 63) u127 127),Z714,Z714⟩,⟨(R (R Z1658 u80 80) u88 88),Z6546,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2682 49),Z7738,(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z4875 u8 8) u63 63) u102 102) u127 127),Z88,Z88⟩,⟨Z1128,(R (R (R (R Z5760 u63 63) u100 100) u102 102) u127 127),Z1128,Z1128⟩,⟨Z2041,(R Z6851 u68 68),Z2041,Z2041⟩,(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨Z347,(R (R (R Z5164 u63 63) u102 102) u127 127),Z347,Z347⟩,⟨Z1358,(R Z6054 u88 88),Z1358,Z1358⟩,⟨(R u109 Z2313 109),(R (R Z7297 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3534⟩,⟨⟨Z542,(R (R Z5369 u20 20) u120 120),Z542,Z542⟩,⟨(R u93 Z1495 93),Z6350,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2523 49),Z7522,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3827⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5558 u63 63) u102 102) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6592,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),Z7782,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩,Z4342⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4981 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1165,(R (R Z5803 u102 102) u120 120),Z1165,Z1165⟩,⟨(R u44 Z2150 44),(R (R Z6877 u64 64) u68 68),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3318⟩,⟨⟨(R u65 Z441 65),(R (R Z5234 u63 63) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1396,Z6130,Z1396,Z1396⟩,⟨(R u45 Z2330 45),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3589⟩,⟨⟨Z562,(R Z5422 u102 102),Z562,Z562⟩,⟨(R u93 Z1527 93),Z6414,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2556 113),(R Z7647 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R (R Z3986 u8 8) u20 20)⟩,⟨⟨Z924,(R (R Z5613 u100 100) u120 120),Z924,Z924⟩,⟨Z1822,Z6692,Z1822,Z1822⟩,⟨Z2850,(R Z7839 u64 64),Z2850,Z2850⟩,(R (R Z4467 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4707 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z985,(R (R (R Z5686 u63 63) u103 103) u127 127),Z985,Z985⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R (R Z6789 u16 16) u68 68) u80 80),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,(R u62 (R u60 Z2959 60) 62)⟩,⟨⟨(R Z268 u8 8),Z5068,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R (R Z5970 u16 16) u68 68) u80 80),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2204,Z7028,Z2204,Z2204⟩,Z3385⟩,⟨⟨Z497,(R Z5285 u103 103),Z497,Z497⟩,⟨Z1442,Z6238,Z1442,Z1442⟩,⟨(R u109 Z2412 109),(R (R Z7447 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3675⟩,⟨⟨Z618,(R (R (R Z5472 u63 63) u100 100) u127 127),Z618,Z618⟩,⟨(R Z1627 u16 16),(R Z6486 u88 88),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2615 113),(R (R Z7684 u64 64) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4818 u8 8) u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1077 93),(R Z5720 u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1995,(R (R Z6826 u68 68) u88 88),Z1995,Z1995⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z315,(R (R Z5126 u63 63) u127 127),Z315,Z315⟩,⟨Z1336,(R Z6016 u68 68),Z1336,Z1336⟩,⟨(R u60 (R u44 Z2252 44) 60),(R (R Z7197 u16 16) u80 80),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,Z3488⟩,⟨⟨Z518,(R Z5335 u20 20),Z518,Z518⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z6306 u16 16) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2509 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3762⟩,⟨⟨(R Z721 u80 80),(R Z5512 u102 102),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6554,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2719 113),Z7744,(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4265 u20 20)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4897 u8 8) u63 63) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1140,(R (R Z5770 u100 100) u120 120),Z1140,Z1140⟩,⟨(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120),(R (R Z6855 u64 64) u68 68),(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120),(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z351 u103 103),(R (R Z5177 u63 63) u127 127),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1368,Z6070,Z1368,Z1368⟩,⟨(R u109 Z2317 109),(R (R Z7302 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3542⟩,⟨⟨Z546,(R (R Z5377 u20 20) u100 100),Z546,Z546⟩,⟨(R u93 Z1499 93),Z6364,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2528 49),(R Z7565 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3860⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5568 u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1765,Z6614,Z1765,Z1765⟩,⟨Z2794,Z7787,Z2794,Z2794⟩,Z4374⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5011 u63 63) u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1173,(R (R (R (R Z5813 u63 63) u102 102) u120 120) u127 127),Z1173,Z1173⟩,⟨Z2161,(R (R Z6932 u16 16) u80 80),Z2161,Z2161⟩,Z3323⟩,⟨⟨Z455,Z5240,Z455,Z455⟩,⟨Z1408,Z6154,Z1408,Z1408⟩,⟨(R u45 Z2334 45),(R (R Z7420 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3614⟩,⟨⟨Z567,Z5436,Z567,Z567⟩,⟨(R u93 Z1532 93),Z6430,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2576 49),(R (R Z7651 u64 64) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R (R Z4013 u8 8) u102 102)⟩,⟨⟨Z932,(R (R Z5621 u102 102) u120 120),Z932,Z932⟩,⟨(R u44 Z1826 44),(R Z6728 u68 68),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2859,Z7843,Z2859,Z2859⟩,(R (R Z4550 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4767 u8 8) u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1019,(R (R Z5692 u63 63) u127 127),Z1019,Z1019⟩,⟨Z1941,(R Z6797 u68 68),Z1941,Z1941⟩,(R u62 Z2965 62)⟩,⟨⟨Z281,(R Z5081 u20 20),Z281,Z281⟩,⟨(R u93 Z1286 93),(R (R Z5982 u68 68) u88 88),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2236 u108 108),(R (R (R Z7070 u16 16) u80 80) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3417⟩,⟨⟨Z501,(R (R Z5302 u63 63) u127 127),Z501,Z501⟩,⟨Z1450,Z6256,Z1450,Z1450⟩,⟨Z2469,(R (R Z7451 u16 16) u80 80),Z2469,Z2469⟩,Z3684⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z5480 u63 63) u102 102) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6498,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u60 Z2645 60),Z7720,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z4162⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4840 u8 8) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,(R (R (R Z5731 u63 63) u103 103) u127 127),Z1095,Z1095⟩,⟨Z2001,(R Z6840 u68 68),Z2001,Z2001⟩,(R u60 Z3054 60)⟩,⟨⟨(R Z321 u8 8),(R (R Z5148 u100 100) u102 102),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1347,(R Z6024 u68 68),Z1347,Z1347⟩,⟨(R u60 (R u44 Z2258 44) 60),Z7283,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,Z3496⟩,⟨⟨Z525,(R (R Z5343 u20 20) u102 102),Z525,Z525⟩,⟨(R u93 Z1487 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2513 113),(R (R Z7480 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3774⟩,⟨⟨(R Z747 u16 16),(R (R Z5520 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1712,Z6562,Z1712,Z1712⟩,⟨(R u62 Z2748 62),Z7755,(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z4314⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4932,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1145 u88 88),(R (R (R Z5782 u63 63) u100 100) u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z2090 45),(R Z6860 u68 68),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R (R (R Z5189 u63 63) u120 120) u127 127),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1380,Z6090,Z1380,Z1380⟩,⟨(R u109 Z2321 109),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3547⟩,⟨⟨Z551,(R (R (R (R Z5389 u20 20) u63 63) u102 102) u127 127),Z551,Z551⟩,⟨(R u29 Z1503 29),Z6382,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2532 49),(R (R Z7577 u64 64) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3873⟩,⟨⟨(R Z904 u20 20),(R Z5577 u120 120),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1811,Z6662,Z1811,Z1811⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7793 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z4402⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z5020 u63 63) u100 100) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1195 u88 88),(R (R (R Z5827 u63 63) u103 103) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2179,(R (R Z6941 u16 16) u80 80),Z2179,Z2179⟩,Z3337⟩,⟨⟨Z471,(R Z5250 u103 103),Z471,Z471⟩,⟨Z1413,(R (R Z6174 u16 16) u80 80),Z1413,Z1413⟩,⟨(R u45 Z2338 45),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3619⟩,⟨⟨(R u44 Z575 44),(R Z5444 u100 100),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1555 29),Z6444,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2587 49),(R Z7656 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z4050⟩,⟨⟨Z955,Z5633,Z955,Z955⟩,⟨Z1830,(R Z6745 u68 68),Z1830,Z1830⟩,Z2893,(R (R Z4575 u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4785 u8 8) u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1037 u88 88),(R (R (R Z5704 u63 63) u120 120) u127 127),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1947,(R Z6810 u68 68),Z1947,Z1947⟩,(R Z2996 u124 124)⟩,⟨⟨Z290,(R (R Z5101 u63 63) u127 127),Z290,Z290⟩,⟨Z1317,(R Z5992 u68 68),Z1317,Z1317⟩,⟨(R Z2240 u108 108),(R Z7108 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3456⟩,⟨⟨Z505,(R (R Z5317 u20 20) u100 100),Z505,Z505⟩,⟨(R Z1461 u124 124),Z6278,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z7456 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3733⟩,⟨⟨Z671,Z5489,Z671,Z671⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6532 u64 64),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2677 u100 100) u120 120),Z7733,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩,Z4202⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4861 u8 8) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,(R (R Z5742 u63 63) u127 127),Z1108,Z1108⟩,⟨Z2033,(R Z6845 u68 68),Z2033,Z2033⟩,(R u60 Z3061 60)⟩,⟨⟨Z331,(R (R Z5157 u102 102) u103 103),Z331,Z331⟩,⟨Z1354,Z6038,Z1354,Z1354⟩,⟨(R u45 Z2297 45),(R (R Z7293 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3506⟩,⟨⟨Z535,(R (R Z5353 u20 20) u100 100),Z535,Z535⟩,⟨(R u93 Z1491 93),(R (R Z6340 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2517 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3800⟩,⟨⟨(R Z772 u80 80),(R Z5538 u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1735,Z6582,Z1735,Z1735⟩,⟨Z2757,Z7771,Z2757,Z2757⟩,(R Z4332 u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4951 u20 20) u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1154,(R (R (R (R Z5795 u63 63) u102 102) u103 103) u127 127),Z1154,Z1154⟩,⟨(R u109 Z2121 109),(R Z6872 u68 68),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R (R Z3313 u124 124) u126 126) u127 127)⟩,⟨⟨(R u1 Z408 1),Z5209,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1389,Z6114,Z1389,Z1389⟩,⟨(R u109 Z2325 109),(R (R Z7403 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3569⟩,⟨⟨Z557,(R (R (R Z5407 u20 20) u63 63) u127 127),Z557,Z557⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6394,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2552 113),(R Z7632 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3877⟩,⟨⟨Z920,Z5593,Z920,Z920⟩,⟨(R Z1817 u103 103),Z6674,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2843,Z7812,Z2843,Z2843⟩,(R (R Z4418 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5038 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1199 u88 88),(R (R Z5846 u63 63) u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2184 u108 108),(R Z6973 u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3353⟩,⟨⟨Z478,(R (R Z5267 u63 63) u127 127),Z478,Z478⟩,⟨Z1419,Z6190,Z1419,Z1419⟩,⟨(R u109 Z2362 109),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3635⟩,⟨⟨(R u44 Z585 44),(R Z5454 u100 100),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1567 29),(R Z6460 u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2591 49),(R Z7662 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z4070⟩,⟨⟨Z967,(R (R Z5646 u63 63) u127 127),Z967,Z967⟩,⟨Z1834,(R (R (R Z6779 u16 16) u68 68) u80 80),Z1834,Z1834⟩,(R u113 Z2933 113),(R Z4594 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22181 ok22181)
