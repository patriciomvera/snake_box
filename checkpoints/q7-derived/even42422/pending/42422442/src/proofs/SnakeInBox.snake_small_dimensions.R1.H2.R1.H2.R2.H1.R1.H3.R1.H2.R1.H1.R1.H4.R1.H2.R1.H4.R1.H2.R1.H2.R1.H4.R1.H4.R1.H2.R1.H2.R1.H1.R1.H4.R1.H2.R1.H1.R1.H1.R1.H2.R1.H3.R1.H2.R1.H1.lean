import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s27916 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 100066497314860) (lf 155653) (lf 155653)) (node (lf 131403519221903) (lf 1144037459110920236) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082829) (lf 891813891691561016) (lf 114912724082829) (lf 114912724082829)) (node (lf 1657385143260479568) (lf 1062950674377408544) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10537246853) (lf 7379400274593406222360) (lf 10537246853) (lf 10537246853)) (node (lf 1499191) (lf 8265060189303468556360) (lf 1499191) (lf 1499191)) (node (lf 5839052823) (lf 738667307118723080) (lf 5839052823) (lf 5839052823)) (node (lf 14093884496544902398014) (lf 1153049058962374692) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 118207768879239) (lf 139648446742556) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564827) (lf 1044920335097200652) (lf 1564827) (lf 1564827)) (node (lf 14832738461) (lf 140749836845064) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 1153035866164822072) (lf 3350935) (lf 3350935))) (node (node (lf 3557072901) (lf 139650191573046) (lf 3557072901) (lf 3557072901)) (node (lf 97926681079912863791333380) (lf 130852286480416) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986864231) (lf 1153011674492731412) (lf 7986864231) (lf 7986864231)) (lf 3359103))) (node (node (node (lf 7158066364012550996100) (lf 963877534721294388) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 401455) (lf 963865986091106350) (lf 401455) (lf 401455)) (node (lf 5436399631) (lf 1044942876092203076) (lf 5436399631) (lf 5436399631)) (node (lf 16443547861) (lf 1044949469739221024) (lf 16443547861) (lf 16443547861))) (node (node (lf 13960085646) (lf 139648178307096) (lf 13960085646) (lf 13960085646)) (node (lf 101717107859607) (lf 1008918475039309900) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510272585) (lf 828744798566531080) (lf 6510272585) (lf 6510272585)) (node (lf 3195139) (lf 8707691956389057855526) (lf 3195139) (lf 3195139))) (node (node (lf 2214797335) (lf 864776898684125212) (lf 2214797335) (lf 2214797335)) (node (lf 4094009373) (lf 1044920335231418382) (lf 4094009373) (lf 4094009373)) (node (lf 1153045214564942032) (lf 1062977062656868360) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260743) (lf 1153049061109858372) (lf 3260743) (lf 3260743))) (node (node (lf 8486322024707295297670) (lf 123158993305676) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 1130531060825522212) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 1107967979624333334) (lf 1908841) (lf 1908841)) (lf 918841536568459288))) (node (node (node (lf 13221798021) (lf 105564056027200) (lf 13221798021) (lf 13221798021)) (node (lf 8929043885775664726162) (lf 918833288352202804) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101206733) (lf 1130534361642156102) (lf 15101206733) (lf 15101206733)) (node (lf 16577650871) (lf 6494001601647080685604) (lf 16577650871) (lf 16577650871))) (node (node (lf 83418980840614172431630340) (lf 7379508360984463310872) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362543159) (lf 90170355646472) (lf 4362543159) (lf 4362543159)) (node (lf 104576584825608356753915930) (lf 134148203479048) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3244303) (lf 8707691961886615994416) (lf 3244303) (lf 3244303))) (node (node (lf 101165338640532) (lf 13690830892) (lf 101165338640532) (lf 101165338640532)) (node (lf 17114341567) (lf 1130531059751780372) (lf 17114341567) (lf 17114341567)) (node (lf 1925351) (lf 8707691942095406694412) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 9076861048134287851600) (lf 3318163) (lf 3318163))) (node (node (lf 7046733833) (lf 95665833492524) (lf 7046733833) (lf 7046733833)) (node (lf 5436416069) (lf 1130531060959739942) (lf 5436416069) (lf 5436416069)) (node (lf 7315497005) (lf 1153022669743390742) (lf 7315497005) (lf 7315497005)) (lf 954870333855924252))) (node (node (node (lf 891803995751956615) (lf 1008922877850550356) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 134702322573461) (lf 7896161326730020814902) (lf 134702322573461) (lf 134702322573461)) (node (lf 5704818709) (lf 1108013062084804712) (lf 5704818709) (lf 5704818709)) (node (lf 135256306679992) (lf 1153018272636338212) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 117110136348821) (lf 7896125281440327368728) (lf 117110136348821) (lf 117110136348821)) (node (lf 864792845495992472) (lf 129752774836232) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810525) (lf 1044926379994693640) (lf 1810525) (lf 1810525)) (node (lf 3440941) (lf 8781587024572645507120) (lf 3440941) (lf 3440941))) (node (node (lf 990878240020267148) (lf 100067638165556) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 141300197695665) (lf 1071941933532561430) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852564517) (lf 8707538824106122330132) (lf 7852564517) (lf 7852564517)) (lf 3342709)) (node (node (lf 90671650296583557193433100) (lf 954873077803057196) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 127557309112516) (lf 1130517867491098672) (lf 127557309112516) (lf 127557309112516)) (node (lf 140203773452463) (lf 1062940778772611104) (lf 140203773452463) (lf 140203773452463)) (lf 13691543628)))) (node (node (node (node (lf 1138821) (lf 116559171977260) (lf 1138821) (lf 1138821)) (node (lf 131404458745999) (lf 9371756733043346669614) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912724033677) (lf 1130531062167699512) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657384043480219696) (lf 140749836845088) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 918820095354028164) (lf 9371648634557661675544) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 65424767508503) (lf 954873080487510088) (lf 65424767508503) (lf 65424767508503)) (node (lf 118211661586583) (lf 81366008102920) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445881521099734106334) (lf 1153051257985663012) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 819738705199775878) (lf 963856087935975452) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 2056371) (lf 1098963530625744908) (lf 2056371) (lf 2056371)) (node (lf 8523620447) (lf 1062957271447273480) (lf 8523620447) (lf 8523620447)) (node (lf 3506497) (lf 9076861034940148318264) (lf 3506497) (lf 3506497))) (node (node (lf 125356406513826) (lf 117660629778496) (lf 125356406513826) (lf 125356406513826)) (node (lf 112713432342661) (lf 747687708499165220) (lf 112713432342661) (lf 112713432342661)) (node (lf 6912794663) (lf 1153018271562596372) (lf 6912794663) (lf 6912794663)) (lf 3473791))) (node (node (node (lf 2483101701) (lf 1144013272338382900) (lf 2483101701) (lf 2483101701)) (node (lf 4362477613) (lf 7379517383576880857140) (lf 4362477613) (lf 4362477613)) (node (lf 12322920488879407022094) (lf 1071964473856475204) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 2023543) (lf 1062977062656868384) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 900803493190008856) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 9371954912317672259668) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510256153) (lf 1071939182068416520) (lf 6510256153) (lf 6510256153)) (node (lf 3318163) (lf 1153035864956862502) (lf 3318163) (lf 3318163))) (node (node (lf 18143619751945) (lf 7896125283639350624284) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953559197) (lf 1130534357884059662) (lf 12953559197) (lf 12953559197)) (node (lf 140752589668560) (lf 1099008059235991560) (lf 140752589668560) (lf 140752589668560)) (node (lf 3539277) (lf 8560226107782356140102) (lf 3539277) (lf 3539277))) (node (node (lf 7046750245) (lf 123159530176596) (lf 7046750245) (lf 7046750245)) (node (lf 963880284776317062) (lf 140748495478820) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 128108541542600) (lf 7674584207470803320854) (lf 128108541542600) (lf 128108541542600)) (lf 10940022812))) (node (node (node (lf 2617319431) (lf 963880284506996808) (lf 2617319431) (lf 2617319431)) (node (lf 64324987412517) (lf 8265105214304626065460) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430150867) (lf 1044949473161969744) (lf 14430150867) (lf 14430150867)) (node (lf 9372058511608756486326) (lf 8707610890496253411364) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 117108257235091) (lf 810731504132325400) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953542169) (lf 96767425511432) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056413) (lf 792723697592205320) (lf 2056413) (lf 2056413)) (node (lf 3277079) (lf 8560172052492199690288) (lf 3277079) (lf 3277079))) (node (node (lf 237595) (lf 1015852) (lf 237595) (lf 237595)) (node (lf 1581121) (lf 1130534358286712852) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 8781713105571002810380) (lf 1990891) (lf 1990891)) (node (lf 3514795) (lf 9076861061328427384936) (lf 3514795) (lf 3514795))) (node (node (lf 7046897673) (lf 963869282075574316) (lf 7046897673) (lf 7046897673)) (node (lf 57729259970569) (lf 1130534359494672422) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906717924) (lf 792723697592205344) (lf 15906717924) (lf 15906717924)) (lf 89620667662364))) (node (node (node (lf 11476770955) (lf 1144030866671910996) (lf 11476770955) (lf 11476770955)) (node (lf 101716973625493) (lf 7822320312737077985344) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330671253) (lf 1099008061853302892) (lf 121510330671253) (lf 121510330671253)) (node (lf 1040507) (lf 1153022670682914852) (lf 1040507) (lf 1040507))) (node (node (lf 7822230220957885309074) (lf 1008889887736987672) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 516147) (lf 134150821412872) (lf 516147) (lf 516147)) (node (lf 6510321693) (lf 828759092217905160) (lf 6510321693) (lf 6510321693)) (node (lf 3408175) (lf 8781713125362212110384) (lf 3408175) (lf 3408175))) (node (node (lf 35736342732825) (lf 116560312827956) (lf 35736342732825) (lf 35736342732825)) (node (lf 1153027620231151792) (lf 90170355646496) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638241477) (lf 792714901499150356) (lf 15638241477) (lf 15638241477)) (lf 3309943)) (node (node (lf 90673421238059478307602444) (lf 1144024264971190316) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15772246155) (lf 1062946279485440048) (lf 15772246155) (lf 15772246155)) (node (lf 139654017663150) (lf 140748628738080) (lf 139654017663150) (lf 139654017663150)) (lf 14362001443)))) (node (node (node (node (lf 1138823) (lf 10939760684) (lf 1138823) (lf 1138823)) (node (lf 8781505959783715651726) (lf 900815591307804718) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8117504253868195217548) (lf 1130534360702631992) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727329415253) (lf 1062957271447273504) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11745222791) (lf 100065759117336) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855638) (lf 9371909869724328706120) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951430) (lf 828743699054886920) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9408965512754617893054) (lf 8560081975002093977638) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 963870385950048390) (lf 783712105391308828) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548349) (lf 137998239006734) (lf 1548349) (lf 1548349)) (node (lf 15101321431) (lf 1044943972181000200) (lf 15101321431) (lf 15101321431)) (node (lf 3195205) (lf 7674737355146901635140) (lf 3195205) (lf 3195205))) (node (node (lf 1368103) (lf 112163608428616) (lf 1368103) (lf 1368103)) (node (lf 117111747289221) (lf 1130504672546062372) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257831) (lf 9076861015148939018260) (lf 15638257831) (lf 15638257831)) (lf 13087473688))) (node (node (node (lf 4630618117) (lf 1008913531129298998) (lf 4630618117) (lf 4630618117)) (node (lf 1466419) (lf 7896071253637961613364) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 140754334285892) (lf 6510223433) (lf 6510223433)) (node (lf 13798732086115580952630) (lf 1099008059235991584) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 14161207443) (lf 1008889885857513496) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 137998104625160) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549285556453179416) (lf 96760244731912) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3514795) (lf 9003074048749571244070) (lf 3514795) (lf 3514795))) (node (node (lf 3825410069) (lf 954848891231698972) (lf 3825410069) (lf 3825410069)) (node (lf 4362592311) (lf 698140415546802196) (lf 4362592311) (lf 4362592311)) (node (lf 942183) (lf 140753863868424) (lf 942183) (lf 942183)) (node (lf 3178841) (lf 1153049061244076102) (lf 3178841) (lf 3178841))) (node (node (lf 3825524745) (lf 14362312790) (lf 3825524745) (lf 3825524745)) (node (lf 1646665) (lf 828753601303609382) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 8707655918795945803798) (lf 15906726059) (lf 15906726059)) (lf 810737553593761820))) (node (node (node (lf 4764917767) (lf 1008918477656555596) (lf 4764917767) (lf 4764917767)) (node (lf 64324987297813) (lf 8265006136212335362102) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 1130534362313244752) (lf 14430134419) (lf 14430134419)) (node (lf 17249001657) (lf 7231916400593078714404) (lf 17249001657) (lf 17249001657))) (node (node (lf 86321931657349) (lf 8264961083723387158552) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107974297) (lf 107762541953032) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056415) (lf 1062939679260966920) (lf 2056415) (lf 2056415)) (node (lf 3440925) (lf 7674737344151785357360) (lf 3440925) (lf 3440925))) (node (node (lf 1286173) (lf 105564793733166) (lf 1286173) (lf 1286173)) (node (lf 11806208975238779568160) (lf 738675561106538518) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990819) (lf 1107963581577822222) (lf 1990819) (lf 1990819)) (node (lf 3244397) (lf 1153052362329145452) (lf 3244397) (lf 3244397))) (node (node (lf 15772016811) (lf 918834384642424876) (lf 15772016811) (lf 15772016811)) (node (lf 7047028745) (lf 140754334040102) (lf 7047028745) (lf 7047028745)) (node (lf 15906668748) (lf 1071946878649925664) (lf 15906668748) (lf 15906668748)) (lf 1597484))) (node (node (node (lf 1155085) (lf 123156242071648) (lf 1155085) (lf 1155085)) (node (lf 134702859460757) (lf 7822338327135587500096) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098999269653364884) (lf 1130537662861443182) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 14020088513050675347548) (lf 8707755005684329529380) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1237015) (lf 100066027552796) (lf 1237015) (lf 1237015)) (node (lf 94905178124558540946620442) (lf 17181138952) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369933) (lf 1062946276330831880) (lf 8389369933) (lf 8389369933)) (node (lf 3424565) (lf 1153055656837546032) (lf 3424565) (lf 3424565))) (node (node (lf 303139) (lf 139650057355316) (lf 303139) (lf 303139)) (node (lf 581699) (lf 96767425511456) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 1062930883167911956) (lf 15906676901) (lf 15906676901)) (lf 3219847)) (node (node (lf 91277957943850287122169894) (lf 112158508154924) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535388872717) (lf 1098975076504469552) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976881) (lf 1044931877552914464) (lf 7449976881) (lf 7449976881)) (lf 15033983072)))) (node (node (node (node (lf 1204363) (lf 864786796906020910) (lf 1204363) (lf 1204363)) (node (lf 3288719405) (lf 9371864819434403758126) (lf 3288719405) (lf 3288719405)) (node (lf 8707854109071898083468) (lf 140754334187576) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13724904574675183108148) (lf 1062958370958917664) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14027202701) (lf 116558433779736) (lf 14027202701) (lf 14027202701)) (node (lf 101717107957911) (lf 7896161338824648720460) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553853078) (lf 140747420631048) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17248821441) (lf 7231952430489609371686) (lf 17248821441) (lf 17248821441))) (node (node (lf 31337759301653) (lf 8264961085922410414108) (lf 31337759301653) (lf 31337759301653)) (node (lf 8389140541) (lf 828747553117241358) (lf 8389140541) (lf 8389140541)) (node (lf 6510223393) (lf 140750776483848) (lf 6510223393) (lf 6510223393)) (node (lf 3342661) (lf 1153030369411907652) (lf 3342661) (lf 3342661))) (node (node (lf 819750800901554310) (lf 13422788680) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412670170696942895236) (lf 1130512369127571492) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781959) (lf 828744798566613014) (lf 16577781959) (lf 16577781959)) (lf 819744752580083736))) (node (node (node (lf 11074117765) (lf 918839888039215168) (lf 11074117765) (lf 11074117765)) (node (lf 16308936883) (lf 900818889842688052) (lf 16308936883) (lf 16308936883)) (node (lf 6510223437) (lf 1130531063107223622) (lf 6510223437) (lf 6510223437)) (node (lf 17114783959) (lf 140753461166112) (lf 17114783959) (lf 17114783959))) (node (node (lf 29139004497941) (lf 7895990173451506008088) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515577) (lf 85222217662472) (lf 1515577) (lf 1515577)) (node (lf 761931) (lf 114354578259976) (lf 761931) (lf 761931)) (node (lf 3260681) (lf 1153055656166457382) (lf 3260681) (lf 3260681))) (node (node (lf 3825410057) (lf 12080021548) (lf 3825410057) (lf 3825410057)) (node (lf 8523341879) (lf 828747553519894548) (lf 8523341879) (lf 8523341879)) (node (lf 1925349) (lf 6125057699778824273932) (lf 1925349) (lf 1925349)) (node (lf 3342681) (lf 1153052359779008582) (lf 3342681) (lf 3342681))) (node (node (lf 3288637449) (lf 17046683772) (lf 3288637449) (lf 3288637449)) (node (lf 5436416071) (lf 891803996086911014) (lf 5436416071) (lf 5436416071)) (node (lf 1941613) (lf 7305739397988488773654) (lf 1941613) (lf 1941613)) (lf 878307490923020316))) (node (node (node (lf 13355835527) (lf 1144026466477916236) (lf 13355835527) (lf 13355835527)) (node (lf 93091568025196665124454420) (lf 8265042165009354391606) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7852433491) (lf 1071984265065775208) (lf 7852433491) (lf 7852433491)) (node (lf 16443580601) (lf 8707655926492527198244) (lf 16443580601) (lf 16443580601))) (node (node (lf 117108257235077) (lf 7896107267041817853976) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115288703129) (lf 114359611817992) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728667) (lf 828753594659684360) (lf 1728667) (lf 1728667)) (node (lf 3309861) (lf 9076689893756261417008) (lf 3309861) (lf 3309861))) (node (node (lf 85837127663781805736280076) (lf 117659421818926) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 141300197744817) (lf 1044920335768289302) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047258149) (lf 9076861011850404134926) (lf 7047258149) (lf 7047258149)) (node (lf 3457393) (lf 1153055660998295662) (lf 3457393) (lf 3457393))) (node (node (lf 26941055082509) (lf 954868679756480556) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035269) (lf 1130511270421233712) (lf 128107132035269) (lf 128107132035269)) (node (lf 909359) (lf 792724797103849504) (lf 909359) (lf 909359)) (lf 13087719478))) (node (node (node (lf 9887797112474035109892) (lf 139651063988348) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 9002857885867424759956) (lf 954868682440998976) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 1130538762775740532) (lf 1761367) (lf 1761367)) (node (lf 114852565098911132447113276) (lf 9002947946860493013028) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10256777044238889312262) (lf 116558702215196) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1548443) (lf 792718755963994124) (lf 1548443) (lf 1548443)) (node (lf 15101305037) (lf 891813885987192840) (lf 15101305037) (lf 15101305037)) (node (lf 3359035) (lf 1153030368606601272) (lf 3359035) (lf 3359035))) (node (node (lf 1400995) (lf 116560447045686) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 138001863180320) (lf 1728707) (lf 1728707)) (node (lf 9003074085041038983332) (lf 140747420729364) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3441021)) (node (node (lf 105015240155303) (lf 1008923970718318636) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827885064449117683724) (lf 140749300785200) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315726417) (lf 140749299908640) (lf 7315726417) (lf 7315726417)) (lf 17047249022))))) (node (node (node (node (node (lf 155659) (lf 105564055535660) (lf 155659) (lf 155659)) (node (lf 96218744414351) (lf 139646433460268) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871749) (lf 1130512370469748792) (lf 130305886871749) (lf 130305886871749)) (node (lf 1657385143260479536) (lf 1071957873766367264) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 13758472325) (lf 7526974227183351070744) (lf 13758472325) (lf 13758472325)) (node (lf 31339772796967) (lf 918844283468480584) (lf 31339772796967) (lf 31339772796967)) (node (lf 7986667543) (lf 1062926485121237000) (lf 7986667543) (lf 7986667543)) (node (lf 14093884496544365527102) (lf 8781713118765142343716) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 118209782161559) (lf 900805692213264412) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056383) (lf 1062934733606715404) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 891820483057057800) (lf 1826911) (lf 1826911)) (node (lf 3375425) (lf 8707908139066776682552) (lf 3375425) (lf 3375425))) (node (node (lf 88255274414894044026257412) (lf 109964048269376) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115941660810297348) (lf 138004682096672) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927751) (lf 9002758786880050085908) (lf 7449927751) (lf 7449927751)) (lf 3383707))) (node (node (node (lf 1089541) (lf 1008905283517022260) (lf 1089541) (lf 1089541)) (node (lf 4362477615) (lf 1008901982364893230) (lf 4362477615) (lf 4362477615)) (node (lf 7449747471) (lf 1130531062973005892) (lf 7449747471) (lf 7449747471)) (node (lf 16443547829) (lf 1062963868517138464) (lf 16443547829) (lf 16443547829))) (node (node (lf 13960085644) (lf 783709901133545496) (lf 13960085644) (lf 13960085644)) (node (lf 135802102669479) (lf 1144026463994871884) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510272537) (lf 891795194289242120) (lf 6510272537) (lf 6510272537)) (node (lf 3219847) (lf 1153022670817132582) (lf 3219847) (lf 3219847))) (node (node (lf 31337759301641) (lf 7822320292945868685340) (lf 31337759301641) (lf 31337759301641)) (node (lf 8389107757) (lf 1130531059349127182) (lf 8389107757) (lf 8389107757)) (node (lf 123709958095056) (lf 1071984262045827080) (lf 123709958095056) (lf 123709958095056)) (node (lf 3391821) (lf 9076861041537218084932) (lf 3391821) (lf 3391821))) (node (node (lf 3288653861) (lf 13691224140) (lf 3288653861) (lf 3288653861)) (node (lf 127008023060679) (lf 1062939682415673380) (lf 127008023060679) (lf 127008023060679)) (node (lf 860233) (lf 140747554947094) (lf 860233) (lf 860233)) (lf 954852741401444376))) (node (node (node (lf 1105927) (lf 1144019869408149568) (lf 1105927) (lf 1105927)) (node (lf 1482805) (lf 8265096207105371308084) (lf 1482805) (lf 1482805)) (node (lf 15101206729) (lf 1107994370387132486) (lf 15101206729) (lf 15101206729)) (node (lf 135805995245751) (lf 6789149506826970382372) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 83418980840616371656237060) (lf 7527082313574408159256) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 35737953558553) (lf 137999715434504) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827037) (lf 135247849324552) (lf 1827037) (lf 1827037)) (node (lf 3178773) (lf 9076626843361478115376) (lf 3178773) (lf 3178773))) (node (node (lf 101165338640532) (lf 14227767340) (lf 101165338640532) (lf 101165338640532)) (node (lf 12819292335) (lf 1062934734143586324) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 1153022669072302092) (lf 1990887) (lf 1990887)) (node (lf 3375457) (lf 1153051260938453072) (lf 3375457) (lf 3375457))) (node (node (lf 3825606665) (lf 1144009971319816236) (lf 3825606665) (lf 3825606665)) (node (lf 44535120437257) (lf 1062940781927301158) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792233005) (lf 9076861016248450646038) (lf 68726792233005) (lf 68726792233005)) (lf 963877533110681628))) (node (node (node (lf 9740205143286557491204) (lf 116559172304980) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 103916265447589) (lf 8265096208204882935862) (lf 103916265447589) (lf 103916265447589)) (node (lf 7852433429) (lf 1130538761970434152) (lf 7852433429) (lf 7852433429)) (node (lf 140753999036600) (lf 7674674287159932289060) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 117110136283269) (lf 918817895189413912) (lf 117110136283269) (lf 117110136283269)) (node (lf 516157) (lf 138004547862536) (lf 516157) (lf 516157)) (node (lf 6510321749) (lf 1062940778772611080) (lf 6510321749) (lf 6510321749)) (node (lf 3457325) (lf 8707908134668730171440) (lf 3457325) (lf 3457325))) (node (node (lf 990895282651873428) (lf 105565196386356) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 869299194305118384) (lf 1098963531296833558) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6778560549) (lf 1153003977911222292) (lf 6778560549) (lf 6778560549)) (lf 3211639)) (node (node (lf 90673421238059478307651620) (lf 963880277192015916) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 630859) (lf 1044931880975925296) (lf 630859) (lf 630859)) (node (lf 139654017663206) (lf 1071947978161569824) (lf 139654017663206) (lf 139654017663206)) (lf 13691805772)))) (node (node (node (node (lf 1204357) (lf 116561319460908) (lf 1204357) (lf 1204357)) (node (lf 7010555477762724118670) (lf 819750798014988334) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306960629957) (lf 1062950677531951160) (lf 130306960629957) (lf 130306960629957)) (node (lf 7986913395) (lf 891820483057057824) (lf 7986913395) (lf 7986913395))) (node (node (lf 1171471) (lf 10200907800) (lf 1171471) (lf 1171471)) (node (lf 65424633258023) (lf 9371900862525073948744) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804653068487) (lf 738671705165299720) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445881521099734106302) (lf 1153052357497307172) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 963853893275631750) (lf 1008892084880769052) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1400987) (lf 1107970729880502284) (lf 1400987) (lf 1400987)) (node (lf 778327) (lf 1071964470836232200) (lf 778327) (lf 778327)) (node (lf 3522881) (lf 1153051259327840312) (lf 3522881) (lf 3522881))) (node (node (lf 125355399856260) (lf 123158187999296) (lf 125355399856260) (lf 125355399856260)) (node (lf 125908377215173) (lf 792723704772952100) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040927463) (lf 7674674278363839266836) (lf 16040927463) (lf 16040927463)) (lf 3539327))) (node (node (node (lf 4630585349) (lf 954870335600754742) (lf 4630585349) (lf 4630585349)) (node (lf 532529) (lf 8264961099116549947444) (lf 532529) (lf 532529)) (node (lf 1712209) (lf 1130534361507938372) (lf 1712209) (lf 1712209)) (node (lf 69826975031351) (lf 1071984262045827104) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12013707411) (lf 918817891967926296) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 9371954913417183887446) (lf 135801968320663) (lf 135801968320663)) (node (lf 5704851481) (lf 140747554865160) (lf 5704851481) (lf 5704851481)) (node (lf 3350935) (lf 8707908129171172032550) (lf 3350935) (lf 3350935))) (node (node (lf 2214797333) (lf 8265060165114212745244) (lf 2214797333) (lf 2214797333)) (node (lf 12685058205) (lf 1098963530759962638) (lf 12685058205) (lf 12685058205)) (node (lf 140752589652176) (lf 1108015258624950280) (lf 140752589652176) (lf 140752589652176)) (node (lf 3359055) (lf 8707800060372300988486) (lf 3359055) (lf 3359055))) (node (node (lf 3825606695) (lf 14228095060) (lf 3825606695) (lf 3825606695)) (node (lf 1035937878814244998) (lf 140754334023716) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925227) (lf 6789194535126662774806) (lf 1925227) (lf 1925227)) (lf 13087506460))) (node (node (node (lf 4764803079) (lf 954875276826345507) (lf 4764803079) (lf 4764803079)) (node (lf 31339638464533) (lf 1008905280899776564) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309199059) (lf 1130531063778312272) (lf 16309199059) (lf 16309199059)) (node (lf 16577896681) (lf 9002758795676143108132) (lf 16577896681) (lf 16577896681))) (node (node (lf 99516339626131) (lf 7379517368183718068248) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825639449) (lf 138000520839176) (lf 3825639449) (lf 3825639449)) (node (lf 1810587) (lf 828752495148040200) (lf 1810587) (lf 1810587)) (node (lf 3326231) (lf 8707746005082144538672) (lf 3326231) (lf 3326231))) (node (node (lf 1286299) (lf 17046683692) (lf 1286299) (lf 1286299)) (node (lf 35738356228129) (lf 1098963531162615828) (lf 35738356228129) (lf 35738356228129)) (node (lf 1925315) (lf 9003074034455920082956) (lf 1925315) (lf 1925315)) (node (lf 3539297) (lf 1153051262549065832) (lf 3539297) (lf 3539297))) (node (node (lf 1400875) (lf 1008905279020367916) (lf 1400875) (lf 1400875)) (node (lf 7047094345) (lf 1098969578946330662) (lf 7047094345) (lf 7047094345)) (node (lf 130307833233612) (lf 828752495148040224) (lf 130307833233612) (lf 130307833233612)) (lf 107212853706780))) (node (node (node (lf 13624254603) (lf 1008923977362178134) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025317) (lf 7896107289032050409536) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470204565) (lf 1130537662727225452) (lf 134704470204565) (lf 134704470204565)) (node (lf 2089211) (lf 7674728330355460833316) (lf 2089211) (lf 2089211))) (node (node (lf 7822230218758660702340) (lf 10469343260) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516139) (lf 138005084798984) (lf 516139) (lf 516139)) (node (lf 6241820749) (lf 882802288551657480) (lf 6241820749) (lf 6241820749)) (node (lf 3457327) (lf 9076861030542101807152) (lf 3457327) (lf 3457327))) (node (node (lf 53328528777241) (lf 117659824472116) (lf 53328528777241) (lf 53328528777241)) (node (lf 1153027620231119024) (lf 137999715434528) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638241445) (lf 828743699054985236) (lf 15638241445) (lf 15638241445)) (lf 3342711)) (node (node (lf 1433647) (lf 954875276826345516) (lf 1433647) (lf 1433647)) (node (lf 1053954476615417994) (lf 1130533260654116912) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139654017630382) (lf 828759092217905184) (lf 139654017630382) (lf 139654017630382)) (lf 14362632278)))) (node (node (node (node (lf 1204359) (lf 13087244332) (lf 1204359) (lf 1204359)) (node (lf 8781505959783715618958) (lf 9371846805035894243374) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707800064226900869260) (lf 140749836845083) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727329169461) (lf 1107993268392067104) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 95667109314694) (lf 105563317338136) (lf 95667109314694) (lf 95667109314694)) (node (lf 93696104703966975552176150) (lf 1008916276016054344) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 999917328870719638) (lf 1044916484389896200) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249067233) (lf 8707655927592038826022) (lf 17249067233) (lf 17249067233))) (node (node (lf 1253401) (lf 9371729701549977747484) (lf 1253401) (lf 1253401)) (node (lf 4362575925) (lf 738675560569667598) (lf 4362575925) (lf 4362575925)) (node (lf 17114603743) (lf 1062958370958917640) (lf 17114603743) (lf 17114603743)) (node (lf 3227973) (lf 8560181070686570725444) (lf 3227973) (lf 3227973))) (node (node (lf 3691372583) (lf 116561655005256) (lf 3691372583) (lf 3691372583)) (node (lf 8412670172896167502018) (lf 882795697320525860) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577847527) (lf 1153051256911921172) (lf 16577847527) (lf 16577847527)) (lf 89620398571544))) (node (node (node (lf 4630683653) (lf 100066497888310) (lf 4630683653) (lf 4630683653)) (node (lf 3691421747) (lf 8265006135112823734324) (lf 3691421747) (lf 3691421747)) (node (lf 663625) (lf 936857584546742342) (lf 663625) (lf 663625)) (node (lf 17114783987) (lf 1108015258624950304) (lf 17114783987) (lf 17114783987))) (node (node (lf 7748434236364146507923) (lf 83571205570584) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 85221680726024) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1549291054145536024) (lf 101158828113928) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3547567) (lf 9076861025044543668262) (lf 3547567) (lf 3547567))) (node (node (lf 31338296188937) (lf 963856090486456348) (lf 31338296188937) (lf 31338296188937)) (node (lf 4362592303) (lf 738675560972320788) (lf 4362592303) (lf 4362592303)) (node (lf 942187) (lf 6789068428839538032652) (lf 942187) (lf 942187)) (node (lf 3211609) (lf 8781713137456840015942) (lf 3211609) (lf 3211609))) (node (node (lf 7046897703) (lf 139652339056726) (lf 7046897703) (lf 7046897703)) (node (lf 4899528773) (lf 1130504672680280102) (lf 4899528773) (lf 4899528773)) (node (lf 16040943819) (lf 8781442895090918227990) (lf 16040943819) (lf 16040943819)) (lf 878300893853155356))) (node (node (node (lf 4765048839) (lf 1008918479804039244) (lf 4765048839) (lf 4765048839)) (node (lf 93089501971846011145191444) (lf 7527172402059630149686) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309182611) (lf 1130538760359821392) (lf 16309182611) (lf 16309182611)) (node (lf 16577798329) (lf 7305703376888051138596) (lf 16577798329) (lf 16577798329))) (node (node (lf 99516339658901) (lf 7379562404179991855128) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416639157) (lf 138001863180296) (lf 12416639157) (lf 12416639157)) (node (lf 1826971) (lf 1098968476816801800) (lf 1826971) (lf 1826971)) (node (lf 3473693) (lf 8560181059691454447664) (lf 3473693) (lf 3473693))) (node (node (lf 18143888187405) (lf 109962840309806) (lf 18143888187405) (lf 18143888187405)) (node (lf 11806208975238779502624) (lf 792718756635082774) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 8929278100447367282850) (lf 6493992582353198022670) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 9076897092324469669996) (lf 3285391) (lf 3285391))) (node (node (lf 15771984011) (lf 1008906378532012076) (lf 15771984011) (lf 15771984011)) (node (lf 114912455614661) (lf 828759098861748272) (lf 114912455614661) (lf 114912455614661)) (node (lf 1957999) (lf 1098968476816801824) (lf 1957999) (lf 1957999)) (lf 11678277678))) (node (node (node (lf 42333143932933) (lf 123158389555296) (lf 42333143932933) (lf 42333143932933)) (node (lf 134702322458773) (lf 8265060184905422045248) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098995421161226388) (lf 1108016360619688046) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 14020088513050675347516) (lf 8560226089090658467876) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 47832447000599) (lf 105563585773596) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564861) (lf 17181925384) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 1098975073886666760) (lf 6241755165) (lf 6241755165)) (node (lf 3473717) (lf 1153029269094957112) (lf 3473717) (lf 3473717))) (node (node (lf 319523) (lf 105565330604086) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 138000520839200) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 1071938082556870676) (lf 16443547845) (lf 16443547845)) (lf 3375485)) (node (node (lf 91277957943850287122169870) (lf 1144026463994478636) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928820162573) (lf 1130537658700693552) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449944145) (lf 1062946276330831904) (lf 7449944145) (lf 7449944145)) (lf 1335420)))) (node (node (node (node (lf 1597579) (lf 819754099167117364) (lf 1597579) (lf 1597579)) (node (lf 35737416622125) (lf 8265096203806836424750) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436432455) (lf 891820488761327684) (lf 5436432455) (lf 5436432455)) (node (lf 13724936101521842143284) (lf 1071965570347876384) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 11812323468) (lf 117657945423896) (lf 11812323468) (lf 11812323468)) (node (lf 135802102669491) (lf 8265096220299510841420) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510272597) (lf 82465519747080) (lf 6510272597) (lf 6510272597)) (node (lf 141304291655872) (lf 7305739406784581795878) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 1677910037) (lf 7527136358968959959068) (lf 1677910037) (lf 1677910037)) (node (lf 4094074925) (lf 882790748645785614) (lf 4094074925) (lf 4094074925)) (node (lf 12986944728738600452128) (lf 1044949469739221000) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162439) (lf 8560226106682844512324) (lf 3162439) (lf 3162439))) (node (node (lf 1035927981531652258) (lf 139651399532616) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8412670172895966150788) (lf 936838892849070116) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 936831191234117654) (lf 16577781927) (lf 16577781927)) (lf 864780748853870616))) (node (node (node (lf 13221601413) (lf 954868685058244672) (lf 13221601413) (lf 13221601413)) (node (lf 12282388627) (lf 7822338320538517733428) (lf 12282388627) (lf 12282388627)) (node (lf 6510223433) (lf 1062958374113345606) (lf 6510223433) (lf 6510223433)) (node (lf 17114783927) (lf 1108019656671526944) (lf 17114783927) (lf 17114783927))) (node (node (lf 46731190542357) (lf 8264925054926368129048) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953558581) (lf 137998775795720) (lf 35737953558581) (lf 35737953558581)) (node (lf 761883) (lf 127550328406024) (lf 761883) (lf 761883)) (node (lf 3326217) (lf 7231952435987167510576) (lf 3326217) (lf 3326217))) (node (node (lf 101715094462613) (lf 12214255660) (lf 101715094462613) (lf 101715094462613)) (node (lf 8523341871) (lf 882790749048438804) (lf 8523341871) (lf 8523341871)) (node (lf 1990885) (lf 7674584201973245181964) (lf 1990885) (lf 1990885)) (node (lf 3359067) (lf 8707908152260916215888) (lf 3359067) (lf 3359067))) (node (node (lf 7046832165) (lf 900815587817930796) (lf 7046832165) (lf 7046832165)) (node (lf 7047028807) (lf 1130512369261789222) (lf 7047028807) (lf 7047028807)) (node (lf 8389501035) (lf 7674674279463350894614) (lf 8389501035) (lf 8389501035)) (lf 900827138327379996))) (node (node (node (lf 11208417415) (lf 1144026468625399884) (lf 11208417415) (lf 11208417415)) (node (lf 93091568025198314593222676) (lf 900819989354315830) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135158341) (lf 1130534363923857512) (lf 64327135158341) (lf 64327135158341)) (node (lf 17248886969) (lf 8781442902787499622436) (lf 17248886969) (lf 17248886969))) (node (node (lf 117110136316053) (lf 900803496679899160) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953526453) (lf 138002668584968) (lf 12953526453) (lf 12953526453)) (node (lf 2056395) (lf 882796790993436680) (lf 2056395) (lf 2056395)) (node (lf 3326245) (lf 1153030368069730352) (lf 3326245) (lf 3326245))) (node (node (lf 85837127663780156267462668) (lf 123156980039726) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115557171377) (lf 1130531059885998102) (lf 106115557171377) (lf 106115557171377)) (node (lf 7852630117) (lf 675621310113693716) (lf 7852630117) (lf 7852630117)) (lf 3482023)) (node (node (lf 59926672416805) (lf 1008911876090232876) (lf 59926672416805) (lf 59926672416805)) (node (lf 114362699792580) (lf 891809493645049904) (lf 114362699792580) (lf 114362699792580)) (node (lf 8523735143) (lf 828753594659684384) (lf 8523735143) (lf 8523735143)) (lf 12886237248))) (node (node (node (lf 9887797121270128132100) (lf 85772107743256) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9002839869819446395028) (lf 963875881695756352) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839151175) (lf 140754334679156) (lf 5839151175) (lf 5839151175)) (node (lf 2089087) (lf 9076734923155465437220) (lf 2089087) (lf 2089087))) (node (node (lf 100615582834835) (lf 117658213859356) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056381) (lf 828747552983023628) (lf 2056381) (lf 2056381)) (node (lf 15101304989) (lf 936849882931986440) (lf 15101304989) (lf 15101304989)) (node (lf 3391803) (lf 8560226100085774745656) (lf 3391803) (lf 3391803))) (node (node (lf 1466531) (lf 117659958689846) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 127553751547936) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 6493992585651732906004) (lf 7449944167) (lf 7449944167)) (lf 3473789)) (node (node (lf 97318524477583) (lf 117656066375724) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947084) (lf 140754334122032) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315726385) (lf 891813885987192864) (lf 7315726385) (lf 7315726385)) (lf 95668450738220))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 112161125400620) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105015105872015) (lf 8264952088618760306734) (lf 105015105872015) (lf 105015105872015)) (node (lf 112713566560397) (lf 936849887965347896) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657385143260282928) (lf 1098979471933243424) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 13758603405) (lf 7822122132363240767512) (lf 13758603405) (lf 13758603405)) (node (lf 31339772698647) (lf 7896161336625625464904) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 882783596853706760) (lf 65426780905495) (lf 65426780905495)) (node (lf 141304358953199) (lf 9003074047650059616292) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 118209782145171) (lf 918820090991181852) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466539) (lf 1071941932861472780) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 936856480001851400) (lf 6510338135) (lf 6510338135)) (node (lf 3408193) (lf 1153049060304551992) (lf 3408193) (lf 3408193))) (node (node (lf 125906229436549) (lf 112163071557696) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747322053) (lf 135250333057056) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986798663) (lf 6789194534027151147028) (lf 7986798663) (lf 7986798663)) (lf 3408255))) (node (node (node (lf 872488965) (lf 1008913530995081268) (lf 872488965) (lf 872488965)) (node (lf 4362477613) (lf 9371954891426951331886) (lf 4362477613) (lf 4362477613)) (node (lf 7449665551) (lf 1062957274601717828) (lf 7449665551) (lf 7449665551)) (node (lf 16443416757) (lf 1071971067906097184) (lf 16443416757) (lf 16443416757))) (node (node (lf 1204243) (lf 810731499300421656) (lf 1204243) (lf 1204243)) (node (lf 135802102669463) (lf 8265105231896812109908) (lf 135802102669463) (lf 135802102669463)) (node (lf 5839069209) (lf 936831191234035720) (lf 5839069209) (lf 5839069209)) (node (lf 3260675) (lf 1153029267886997542) (lf 3260675) (lf 3260675))) (node (node (lf 1677910025) (lf 7896107269240841109532) (lf 1677910025) (lf 1677910025)) (node (lf 8389107741) (lf 1062934733740933134) (lf 8389107741) (lf 8389107741)) (node (lf 140752589668572) (lf 140753058463752) (lf 140752589668572) (lf 140752589668572)) (node (lf 3457357) (lf 1153051260133146692) (lf 3457357) (lf 3457357))) (node (node (lf 3825524773) (lf 139651667968076) (lf 3825524773) (lf 3825524773)) (node (lf 118210990497927) (lf 1071946881670430756) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257865) (lf 6493992586751244533782) (lf 15638257865) (lf 15638257865)) (lf 89620399226904))) (node (node (node (lf 1006706695) (lf 954873077803057187) (lf 1006706695) (lf 1006706695)) (node (lf 31339638579237) (lf 954862085371232308) (lf 31339638579237) (lf 31339638579237)) (node (lf 123159329734856) (lf 140750777180230) (lf 123159329734856) (lf 123159329734856)) (node (lf 140204310323415) (lf 7674593222366639472676) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 86321931657363) (lf 7822230218754297856024) (lf 86321931657363) (lf 86321931657363)) (node (lf 3825655833) (lf 91269867290632) (lf 3825655833) (lf 3825655833)) (node (lf 1810643) (lf 17180131336) (lf 1810643) (lf 1810643)) (node (lf 3277077) (lf 1153022671488221232) (lf 3277077) (lf 3277077))) (node (node (lf 12349284502) (lf 14362001452) (lf 12349284502) (lf 12349284502)) (node (lf 17114325175) (lf 1130533258775068692) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 8707745985290935238668) (lf 1892547) (lf 1892547)) (node (lf 3408225) (lf 1153055658985029712) (lf 3408225) (lf 3408225))) (node (node (lf 7046897713) (lf 864790088797028396) (lf 7046897713) (lf 7046897713)) (node (lf 7047028805) (lf 1130533259983028262) (lf 7047028805) (lf 7047028805)) (node (lf 110016824868412175078228012) (lf 1153051257046138902) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 1008895937198424092))) (node (node (node (lf 1006739467) (lf 116561319788628) (lf 1006739467) (lf 1006739467)) (node (lf 103916265447573) (lf 9371909859828724056118) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135043605) (lf 140754334580840) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753864818872) (lf 8560118002699601379364) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 6641530511650192507012) (lf 9371864807339775852568) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 499755) (lf 130852286480392) (lf 499755) (lf 499755)) (node (lf 6510321741) (lf 1098969576328445960) (lf 6510321741) (lf 6510321741)) (node (lf 3522861) (lf 8781695110963702595632) (lf 3522861) (lf 3522861))) (node (node (lf 990895282651873420) (lf 109963242962996) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9445602264933595545776) (lf 1107970730551590934) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906709733) (lf 738671705165398036) (lf 15906709733) (lf 15906709733)) (lf 3252619)) (node (node (lf 90673421184014633310388236) (lf 1008916274136809516) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15772262603) (lf 1130531061630828592) (lf 15772262603) (lf 15772262603)) (node (lf 1144045712696983726) (lf 1098969576328445984) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 14228414548)))) (node (node (node (node (lf 1335429) (lf 123156241842220) (lf 1335429) (lf 1335429)) (node (lf 8781505959783715651750) (lf 8265006131814288850990) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886822541) (lf 1130533261190987832) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224480056519836713138) (lf 936856480001851424) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1215997189164187654) (lf 95667712540696) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 65424633159703) (lf 8265105225299742343240) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976533143) (lf 747678904554258440) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445881521099733975230) (lf 6789194543922755797030) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 963870386017198226) (lf 85770228826140) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 2056363) (lf 698139315632504846) (lf 2056363) (lf 2056363)) (node (lf 8523604055) (lf 140750642249736) (lf 8523604055) (lf 8523604055)) (node (lf 3547567) (lf 1153052358839484472) (lf 3547567) (lf 3547567))) (node (node (lf 1026919682161262724) (lf 12885917760) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111478853765) (lf 1130500274499485732) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577798375) (lf 1153022669609173012) (lf 16577798375) (lf 16577798375)) (lf 734172511369134104))) (node (node (node (lf 1409392645) (lf 963870386754863158) (lf 1409392645) (lf 1409392645)) (node (lf 12953460911) (lf 7379562419573154644020) (lf 12953460911) (lf 12953460911)) (node (lf 6510223437) (lf 1098986071620747332) (lf 6510223437) (lf 6510223437)) (node (lf 13798732086116386258998) (lf 1108013059601661984) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 14161191059) (lf 954846689523761176) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 1144037459111149664) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510157849) (lf 90162369658888) (lf 6510157849) (lf 6510157849)) (node (lf 3416479) (lf 1153049059096592422) (lf 3416479) (lf 3416479))) (node (node (lf 31337759285257) (lf 918820094212669468) (lf 31337759285257) (lf 31337759285257)) (node (lf 105565801316508) (lf 1107970730014720014) (lf 105565801316508) (lf 105565801316508)) (node (lf 942181) (lf 140753326931976) (lf 942181) (lf 942181)) (node (lf 3408207) (lf 8707908146763358076998) (lf 3408207) (lf 3408207))) (node (node (lf 3288653833) (lf 139652204838996) (lf 3288653833) (lf 3288653833)) (node (lf 8486466154191170060422) (lf 792724804284579878) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 7305703369191469744150) (lf 16040960235) (lf 16040960235)) (lf 89620667007004))) (node (node (node (lf 1543626759) (lf 954875284275494988) (lf 1543626759) (lf 1543626759)) (node (lf 64325255864357) (lf 9371954894725486215220) (lf 64325255864357) (lf 64325255864357)) (node (lf 14295916691) (lf 1062963871671484496) (lf 14295916691) (lf 14295916691)) (node (lf 16577896633) (lf 1153012775078117412) (lf 16577896633) (lf 16577896633))) (node (node (lf 117108525670547) (lf 7822239225953552613400) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362543129) (lf 101165472088072) (lf 4362543129) (lf 4362543129)) (node (lf 1827027) (lf 936838887815544840) (lf 1827027) (lf 1827027)) (node (lf 3375389) (lf 8781532981377116962864) (lf 3375389) (lf 3375389))) (node (node (lf 1269907) (lf 98967723868206) (lf 1269907) (lf 1269907)) (node (lf 96716463925156082222497824) (lf 1107970730417373204) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1925283) (lf 9076861010750892507148) (lf 1925283) (lf 1925283)) (node (lf 3162467) (lf 1153052362060709992) (lf 3162467) (lf 3162467))) (node (node (lf 3154485291) (lf 98964368425004) (lf 3154485291) (lf 3154485291)) (node (lf 5436416009) (lf 1130537658029604902) (lf 5436416009) (lf 5436416009)) (node (lf 15906717900) (lf 1044925280483049504) (lf 15906717900) (lf 15906717900)) (lf 1144021518205829148))) (node (node (node (lf 13624270987) (lf 117660831416406) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025301) (lf 8265042170506912530496) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098999269653364932) (lf 1108015261108060268) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056435) (lf 1153029267752779812) (lf 2056435) (lf 2056435))) (node (node (lf 7822230220957683957892) (lf 95667980976156) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516123) (lf 135250333057032) (lf 516123) (lf 516123)) (node (lf 8389369941) (lf 891809487940616200) (lf 8389369941) (lf 8389369941)) (node (lf 3506479) (lf 1153051258790969392) (lf 3506479) (lf 3506479))) (node (node (lf 53330676293661) (lf 123157382692916) (lf 53330676293661) (lf 53330676293661)) (node (lf 1153027620096901296) (lf 91269867290656) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16443613413) (lf 936830091722489876) (lf 16443613413) (lf 16443613413)) (lf 3449251)) (node (node (lf 25841409253391) (lf 963882476215304236) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679437) (lf 1071953478740197424) (lf 1679437) (lf 1679437)) (node (lf 7449976937) (lf 891809487940616224) (lf 7449976937) (lf 7449976937)) (lf 14362894422)))) (node (node (node (node (lf 1335431) (lf 139648916504620) (lf 1335431) (lf 1335431)) (node (lf 8781505959233624260750) (lf 8265060175009817395246) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132620) (lf 140749837656120) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13724936101522781798484) (lf 140750642249760) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11879440525) (lf 109961363914776) (lf 11879440525) (lf 11879440525)) (node (lf 93696104730989123407757334) (lf 9371954905720602493000) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553951382) (lf 1062930883167813640) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249067201) (lf 9002803832771928522790) (lf 17249067201) (lf 17249067201))) (node (node (lf 18143619768341) (lf 8264952078723155656732) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362575917) (lf 747682759824424974) (lf 4362575917) (lf 4362575917)) (node (lf 17114587351) (lf 1071965570347876360) (lf 17114587351) (lf 17114587351)) (node (lf 3260741) (lf 8707755023276515573828) (lf 3260741) (lf 3260741))) (node (node (lf 100617059360903) (lf 117661166649416) (lf 100617059360903) (lf 100617059360903)) (node (lf 7822338331541218279556) (lf 1130511269615927332) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911047) (lf 1153052356423565332) (lf 16040911047) (lf 16040911047)) (lf 107212584615960))) (node (node (node (lf 4630814725) (lf 1144021519950659638) (lf 4630814725) (lf 4630814725)) (node (lf 12282405043) (lf 864790092823658548) (lf 12282405043) (lf 12282405043)) (node (lf 794705) (lf 1130517868967493702) (lf 794705) (lf 794705)) (node (lf 16577880279) (lf 140753326932000) (lf 16577880279) (lf 16577880279))) (node (node (lf 1220629) (lf 7084333434206809341976) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 85222083428360) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549291054011318296) (lf 107756703186952) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3178761) (lf 1153051258119880742) (lf 3178761) (lf 3178761))) (node (node (lf 2214797321) (lf 9371954881531346681884) (lf 2214797321) (lf 2214797321)) (node (lf 8523358271) (lf 747682760227078164) (lf 8523358271) (lf 8523358271)) (node (lf 106994141370981130044981282) (lf 1062926485121400844) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277145) (lf 9076861042636729712710) (lf 3277145) (lf 3277145))) (node (node (lf 7046750217) (lf 15033401440) (lf 7046750217) (lf 7046750217)) (node (lf 57729259987013) (lf 882796796832153638) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943787) (lf 9076590800270807924758) (lf 16040943787) (lf 16040943787)) (lf 878301993364799516))) (node (node (node (lf 10134610055) (lf 112161125793868) (lf 10134610055) (lf 10134610055)) (node (lf 93091568025198314593337380) (lf 7822320307239519846454) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 1062977065811017832) (lf 1744981) (lf 1744981)) (node (lf 17248985321) (lf 7674638258362913259556) (lf 17248985321) (lf 17248985321))) (node (node (lf 117108525703317) (lf 8265006119719660945432) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953526455) (lf 108862053597192) (lf 12953526455) (lf 12953526455)) (node (lf 1728715) (lf 140748494503944) (lf 1728715) (lf 1728715)) (node (lf 3490077) (lf 8707755012281399296048) (lf 3490077) (lf 3490077))) (node (node (lf 85835946946058649289785356) (lf 112161863598126) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11806208975238511067168) (lf 882790749182656534) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1876069) (lf 7674584203072756809742) (lf 1876069) (lf 1876069)) (node (lf 3375473) (lf 1153055660864077932) (lf 3375473) (lf 3375473))) (node (node (lf 1053937981793255562) (lf 900825483422728236) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 128106595147973) (lf 1130504673351368752) (lf 128106595147973) (lf 128106595147973)) (node (lf 1040495) (lf 1107975676205760544) (lf 1040495) (lf 1040495)) (lf 12080930868))) (node (node (node (lf 42334217674757) (lf 1144037463741677664) (lf 42334217674757) (lf 42334217674757)) (node (lf 6936804533563976614036) (lf 918839885421969472) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002017000365523092) (lf 1130538762373087342) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14020088513050675216444) (lf 8707800041680603316260) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10256777027746147745798) (lf 109961632350236) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1548467) (lf 738675560435449868) (lf 1548467) (lf 1548467)) (node (lf 8389369885) (lf 140749299908616) (lf 8389369885) (lf 8389369885)) (node (lf 3424567) (lf 8707755016679445807160) (lf 3424567) (lf 3424567))) (node (node (lf 1351843) (lf 109963377180726) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 138001057775648) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 1098959680723746836) (lf 16443547813) (lf 16443547813)) (lf 3391869)) (node (node (lf 97318524510375) (lf 963886874261880876) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928551661581) (lf 1107982275759226928) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449944113) (lf 1071953475719790624) (lf 7449944113) (lf 7449944113)) (lf 1597564)))) (node (node (node (node (lf 1335443) (lf 864790095440904244) (lf 1335443) (lf 1335443)) (node (lf 3288719405) (lf 954858786836348974) (lf 3288719405) (lf 3288719405)) (node (lf 6376005703) (lf 1130512371275055172) (lf 6376005703) (lf 6376005703)) (node (lf 16443662549) (lf 1107994367903711264) (lf 16443662549) (lf 16443662549))) (node (node (lf 13959807116) (lf 123155503644696) (lf 13959807116) (lf 13959807116)) (node (lf 105015777091751) (lf 954875279510765644) (lf 105015777091751) (lf 105015777091751)) (node (lf 5839167561) (lf 738672804676943880) (lf 5839167561) (lf 5839167561)) (node (lf 3162371) (lf 7674674288259443916838) (lf 3162371) (lf 3162371))) (node (node (lf 18143619768329) (lf 7822284264148849655836) (lf 18143619768329) (lf 18143619768329)) (node (lf 4094074909) (lf 1130511268139532302) (lf 4094074909) (lf 4094074909)) (node (lf 141302345490641) (lf 1062963868517138440) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211591) (lf 8707908145663846449220) (lf 3211591) (lf 3211591))) (node (node (lf 1035923583015338118) (lf 116561923440716) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1630279) (lf 1130517866685792292) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 1044917583901622294) (lf 15503777959) (lf 15503777959)) (lf 900827138058944536))) (node (node (node (lf 11074183301) (lf 954870336271843392) (lf 11074183301) (lf 11074183301)) (node (lf 16308953267) (lf 7896125296833490157620) (lf 16308953267) (lf 16308953267)) (node (lf 123709085556937) (lf 1130533262130511942) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577781975) (lf 140753863868448) (lf 16577781975) (lf 16577781975))) (node (node (lf 46732801155093) (lf 783709906368053272) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825655861) (lf 10402136072) (lf 3825655861) (lf 3825655861)) (node (lf 778315) (lf 129749620097032) (lf 778315) (lf 778315)) (node (lf 3195149) (lf 7305739412282139934768) (lf 3195149) (lf 3195149))) (node (node (lf 101165338640532) (lf 12885426220) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953575607) (lf 891797948303196180) (lf 12953575607) (lf 12953575607)) (node (lf 1876163) (lf 8560027917512914272268) (lf 1876163) (lf 1876163)) (node (lf 3391835) (lf 8781695128555888640080) (lf 3391835) (lf 3391835))) (node (node (lf 3825508361) (lf 918829986595848236) (lf 3825508361) (lf 3825508361)) (node (lf 4899528713) (lf 1130517866820010022) (lf 4899528713) (lf 4899528713)) (node (lf 8389501005) (lf 8707691947592964833302) (lf 8389501005) (lf 8389501005)) (lf 918841536836894748))) (node (node (node (lf 13355901063) (lf 963886874261880867) (lf 13355901063) (lf 13355901063)) (node (lf 101716973740197) (lf 9371846809433940754486) (lf 101716973740197) (lf 101716973740197)) (node (lf 7852499029) (lf 1099005862830047336) (lf 7852499029) (lf 7852499029)) (node (lf 140753999134952) (lf 9002803831672416895012) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 99516339626117) (lf 9371846792941266337816) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416622745) (lf 127553751547912) (lf 12416622745) (lf 12416622745)) (node (lf 1663131) (lf 891803990382395400) (lf 1663131) (lf 1663131)) (node (lf 3375405) (lf 8560226095687728234544) (lf 3375405) (lf 3375405))) (node (node (lf 103914386137229) (lf 11677958190) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197728441) (lf 1062934734277804054) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693637) (lf 6493929535256949604372) (lf 7315693637) (lf 7315693637)) (lf 3277173)) (node (node (lf 59926672416781) (lf 105561438289964) (lf 59926672416781) (lf 59926672416781)) (node (lf 127556839325892) (lf 1130512369932877872) (lf 127556839325892) (lf 127556839325892)) (node (lf 8523735087) (lf 891803990382395424) (lf 8523735087) (lf 8523735087)) (lf 13087801408))) (node (node (node (lf 10537246859) (lf 702645107706527768) (lf 10537246859) (lf 10537246859)) (node (lf 9002857884217955877012) (lf 1008911877969543232) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7986667603) (lf 140753998405750) (lf 7986667603) (lf 7986667603)) (node (lf 14093884496544902529118) (lf 1153035864822644772) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 118207768879251) (lf 123155772080156) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564851) (lf 882790748511567884) (lf 1564851) (lf 1564851)) (node (lf 14832804045) (lf 1044936275599491080) (lf 14832804045) (lf 14832804045)) (node (lf 3473723) (lf 8707800052675719594040) (lf 3473723) (lf 3473723))) (node (node (lf 1351717) (lf 123157516910646) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 138004279394336) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986815079) (lf 7674584206371291693076) (lf 7986815079) (lf 7986815079)) (lf 3506557)) (node (node (lf 131403519221927) (lf 1144031961552699436) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114897932) (lf 882806692436803640) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315529777) (lf 936849882931986464) (lf 7315529777) (lf 7315529777)) (lf 98966985670700))))) (node (node (node (node (node (lf 1106053) (lf 112163272884268) (lf 1106053) (lf 1106053)) (node (lf 131403384938639) (lf 810743598760230958) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323589) (lf 1044936279022436408) (lf 130306155323589) (lf 130306155323589)) (node (lf 1657385142991847472) (lf 1107986671322202144) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 112710479093893) (lf 702645113075236888) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424767508519) (lf 8265096218100487585864) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164807) (lf 675621309442588680) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304358887647) (lf 9076861023945032040484) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 118209782145159) (lf 954848888547016732) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466523) (lf 1130534357749841932) (lf 1466523) (lf 1466523)) (node (lf 794719) (lf 1044942872669356040) (lf 794719) (lf 794719)) (node (lf 3473729) (lf 8781713129760258621496) (lf 3473729) (lf 3473729))) (node (node (lf 98967120789636) (lf 116561118134336) (lf 98967120789636) (lf 98967120789636)) (node (lf 125907840344261) (lf 138005219033120) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986798631) (lf 8707655917696434176020) (lf 7986798631) (lf 7986798631)) (lf 3441023))) (node (node (node (lf 1409359877) (lf 98966986260532) (lf 1409359877) (lf 1409359877)) (node (lf 401453) (lf 1144009971320455214) (lf 401453) (lf 401453)) (node (lf 12322920488879407054918) (lf 1130533261996294212) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1103514964915290292) (lf 1107999865461932064) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1543675923) (lf 864774695634173976) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 963886876812034132) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510256201) (lf 1062931982679457800) (lf 6510256201) (lf 6510256201)) (node (lf 3285391) (lf 8560226090190170095654) (lf 3285391) (lf 3285391))) (node (node (lf 3825410071) (lf 900805695703154716) (lf 3825410071) (lf 3825410071)) (node (lf 12953559221) (lf 1071941932995690510) (lf 12953559221) (lf 12953559221)) (node (lf 1153045214564942032) (lf 1071986461069115400) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3490125) (lf 1153052359644790852) (lf 3490125) (lf 3490125))) (node (node (lf 2617548809) (lf 117661971955796) (lf 2617548809) (lf 2617548809)) (node (lf 1035945575462789314) (lf 1107975678689460260) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638241481) (lf 6789140491931134230550) (lf 15638241481) (lf 15638241481)) (lf 1144003925751349272))) (node (node (node (lf 1543577607) (lf 954873085252239432) (lf 1543577607) (lf 1543577607)) (node (lf 64325255864371) (lf 9371900851529957670964) (lf 64325255864371) (lf 64325255864371)) (node (lf 5839167571) (lf 140754334302278) (lf 5839167571) (lf 5839167571)) (node (lf 140204310192311) (lf 8560036937906308562980) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 99516071190675) (lf 8264952076524132401176) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543157) (lf 137999849668616) (lf 4362543157) (lf 4362543157)) (node (lf 1810635) (lf 747687700647411720) (lf 1810635) (lf 1810635)) (node (lf 3162391) (lf 7305793455477668479024) (lf 3162391) (lf 3162391))) (node (node (lf 12349284500) (lf 15033172012) (lf 12349284500) (lf 12349284500)) (node (lf 17114325167) (lf 1071941933398343700) (lf 17114325167) (lf 17114325167)) (node (lf 1892515) (lf 8707908114877520871436) (lf 1892515) (lf 1892515)) (node (lf 3490145) (lf 8781713156148537688168) (lf 3490145) (lf 3490145))) (node (node (lf 7046832137) (lf 918833285130780716) (lf 7046832137) (lf 7046832137)) (node (lf 4899512329) (lf 1071947981182058534) (lf 4899512329) (lf 4899512329)) (node (lf 130307833233612) (lf 747687700647411744) (lf 130307833233612) (lf 130307833233612)) (lf 1008913529384468508))) (node (node (node (lf 9597722763) (lf 1144030864524427348) (lf 9597722763) (lf 9597722763)) (node (lf 134702859493557) (lf 1008906380411404342) (lf 134702859493557) (lf 134702859493557)) (node (lf 117112149942421) (lf 1130534364192292972) (lf 117112149942421) (lf 117112149942421)) (node (lf 1024123) (lf 8707691955289546227748) (lf 1024123) (lf 1024123))) (node (node (lf 7822122132367603810436) (lf 8265096191712208519192) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 499739) (lf 138004682096648) (lf 499739) (lf 499739)) (node (lf 8389402717) (lf 140748628738056) (lf 8389402717) (lf 8389402717)) (node (lf 3359023) (lf 1153049059767681072) (lf 3359023) (lf 3359023))) (node (node (lf 8117414155484147122316) (lf 112162266251316) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620231151800) (lf 140754333909014) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 747678904554356756) (lf 16443580645) (lf 16443580645)) (lf 3277175)) (node (node (lf 90673421238059478307651596) (lf 109959484866604) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980235) (lf 1062946276330831899) (lf 13758980235) (lf 13758980235)) (node (lf 131407344877742) (lf 1107976775717404704) (lf 131407344877742) (lf 131407344877742)) (lf 14228676692)))) (node (node (node (node (lf 1597573) (lf 123158389325868) (lf 1597573) (lf 1597573)) (node (lf 8781442908838841073806) (lf 7896107279136445759534) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898132676) (lf 1071957876786708536) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007157) (lf 1044942872669356064) (lf 2007157) (lf 2007157))) (node (node (lf 11745222795) (lf 98966247473176) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855654) (lf 963880279742267464) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 792714901499052040) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445881521099197104318) (lf 7231916401692590342182) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 963870386017198214) (lf 8264925057125391384604) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9224227824150015983770) (lf 698140415144149006) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1040479) (lf 936857579513495560) (lf 1040479) (lf 1040479)) (node (lf 3178821) (lf 1153055657374416952) (lf 3178821) (lf 3178821))) (node (node (lf 1026919682161262724) (lf 139650862661696) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125907571875973) (lf 828752501791981604) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638257863) (lf 8707754996888236507156) (lf 15638257863) (lf 15638257863)) (lf 10939990040))) (node (node (node (lf 2483134469) (lf 963877534855512118) (lf 2483134469) (lf 2483134469)) (node (lf 12886352046) (lf 7822284277342989189172) (lf 12886352046) (lf 12886352046)) (node (lf 663629) (lf 1107993270875504708) (lf 663629) (lf 663629)) (node (lf 13798700558169410289718) (lf 1071986461069115424) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 12013723795) (lf 963853888912719896) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 85221546491912) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549291054145634328) (lf 91262015504392) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3482023) (lf 8781713119864653971494) (lf 3482023) (lf 3482023))) (node (node (lf 1677893641) (lf 7896161312436369653788) (lf 1677893641) (lf 1677893641)) (node (lf 1564735) (lf 140747891392526) (lf 1564735) (lf 1564735)) (node (lf 827427) (lf 140753461166088) (lf 827427) (lf 827427)) (node (lf 3490127) (lf 8781695123058330501190) (lf 3490127) (lf 3490127))) (node (node (lf 7046832167) (lf 123159664394326) (lf 7046832167) (lf 7046832167)) (node (lf 1035945575395639430) (lf 1130500274633703462) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726091) (lf 7674638250666331865110) (lf 15906726091) (lf 15906726091)) (lf 107212853051420))) (node (node (node (lf 4764852231) (lf 963882483530252364) (lf 4764852231) (lf 4764852231)) (node (lf 64325255864341) (lf 7379562420672666271798) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309215443) (lf 1130533262801600592) (lf 16309215443) (lf 16309215443)) (node (lf 17249001705) (lf 6789194542823244169252) (lf 17249001705) (lf 17249001705))) (node (node (lf 117110136283283) (lf 7896026202248525037592) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288719541) (lf 138001057775624) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827019) (lf 1044925280483049480) (lf 1827019) (lf 1827019)) (node (lf 3391773) (lf 1153029268558086192) (lf 3391773) (lf 3391773))) (node (node (lf 1269899) (lf 100067235512366) (lf 1269899) (lf 1269899)) (node (lf 11806208975238779568176) (lf 140747891441684) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990851) (lf 1153051256375050252) (lf 1990851) (lf 1990851)) (node (lf 3195235) (lf 9076870070726705397868) (lf 3195235) (lf 3195235))) (node (node (lf 11745452171) (lf 900819985864507436) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874249) (lf 140748629696550) (lf 57729796874249) (lf 57729796874249)) (node (lf 130307833233612) (lf 1062939679260966944) (lf 130307833233612) (lf 130307833233612)) (lf 1335340))) (node (node (node (lf 7453250302387237781643) (lf 1144031966183538774) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915996881045) (lf 900825486912454720) (lf 103915996881045) (lf 103915996881045)) (node (lf 990909030104334484) (lf 1130538762238869612) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056427) (lf 7674737337554715590692) (lf 2056427) (lf 2056427))) (node (node (lf 7822230220957885309060) (lf 98966515908636) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 417835) (lf 138005219033096) (lf 417835) (lf 417835)) (node (lf 6241820701) (lf 1044931877552914440) (lf 6241820701) (lf 6241820701)) (node (lf 3391797) (lf 1153052358302613552) (lf 3391797) (lf 3391797))) (node (node (lf 53330676293657) (lf 12080611380) (lf 53330676293657) (lf 53330676293657)) (node (lf 565315) (lf 137999849668640) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 1044916484389994516) (lf 15906676933) (lf 15906676933)) (lf 3187075)) (node (node (lf 61026049777679) (lf 1008918473160097836) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162629) (lf 1130534360165761072) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976913) (lf 936845484885409824) (lf 7449976913) (lf 7449976913)) (lf 15033720928)))) (node (node (node (node (lf 1597575) (lf 139651063988268) (lf 1597575) (lf 1597575)) (node (lf 1450033) (lf 918829989817319470) (lf 1450033) (lf 1450033)) (node (lf 8707854107422429315212) (lf 140749837393976) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13724936101522781667380) (lf 1044943972181000224) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 14027202703) (lf 112160387203096) (lf 14027202703) (lf 14027202703)) (node (lf 101717107957927) (lf 1144024264971616328) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108003719927611542) (lf 1098959680723648520) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304358772929) (lf 1153018272770555942) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 13745439023113) (lf 7379517370382741323804) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575901) (lf 792718756098211854) (lf 4362575901) (lf 4362575901)) (node (lf 1843297) (lf 1098987168514752520) (lf 1843297) (lf 1843297)) (node (lf 3293509) (lf 8781541999571487998020) (lf 3293509) (lf 3293509))) (node (node (lf 127005875364007) (lf 123158724870216) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412634141899923931268) (lf 891802896575283236) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 792716001010778134) (lf 16040911015) (lf 16040911015)) (lf 810737553325326360))) (node (node (node (lf 10000375941) (lf 900825489529700416) (lf 10000375941) (lf 10000375941)) (node (lf 12148170899) (lf 7527172400960118521908) (lf 12148170899) (lf 12148170899)) (node (lf 5436448841) (lf 1044943975603830854) (lf 5436448841) (lf 5436448841)) (node (lf 16577880247) (lf 1108016358136594464) (lf 16577880247) (lf 16577880247))) (node (node (lf 46731190509587) (lf 7379481339386699038744) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653868811560468630) (lf 137998641561608) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778333) (lf 108856349032456) (lf 778333) (lf 778333)) (node (lf 3211529) (lf 1153052357631524902) (lf 3211529) (lf 3211529))) (node (node (lf 3825475609) (lf 11677319212) (lf 3825475609) (lf 3825475609)) (node (lf 4228309039) (lf 792718756500865044) (lf 4228309039) (lf 4228309039)) (node (lf 1892581) (lf 1107962482066194444) (lf 1892581) (lf 1892581)) (node (lf 3293529) (lf 1153051260267364422) (lf 3293529) (lf 3293529))) (node (node (lf 3825606693) (lf 139653010145376) (lf 3825606693) (lf 3825606693)) (node (lf 40136939708425) (lf 1130511269750145062) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 1153018271696814102) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 864780749122306076))) (node (node (node (lf 11208351879) (lf 112163273277516) (lf 11208351879) (lf 11208351879)) (node (lf 93091568025198314593337364) (lf 7896107283534492270646) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704933445) (lf 1130533264412213352) (lf 5704933445) (lf 5704933445)) (node (lf 17248985273) (lf 8560081973902582349860) (lf 17248985273) (lf 17248985273))) (node (node (lf 99516071190661) (lf 7822320290746845429784) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416639129) (lf 138001997414408) (lf 12416639129) (lf 12416639129)) (node (lf 2056403) (lf 792724797103849480) (lf 2056403) (lf 2056403)) (node (lf 3522845) (lf 8781541988576371720240) (lf 3522845) (lf 3522845))) (node (node (lf 85837127663781805736280084) (lf 116559910174766) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806208974138999439392) (lf 891797948437413910) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 7047258181) (lf 1153022669206519822) (lf 7047258181) (lf 7047258181)) (node (lf 3408241) (lf 1153056760375722092) (lf 3408241) (lf 3408241))) (node (node (lf 24741897609229) (lf 918839882200645676) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035271) (lf 882802294390292528) (lf 128107132035271) (lf 128107132035271)) (node (lf 8523735087) (lf 140748494503968) (lf 8523735087) (lf 8523735087)) (lf 12215148598))) (node (node (node (lf 42334217805837) (lf 139648916504700) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857885867424759972) (lf 8265096213702441074752) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653250196) (lf 140754334629998) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 14020088513050138345532) (lf 8781587017975575740452) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 84023517546404981246148614) (lf 112160655638556) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548459) (lf 747682759690207244) (lf 1548459) (lf 1548459)) (node (lf 15101305045) (lf 882806686598234120) (lf 15101305045) (lf 15101305045)) (node (lf 3473719) (lf 9076689898154307928120) (lf 3473719) (lf 3473719))) (node (node (lf 1368227) (lf 112162400469046) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 107762541953056) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 1107966880112705556) (lf 15369543845) (lf 15369543845)) (lf 3416479)) (node (node (lf 97318524510351) (lf 1008922871206674476) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939109294114947140) (lf 1130538758212337712) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449747505) (lf 1107982273275625504) (lf 7449747505) (lf 7449747505)) (lf 17046986878)))) (node (node (node (node (lf 1597587) (lf 954862087988478004) (lf 1597587) (lf 1597587)) (node (lf 4362477615) (lf 9371900848231422787630) (lf 4362477615) (lf 4362477615)) (node (lf 7449747527) (lf 1130517868833275972) (lf 7449747527) (lf 7449747527)) (node (lf 16443662517) (lf 140750776483872) (lf 16443662517) (lf 16443662517))) (node (node (lf 114361021612172) (lf 10201563160) (lf 114361021612172) (lf 114361021612172)) (node (lf 135802505339063) (lf 963882478765523020) (lf 135802505339063) (lf 135802505339063)) (node (lf 5839167513) (lf 792716001010696200) (lf 5839167513) (lf 5839167513)) (node (lf 3187075) (lf 8560118003799113007142) (lf 3187075) (lf 3187075))) (node (node (lf 31338296188951) (lf 8265006121918684200988) (lf 31338296188951) (lf 31338296188951)) (node (lf 8389107765) (lf 891797947900542990) (lf 8389107765) (lf 8389107765)) (node (lf 141302345474257) (lf 140751447654408) (lf 141302345474257) (lf 141302345474257)) (node (lf 3227975) (lf 8781695121958818873412) (lf 3227975) (lf 3227975))) (node (node (lf 1035927981061849222) (lf 117661435084876) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5839069255) (lf 1044925283906158628) (lf 5839069255) (lf 5839069255)) (node (lf 9076870068535266164902) (lf 1062931982679539734) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 918823944382414872))) (node (node (node (lf 13221666949) (lf 1008913531800387648) (lf 13221666949) (lf 13221666949)) (node (lf 16308920467) (lf 8265060178308352278580) (lf 16308920467) (lf 16308920467)) (node (lf 14027432137) (lf 1071965573368102982) (lf 14027432137) (lf 14027432137)) (node (lf 16577781943) (lf 140753998102560) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801187861) (lf 9371729699350954491928) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772813337) (lf 16844587016) (lf 31339772813337) (lf 31339772813337)) (node (lf 778267) (lf 130849265942536) (lf 778267) (lf 778267)) (node (lf 3244301) (lf 8560118009296671146032) (lf 3244301) (lf 3244301))) (node (node (lf 10268885140) (lf 13422362668) (lf 10268885140) (lf 10268885140)) (node (lf 12953575599) (lf 1044920335634071572) (lf 12953575599) (lf 12953575599)) (node (lf 1876131) (lf 8707601870102859120652) (lf 1876131) (lf 1876131)) (node (lf 3490139) (lf 8781713142954398154832) (lf 3490139) (lf 3490139))) (node (node (lf 7046897701) (lf 1008901980485435436) (lf 7046897701) (lf 7046897701)) (node (lf 57729259986953) (lf 1044926383417786406) (lf 57729259986953) (lf 57729259986953)) (node (lf 8389500973) (lf 9076626829067826954262) (lf 8389500973) (lf 8389500973)) (lf 954852741669879836))) (node (node (node (lf 13356032135) (lf 963886881576763476) (lf 13356032135) (lf 13356032135)) (node (lf 99517816152213) (lf 8265060179407863906358) (lf 99517816152213) (lf 99517816152213)) (node (lf 7852433477) (lf 1130537662458789992) (lf 7852433477) (lf 7852433477)) (node (lf 140753999134904) (lf 9076590807967389319204) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 117108525670533) (lf 7822338305145354944536) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526425) (lf 138004279394312) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956932425629850) (lf 936839987327189000) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3391789) (lf 8707800048277673082928) (lf 3391789) (lf 3391789))) (node (node (lf 846763051944411276) (lf 139649654702126) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 141300197728433) (lf 1130533258909286422) (lf 141300197728433) (lf 141300197728433)) (node (lf 7852564549) (lf 6789077440436839301140) (lf 7852564549) (lf 7852564549)) (lf 3309941)) (node (node (lf 59926403915789) (lf 918844280247222316) (lf 59926403915789) (lf 59926403915789)) (node (lf 127557309112518) (lf 936845489918836784) (lf 127557309112518) (lf 127557309112518)) (node (lf 140203773485231) (lf 1044926379994693664) (lf 140203773485231) (lf 140203773485231)) (lf 13423370312))) (node (node (node (lf 13758472331) (lf 6420169582758764707864) (lf 13758472331) (lf 13758472331)) (node (lf 9002857885867424645268) (lf 7822338331533634011208) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7986667591) (lf 140754334695542) (lf 7986667591) (lf 7986667591)) (node (lf 14093884496544902529086) (lf 8707908128071660404772) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 100615582834823) (lf 10469998620) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564843) (lf 1130517865075179532) (lf 1564843) (lf 1564843)) (node (lf 14832803997) (lf 1062950674377408520) (lf 14832803997) (lf 14832803997)) (node (lf 3522875) (lf 8781587028970692018232) (lf 3522875) (lf 3522875))) (node (node (lf 3557138469) (lf 12214829110) (lf 3557138469) (lf 3557138469)) (node (lf 97926090784102505085681668) (lf 129752774836256) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274567) (lf 9002749779680795328532) (lf 7047274567) (lf 7047274567)) (lf 3539325)) (node (node (lf 105015240155279) (lf 123153624596524) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912724082885) (lf 1130511270958104632) (lf 114912724082885) (lf 114912724082885)) (node (lf 7047094321) (lf 1044936275599491104) (lf 7047094321) (lf 7047094321)) (lf 107214463729708))))))
set_option maxRecDepth 524288 in
private def p27916 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39aa1d7c02b00c61adc3b88711093239f21c0c58f06ea194c73181b11c8a05dc0cf80a58c820eba034c125008e2e745cd836f0056018c35b86b50ee21dbc38886c709320e041c180f71cf20fd422a8461014a34ec6be803704da0084076806902ba0c3a848c4990c6318c4031508d9cde42342c8908f9c8a06c4842508da10a41fe0d881c31c8a39540bb907f03391b26025837109020e8438d87210ede1d4c35a86c900c6000407b4e7d9cf2195473e508b8b5a172a844c2a3033d421e2d685e6a10b398c841c65b1cf940de0e8830e875739ac1ea83aa8c6340dc388462d82ba03b2298c6310a6218b2840c02b093141fe83a81fb20fb39dc2128d54a0f716448045077a0ee39ea83cc3710b0a11fc1d050778c9e39f283ac1fd200941ce267840e89330dbc2af845f0705125e24b84cd09313f6e02f8fdaa0db112424a45eb88c20e0a242c3730bd503d61b883a101ea41b439042b58b0a12141d042b385660bf415a50718016001c084506f800e042a1d3c375074d41b63a986c884ff01641d5427b84fe0bd413d506b89ee41a628885229f73017c7dc506781aa13fc2385065887a1742831d061146a0c8c4e2506186320c4c18a89cca0bf132426183450d19043e09c812f1ad5043608780130219401e31d9006a0bb417482f8dcd037a37fa82fc1c10392372a82eccbb196606fc6564e3d9c7a375c1288d78a0b705d401c8186a0b341646b581271ab54166098811b1b31415e05480e48ba313dc29145cd8ba214e42e647758ef61b8e3ad86e28dcb1c3437241f3839a07ca0c7c577031d1ba623384de853f07cc3ba87770dd10a6e14f829b061d41561a182aca0a702a40854eff8a6e14e42f24efd8ade10342e84efb9df63bfc2f68efc9eef07cc3348f76a0a315bc7d5504f8baa3bba76ecedf1dc217b476e503585e240d43b9504d819a411a0d0c59b0341412e34c85288a570dcc27b84f9073514a629584c30a5141263c586ff85e21c3437f429185221e1c37ac76d0de9411e27f835482cb052c0b2504588961832342c6850bc5410e19f8362a08300542a9503f8b2e179a81ec37100a60e823aec7530eb940ee11a830ea07305dc2cb85528d0f1a1c2f450378ee21ada7b7c6671edd40d63c186f88db305c436c8182a0670ccc1a75031863219ca338c4e70ce140be1b78380a05b1dbc38d502b8996137420846738cce19ca814c129023a04cc6af46718cce19c2813c667063e19ca812c4fd070a1042811c66b0a2a191c346473586661cd2810c3230b8619da80ec51b06a612e63a387490e110ff6289901c87f30fe425c83fca03f13c42de8f6ea03b19ac34b836d86821a3a077c14908c6055a074c0e9001603ba1b5c36d05e60daa351c03f07291a8600286a30d41406e2d983eaa02f017480b50198a361a0c7b48742a02f0dd42478599075d40561a38690a02715a41c950118ad616a2807cfe90d7140260bb9008a01b07ec805c1770b3a0672804c2a1033d401e1a2868aa00b05dc2c8819ca00713f420a50018c4a19827ffc37507ae163c1d64ffd846a0aba39ac31906a51a9e353873509611a4633586909ff705dc0cc4ff986e605d402080209fef112426f4ff588aa12c27f9c3d511ad1d7e2b7840b07351aa6354875e964f2ca459384de9fe315dc02083969fdf11e42584fed87ae235e2c78fe68db7118446b40ab81560c3a355c6ab0db501be0a7806e9fd707e40fa830e9fd31d4c39a43a986ea0ea27f3c37507553f962ce820c9fc705dc7f14fdb86ea3f6a7f1c19f0b2216741ee4fe1803204427efc01902113f762d685e29fb716741d54fd98b36067a7ebc17703413f5605481089fa710f42914fd181be03340104fcf81920364010416389fe058a7e6c4fd08dd3f2e2cc8fc986ea0eba7e3cfb50a353f161ba859d075d3ece0a58fb29f8705dc2ce81a09f830ca41b446bf8e261d9435f4fb182963ec2395c7830e553efe38a86c58ea61b123a8c7650ea13ef627c84109f771dc43884fb98b3a067a7dbc6cf0e891b7e3bb86de9f6b3dac3a24fb38a023ec619481648db31c5c3a086d89f5f12c47d6c7110ee21cca345c66b0d153eae2d685c88f031e043024fa98de21db43bc45498a8615242f14fa78a6e14e42f14fa58d621df2356c7750b7e1ab43ab86089f4717547ce8fa18c0e1e063c087830ea91d667c185bf0ef61814357c6af0eb13e0e1908f829f3f3da43b94f9d8cd2143c2ea867c9f370b647b24f99856e0c1410a4f9782f205ec1874f638cd217547b14f798cce3de27cacf7f06a13e4e38286cf8eee1b3a7c8cf7f069d3e3e18c831513cd3e3638286ef8eee1bba7c5c37706f2137a7b6cf6d0c113e2605a860f08e13e1e1ba859500ba0eaa7c2c5bf03cd3e0e27a85bf0ced3e060a484f502ad3dfe7b587049efb23d444a89651ef70cac06983549ef313d433a474d81b6051a2f5c573073117a62f485410bd51c2e3c5834f0d671acc385469f8d3e1d3429a4f778d063dd63c486eb8eb61baa373c7830dcd3dce05480209ee311242384f6f8c0a19dc7b6c7571ed71ddc3ba4f698f061e027b3c2f5055d3d9619383629ec70cd4287868306a61b563c087830e051ac635886d49ec310d41abc5070a35058e0a580d502c50d560a5816285c70d5c17183549ebf0524274831702da055a7aec2230bb2181a7adc3e5081d) (ReplayFast.packedGroup 6 0x62a867d0cd012e3baa866cd2b037242e474350cb876216a2864c263030d431e11a8343056143162618494a18703f405950c1899a148a85fcfed1e8142f62308382a177189423950b98ad6062a719c1211c654126824867ea16f15dc0c546a780a2120407ac6a70e4100b60538065005a0dc407a8050800b00cc1b780a7000a0302853c0d30656106628083548827104c2638418a10b00cc8534753840e1d4a028c05121091cee30584990c5e1cec38a50b5867a0d92859c1d10aa542c6235839aa15f15042e350ad8c9e14a2855c62508d91afe2ae80650062077403d86bf205d42a6230811b0961429e230837ea14b3fa43905093a0f211fc849426d84da11b2851c5951f9142863288e60a13f13e4207509d819e02ca84dc55f070542662418e5ea12f15a41cb509586520d52849c7211fd212ca3adc75b1cca390c0d78e4ea11f11bc26a8410a113133c291507f84523d8a242c46b090941ee2c885a8a08b2e5c5cc84de9f330d0c7cc50239f760dfa810c5650b513d9e7b38364a03f15bc1cb501b86860aba7c2c58b0b521a4c7d34f839f4e39e23c1c07d00411dde34c836a8ee313ec19581648edf1a4c294476d89f605823b3c4cd08e11d6e3ad8e570356391a3adc1b3038a39023acc1fd0ea7165c0ce40058d8a00123a4c65506d50eb62ce83ac8e8f163c1d640ef89d203ba3a0c667203d1cfe33387588e7b0c8c7c2440986e6102215ac371056919e6333902082af05240ab41838cce19e20b8c171030505660a4815882b705240ad4155829205521bfc36f06fd0e861b883a08cff19a433f46818cd21a0233ec6690cf91c363338f828ceb199c33a46778cce19da341c6690d0517ae1e285ea8daf1c3436b46fd8e921bf2397c7490e8d1c9e3a4872e8e031d2439346bb8e021aea39bc7410e6d1c963ad87248de31db437846fb8eee1bea352c7770d491c8e3bb872289831e0c260473b8ea61d9a35ec7710d791a763b7869c89831cec26046fd8e7e130237dc73d09810bc637e82f08d4b1bec17840058d4a001234ec69d000939d60a58e74a03316541d34717877a1c5a13fc37504fd063e0ba818ea02719b4822500986ee406a351c3730d450db6335836c8ebf0dcc3af4ff186e6404a7ecc05b20113f0e2c8901081670534059460d8cda18320eac17903a91a2633586888d1b19ac346468f8cd61a3a0cec1770339066e0bb819a87d70ddc1f5415f8296057a0b0c14b02c1059e0a58166831b05d40c6418982ea06220c5c17503150e561b9839487370dcc1cd45b78cde16da1d6c375075909060bd8240830f05d40c34f79864a3de21cbc373072d0e4e1b9839281f3016c07c448f8b32123a7dcc05b20f52e6e02b8b9a9cf70d148114e7780be3f0a737c3731fe1102620483969cc70c1417f82ae9cab00842a2819c84c309841874e4589323eb425a40a586ea02922f5c0330bd536a62ca8fe6999b1314248476b852e0c3a38dc51520291b2e284901881f305dc1558fd881eb1a8438e406980d233340e48e6301ea012c83f8e6e81eb01a466681b51c8a05dc0e48e632112395407a8e7d00be16747dc8da91cd606741408e7b03fa39dc241812501f21b2c38085d50ed614c20ccc71b0ede1ad403140f580d2333473781b51c8a05dc0e48e63211239540cc8069199a39bc1df857f06e236a4092848107421c6c3b786b501ea0004031508d82ee0a8c2cd819a833f05dc0cf819d052e3faa735c1771cd517ae1b785570bd50d367c9834ca10b0dc484246e980be3f12234c4690dd141f6232838386de0e0a0ccc2a100b641f40cc41a180b605dc15581a0a0fb07ec0fe907ca11301a40e38ccc9cfb05dc73e508589020e8283fc04920fe05dc722508382ee0a8c7dc507f8092011c7228da91cfb0a847dc4e7380b23f22735c59b21111a162d6868480d333347398e7d0b1e01a41d883c71cd50ebe24583ae891f0dd402e848f075941de27e84709cf3162c2d44e6b9cf239aa73ece6f00d20ef46664e798ad216a23b2c55f08ca186237cc1cf04151aa63c186f905e101a6739806900861aa402f805d1c8a36a466687650ca6196473d8e79024a0a342c384830c1618bc3b587010d9603e23b2c05f1c8a33340d88e628007048400140c1814e046c230803301811aa6739806921061aa2388c12f08c612c2354ce63199a1c44731805b1b5239bc66686a920ed1c7e2b2908a8e2306c472246a985121aa2046c36f02620232034c06919991b060bb8fb888ef1904159447388e6131423b408d88c200cc25887330e6e1dc43a087110ed20e0c296862e809f190424b4003809e0dc424083a101ea1c7c00187650d8202321ccc373073139d627f81609afb14e42f34d55860a082a363c76f0d8d34ee05380f6973707ec80243af890e137a034ce7300d22e6c1d78e749737156c73c86591cc606c47228591173641fc7374b9d820605123a7c5ad0bc618cc2a94717809641e2034c0691ce51b261ea85a880d301a41d7c3af21091aa609285850d910ebe2b281b10386391472a81770b2206740fd85a91aaa011409c907f1cde0f541d78e6a8a6b1dc43a78534875705dc0cf406980d2423a1c0c6a90e2d01a684683811cf6163c1ba8e7502ee067c0ce828106862e6c7319009052e36a4241806907552e6e2c78177033a070c09c8e5503f6355402283af1fe6)) (q (ReplayFast.packedGroup 6 0x266449f85bf06463df44c1822d12a644142eb91650cee1c3447a832922c545960e687730ef61b9c37186af03e2078c0d48602a2c713842788165010a26428b0c2eb2291457e34c89969f6702147d94f9b845a3e6a8acc1cd043a079a8a9c5c309e2060a887c5130d26149233cc4f10cf13df68a9899702da23d48878113127e0c541149159132613fc06a8f7d02c205fc03880851332264488684e70cf21dd40f45159927e265c11488f5062a138c4cc85bf0cee1de43bf86f10d6645644b2915d81a6456e16e8146a2b30c54163817f0c260d3c1748254a2af194424b515587c60fea8a9c93f22a613e44c884fb11ea01dc4cc85c309c20c5433c877b0efe1b8c35786b304521cf40f482eb069e06fc2178608a2a724fc8a99155085611044c885c10452451c8ab5155a2a6443c49f915522af1a4c4cd5155866a044c18a91490f0a3dac29184cd133216fc386867311ea3df4307861320ce264a8a9c93f0a5210ac2208991045217048a3899b2297144c292510fa21e26628a3c3350baa143c3c0510f8692443c44a816f132e24fc8a5899b066a0c5411485bf228e19dc8a7d14f0ee5451e19a84f1132202147b9832b12ca0b241a787031ed2451a8a5c4fb0d26144c18a8527085611044c8822922961d028a8c34f0e06453e7b49148a0ab065482a514d866a1a028a5c5d30bb21a3c1a38952a293143c88d5147888213e429185032235451616f8776a2870c7c3098674a2831a544cd513f80ba051289ec44109f2148a89bc2c7226d44ee20891398ade0e6237ec6fd0ef944de115834ea24f08cc89351358b7a44ce1a791319efe19da897c5d50f0144b626a8414a25716f41f1867707ef1c041fb512987c60fda893c6132201449606d8470a2030c7c8808674a247165c0cd51218a26148a88fc44d016544760d38e90a2371754341428f83260a3a88cd0890829445e2eb8780a22b0b7c1b546f78dd61bda889c3410d2a0da23c0c7810d05444619e82d506c5443e47a898302d22252886c5bd1321442e2df870d22131dd40f142f18466064c17886eb03e1441e19e82d506cd441619d89528b3316641d345dd8bba1a0a881c0b902ad44067d48256a1ff112423650fd80e2056a87bc69921ed43ee7cf8f78a1f303841aa50f785b60daa87ac22d067e0da2879c62b0d0143c634c90e8a1df133423650ed8a221492275c31b09d601dc875c0bf02b543a627b8524a1cf16440cd47018e021df2872c3eb09bd3d9619e82cf1ec9437601e8186a1b30b543bb4d3f990634fc0de8d40a19b15ac0c4509b89f63ec27d7c189030e14dc003819c9ee713ec0b24f5780ba0ea27a9c3430ed608527a4c13108c200cc7d783829e6b01547b94f09815a0082759c5130d19356602c8da89a57119484d45639ab2158c3a98d2b1d651d4e02b87529a5734ac0d881b51e123d5c7a4462d806e18b40768f970f05364635486dd03cd35666ac8eb31a5636440d88f089e47009c1e390bc9dd700e40c54e878aea0622364c5690d9136467ab8d911e91370e2bb90d89b23356475981b51a5535666958d59008a437477590e51e923cd478490cd1f7219646e18f5321ce364408b81b91d0e3f0c1d880630d6e1ae42318fbb1fd212c424c84811e45439e8728f491e6a3c2486e8eeb1a5642fc0dc8e86a17f00f485f4f359a5643740e18eea9e473c8c1ea8f34a1cb34ac86e81c71dd518b601b862ca1c715dc020818a84e700f42ba82730319438601d8394891b12347e450df8aee01041cd50dd8ac607f42cb8d7d0ac607f42cb819d000e34ac86f8f490382437286fcd2b1eae3c240de90dd83163a1a86dc26b031943660208398a1af0f4c20450d58ad20f6420450d3808242e2242c03f0909102601d8408a19f15a486950cd9a56008c01480271d0e364485fc56b20fb09a40c6500d80be3fca7a7c05d11ad3d062c790be9c670f642d44d4d846a0ac2637c58f04fd158e7a78d2b219a008c6378f49219e3d046a6803b007200dc7918e871b22069c0dc81bd0ac63acc7758f0917363ee46ac8dc3008a38cc03186b71f7642f27a0cc6f1e92008c0038d2b201a3bac0d681c303723acc7848e870b223ee4020803d0756370c7918d910502011c08b80a700c61adc35a8fbb0d8e03dc23c907d1e823ffc2408f34a0fb107c83e8f34a01b31bc7a48023000e34ac8068eb3034e06c47438f09008200f47918d91201a3acc6958049025e018c35b8fbb093219647a950bf87ae09fa83ecfed1e820fc4842500d9736356421290bf1e6931be01180071a56071c0e08eeb1d0e010401e8f231b2231bc79a841f084a3d0404b8d5898df155c69583c903823a1c0e38eeb03923c240da8eb318de31b48068e7d0b3a35646e1819f008a045c131806303121adc2ba8fbb20fa3d4a866d0cd1e9d433e8678e870ad60ec469583bd1e6a43462c785a8a19f34ac1d881c1034e3d2475990cf1e6a017c46b50cf877a34aa864d0c921a2067a866cd2b18de31b48678f35219a356486a8f49036a07240e381c11d663c247758e8700be1674864819ea1ab34ac85c8e87034e3acc02f90bf884642fa869c3d5072d4336695900d1e9243347758b9b1d6606c47848f578cb63d5a806c0591a5606d40e38eb3201a3baa867cd2b083e3d042128d59219e3d240da81c703823acc7758e8700ae07ec0ce90d18a6e) (ReplayFast.packedGroup 6 0x8c484884b13be42bc5c04b93825e018a5c0cac917ae0f1c2b285a907ae2f6c0258b4f1702018a5a7c3c70d6e1ad47dd902d21021c5c5f8864b17e9277e2b289df087e16a2425c90917ae2b241e38023001a003c23a856515f22f7c81583f1169e422c5eb836f0aca132c18384d917da2fe432a864f17e211b43068bf50abe117c24c860b0aa61604425870f0b561a7a5a7c58f17262d3c5ed4b9386160c040a7858b0b2208340494b81826a2dc2484c90908e92d3e5ef8421162d277e1858301029e162c2c8858f17da08345ed842523592426484856507120f641ea8bdf17b6107c8458bec92132b2448484070b9924265ef83cd0de62dc223acb9308ea2fa457c89df17ae2b2401f8b37025e01045c581df0296134c26c81c1037a069c5a78be317a62eb47358fb90b222fd424a8b530756120c48488af13ea02fc16889c8969f2b240208b8b007e132c26c8471038206f45f1865917a5277e23a8af917d22e4c01184dd099613641bd855d07ea105c4ef81df171600f45648b3708de0f1c0978f2308c2237c38c8a7f0d76018c0258049008e2f6c5d68b531f8a0e8c08183aa93bf132c26e837b082e11d457c8b8117d11b6636c902e88eb11d44ef8ae0960b1bcc5bf49df88ea277c0e38c5493bf06e45d1856b035a070c0c48bc31816164416983aa8d7f46a45d14475972611d455781dd174e1afc1fa91b915a200fc8d883ed099613647f88b4f08e11afe23a8b0517262abc5d38da915aa07744ef86bf2371277e26e84cb06f60ecc20b89de974f11d455780a309ba132c8df837b07ea105c5d351bf95a20f648d8c5fb15b92e9e23a8aaf03ba250235fc17d013646c410391ae88eb11d458285fb1602162c35f4afb8aba3c8a35fcb01035a06e40e18af715ea2bec1d5856b05a6062223acb05172611d40518ba70d7e17ec59091b1040e06b45df46bf8bf61afc61080411f8706e45cf46bf876e1afa5d3cba70bf630da5d3c1dd09ba132c2ca8fe707a6105c5c081c7184111d60dc8474969f0fb47f886550cb218945d38c1504962d3a5d3c5bd139927ae32d8ba888eb2e9c8d781dd172613740a684cb09b2053c7fc803d0ad6105c0e18fc3234e11d40d68bb5166a2f2c1fa846513d53f0e0d68bb0974f070c582858b03ba05340a7875307562e9c7fc90cd1f860b4c1d88b1917fa1afe1fa86be974f162c1d584d309b22e3c7dc8e6b16a22e9c24a8483024a0b5c45751bb860e136473591baa37b054c5bd51bba34e18328dccad100822b028dac2a120e12c1658285f1236946de8d8809a9a77011c08b8d3aa36b2e940dc8ae497030fd44a04b05972613740a6814b0996053c7fc803d082e17c46148b05168e0fd40ee890502a62e028d8c14f012546b60498b16972713740a684cb029e2e4c5f48af923562e2c0ef91b1235a105a8d8cb8b03be05340a791b107ea2f5c1b9802102ee2eb48d9c1a7159146ae0a6814f23652e4e5c9814d029e46ac0ed81dd15ea46ce0c581750a7a00828d8c14d029e20144038020a35705340a787d1235546be8d781a303722b128d7cb89035a2b028d6c37323571f3c0104b93972605340a78bc3235600840ba91aca3572e4c5e191ab235b068c5d151ab8a7a062a5c9c14d029e05dc010853d172646a40c58ba2a35306e45704b93899613741b984171726132c26e8373082e076c40385bd10252e4e29e83732352077440383f503162e4a8d4c18b15e903d623f80f520f1469e1358188a34b01dc0ac50bb89d2440a071c0e321750b96272915483d30f841ed858f1f9107960f482e503c91bf633386fc8b5f16bc1f551a381a609ea8cdc3150436466a8d0ccd11cfe06d47244fa99f52096a8cfc44501410bfe1a382138c721454346420f84260bfc107519d81aa39d28bcc32b22f1466e0e681e6a333056c038809c8dfb1bf433b519781aa11ba8cac5bf0452451a8c9c1010289464611485c1228d463e11485c1231b10bc8a3518b8a261a4c1a3868e9ef713ec7bd5189869e1b5636a8680a30f02140b0518586821a5c8bf51838b36066a8c0c0c508a202ca8b4c2df22d145fe19382d906cd45f610e81cd0b8201dc0f3436d8a2a0db28bdc33f045a0d8a8bcc0d302bd1e0621c8780a2ef15c40c5517589ea16fc8b286769f370cfc7cd5153864213ac30986d70efe454a8b9c4f10ced36460e68d90a2e30a8402d8fd4a2df087488b46dd8d521b740f1516385b60d9a8b0c05b1ff545067308eed220b15c40c4504782fe07348854f7d8c761a324a9c4f721d91bce49f89991efa260c4a99141057216fc19182d505be25d444a8233044e05fc82382530de61bc43718779220a07a2823c0b5017202f447a89930652411a8afc22702fe078c1778254a2830b6c4b251058cee1c3403884e711ea426c4cb4953933224fc2df83231efa260c882836b22820d8c197833f0682266c4a987851ed619dc386916311e9254e4a985d70d0614248af51419efa260c4cc893f06460ca419388f512ca1c343b98f692282266c113817f22c2442a8b6c70d22d71dcc7b49167867245228a0cf7d1306441434a836aa20b3df44c1910513360d0410b8999127e16fc19191670ef61b8c8a08367064e25940bf81e3039a08b44a951419efa260c8829140a2d30ca41b35167868216fc19186770e1a139c47a899706521a5c1b35105842e))) (q (q (ReplayFast.packedGroup 6 0x301c0da8bb0964b10945724b05958a06a45604b03839206c45df4ae1837e0724560484b95ba06f45cf482d8fba1eac0b687f08d7f05340a7882d105e008223ac56521a10ad62c985e6805b2b840168c25160a0ec415a86b71f761ad481686bf1876212c1ee42b58d7e30ec025802d184a0ad45d18035160a0ec423a80629097420438b91ce8d7f0ad435f4475826a2dfa15ac02d184a2c141d882b5189a212c0038023007200f423a8ae116862c0c61d83d718aa04bc2f587190d7606d40318bc3008a402c0fd8b249607212c570804b007a2d0c0118b05076204bc031884b160a0e7401683dd184a00f45a1846115c204bc025802307621adc7dd8d2b16ba31a2425c84b04e62c141d88b0318aa0ad462683d718762b84025884b168604bc0168c2508c22d7632580f50ac5212e15a8c4d160a2c0c62a8ae107ae30ec0168c250ad60ec417c830718d24204387902d0e2e31b4425818d0ca609e2425cb05056a31341eb8c3b15c20ec40168c2518d24204387902d0e2e31b438a8fe908be1364265846d217e212c6058113036212c45e1848116b92c0e5818ae096bb03e45ae4b038b422c0c61d8375216e4732581c02d0b422c141ce83dc84d315d486d402d960a0ad462683d918aa2b840168b030132071c5f4402d856a313458283d318762b8402583d918aa15fc1d8814d09a6132c26c814f23a22e8c7fc80410aee09a45a191cd0392015c02d8c0b164a2d7424990db090200b4634847108c62172134d1d1174615dc02082b5189a2c1457083d918aa07240c682691815474615a8c4d160a2b841ec91d8960b474c58291d5164a01648e851d5960a474c8ea8b5d00ba47428eacae123ae03c48e9808b00c2475461285592399475e58291d300be47468e88c3aa3ab2c141e38ae0a3a7474c62a8ae116fe0f4437951d3856a31347f68c3b16fe1bcc8e8c3bd15c1473e634864b18d942de0a6814f02ee017c01042b5856a2c948e88ae1216e1afe5d181a7038206f45e18c55169e302a15ac2b51606473c85b86bea39f02545f450b7856a2c0c215803909ba052c265814f011242dc20742b580e2473c59291d3056a475c5e142b595c201240c891d5004a473c59281b1239a302c85f8b4323b6016402a8c3b16ba045c03186b5205a0ad43298c6ca3b7475485f8b430ad62b84012814d029e3fe46128b7f0252018c35b8fbb1a56469c63451d595c22e8c8ea91d9838231528ebc05708ea472e0fd91caa3ab473c592807123aa2f0c5cd8057079d47565d181a715c1474e1e68ae0969f3ee42c884d309b2017c5a751d1884230ea8e7c08b00e210ac04e51cd978606d462a51cb829e015c04951c989ea0c9433b51c797f206b45e74bc797da06b45e347c5a38e1edc3c6816f0f89471e3ed91c582d21e3a8e1c05f201547060f187078dc61c1a8dfc4d309b246ee02f859d1cfa2d3a8dbcba5038231628d8c1c3176140e61e78007159240e45598057236242e48d746c9802a005c2c586c8a3630f3c81c8ab300ae2b1456481af15b946b61dd8ad4a073022c04d4af98b5a165c18083070aca2be481c8637056141ee31c8490986716448104b7b85ae040c32082b08d433ee45b040b79f761a8405b837e95f305dc364c565060e13642d685530cb2194c30643cf879e028a2acc58f0d910f3e5bd83cf20f62b742ac84d309b206b40e18c33177e301c2ce8e7d15f12dee1e7907b15ba15640a6814f16f63fe47e14b7b986e2b7461083b716f512e625c8f60a357070c600508b88c203d283dd08b08ea46ac21f856506160c048db907b041946ae2e68474a35306e40e18b8ea15f0be418390cd235600f413c508b88ea16b4854908a95eb00a40128af4a15315942e4508b88ea0f3c2ac8add0b5a06b40dc81c3177e2e7c60381770b2e15c48d591bb1fcb003c2a94b7b87ba1bcc5bd4c33835a070c5df8e6b180d2e9e2c585e296e3193c578457d878e0ef460d43cf88ea15f45d383cf16e20ec46d483d117eb2b541da8ad0879f15f41e783cb15b10f3e2be8ba707620f3c1df8c331ab2027a5d3c57d07a22e9a5f8c30b0602053c0498fe504fd2dc62b78b7096d31bcc5b44ba795ca17d42ac46858b261a122bec559029a053c2be8ba715a23fe45ebc1bb15812e9e0e38558970300fc82b4b71880e422a2bec559038e15f2425c14d029600f4073457d838a2abc5668031037606bc5608ac50afa17ac24c8ab504e62ba22bece6b15da15f426984d90e1e40b42fa8ae50b2e3f6455c849500a23f2456a455990962f8c2ac8bd303922b225a9c4610f81156623a884b17c615645d38b710de605340a78b370042212c5f1817502ee2e2c0d48bac966f0dcc1ba83dc8ab3212c5f184d309b22e045d68e6b17ea2fc45a984950ab20ec41dd83ad17b515662418ac90ab205340a781c117163fe401e8bd7166e3c8c7d690a897e3053426984d917bf0a840888e7d092109b60a6814b09961364073826d01c92e9e1d883c507962f5c5ef89098ade24225c0c1b515912d3e7358af9892a3f224efc199056915662ab855917ae01045c54909880e0e5a425caf9029e0534425890900420dd45ed8ac900960dcc5eb83b300622d3c4ef8bd30272018a4efc37517b60dcc5eb84d30996136432c865317e211b45fa849108be11fc42f4909959205d45c58177034e2eb2425c4750aca) (ReplayFast.packedGroup 6 0x303c0de8ba5007210442e64029811a008c00286290ca6192c0149177000e42ba013c023011a30fc619826d09ba472c26584d309b22c9c1d88005004e2bd45d28043037a04943508c0e811b16443ac81fd002e016c57c819a80870114639819920f1009e2b2859118660ec48e584dd09a6132c26c9177007a0134003818920ea0eac1698b27187e31cc5a38c29181e011409c908a8047009c2b2859118660ec48e58005029a134c180830709b2010c8bb803d00720134003802303120eac2e682d307da40ac85783d70c961244158810b0226029458c8b2d163e2c6c586858108fe0232052c045084a018c59e8c1b0d6e118481140438b22472c00280430ca6030402f80a50d81030626e84d30996136406140439866472c26e84d3099613640218b1301822c4c1eb842300d1010e26985911866472c00284d9037a010c1ba805f0d820f5c7e490b7092a040c8da8b1908463012021c005037a472c021865b188a00148e581bd0086196c2128b2e84db052c0a7809907b600ec2068088804f16448e5800505021b041d5819b000e07f48bb8027005209b45968425188509b600285910502066c0fe83ab000e45dc013802909a6136436091cb09ba132c32980c3808606f458980c1884a4112021cb19084a3002014cba518e606f43298c0e804f472c14086c10b22066c0fe83ab000e45dc02d804318660ec40028027174a2d8461f81250e2e00a40cc40278b220a041d5805b0d82009c14480c1084a2c6432d8b2e8183300432d8c44804f2c3c2128b56800b029c0028c3323962acc26984d9004e2ae402d80f920ea2b94060849107ae108c56c40c1956616447e4907515ca109456a4027800a16448e58ab3004e1b040cd8b2515a9009e0788301060e2dc415840058602132c18384d9158a009c55c8005156a046c0608acd17120ab40a181a5050a45dc02691b908de118446640c195722ad408d8ac509a60c0418384d90ca6125415b8aed051a120c09f88ce800b009c55c8ac509a60c0418384d901862e243298495056e2bb42c3828d0906001435f86c915ca1a442ea8a64800b194c5768023007e2b4400282a4804f2b1401380c11712030e01e91768183053432990bf02762bb4560858701820a040618ad104da001401a8007021611e4152c6590e762ba2061c14d029600fc16980e48183134c26c8fd5021a01742484027804e01345c480a78cb62bc2026c04122ed009e55a8ad1000a009c32c8b8922ee001c3258acd158a05341808307055e2bb408882870b0e11e40464027800a2ad4019836f158a05cc2b28ae90abe126438780270ca62bb42c3860b0d3e16ac2e4402785f20c1c5c48279219900161d883b308ea2b52001c02d029a17ac001817d0ae245dc01e8039234e001c01180410312090c002802723722b7455a8ae90aae0f1485e84610e2a1b147f4875d01821d9455c860b15da0a94084811102263fba013c027167e2c0462e8c21025e11842af8f230e2a1b148de80c2804f06d41e88af7166a2f2c5da9081025e118438a86c50186054c5b64005805a000c2b88189048617ac8d39177008200f42398023000e00e40be84d309b218c48e58e6b092a009c026800516422c345958b1b07a2029c840404d96b22d545988b65009a2d8a002c005090631846178b4d0aae3c8c053cfbf018100163f480a7169a001458540a788e6029c5a58b3b08be269a053c00516022c2457e804d87a242043058bb0800b04940228065000a308461683d10e22403c031402789a6136424a802323722ad45578ab915662bb41b780c108c2029c032804d09061b0c42e869c800717ac582802715ba000c3188ab91cd62bb424184d309b212540bb814d029e2af4090889b0fda04fc01082d7007e3f8c3608bf50de5000e2f58b05004e2b748e58ab30c622ae402f8ad5235a15fc55e800303d62d0a013c5eb160a18c45c780271096017c61b80571745212e2f58b050c622e3c0138b9f0052049402384d309b239ac630849510961ad403183b1077a0eb461b484ba05a1c5c7e28c368c63053426984d900b603e45ef402783822c142f58027000e1d648db8631237e2e5a318c41f084a01a404b8b12804f011c0e08b050bd618c44258b33025e009c1b983d109ba134c26584d9216e41142bf819900a1212e2b7837307a205dc26e814d09a6132c26c814f007e42dc010904500b615fc5a88125090201443908fe91fea44e41cd840707bd18c60e083d1160a134c26c91bb07ba2da22f5c5eb0c62212c5bf4631959a2b8456e45eb82fa15c48bb803d0072008c020818904862c0c04b863123722b3455a8aaf15ba04c42f584610e2a1b140618153157918c65df80450c62301c6108b3f078e04e403186bb0e3242141f685cc8c6301141e881c916722ff409786310bd52c0e58180070eb2472c5ae4b0396062b7456281b315992d765ae8bcf178630140e48c48979f303c0e48c589787108c5dfcb2103922c625c4cb8915822b140d28acc97532ea40d38bce96bb2b64559842315c92c165ae8b0515b92ec61c0876497472e8c8db8425164207045894ba38b2e07f48434b8f96b207045a84b2583fa2c925a1cad5084a2b942cb908696072c0c5a14b89971e06f40d88b88971f2ec40d38b8e96ff301c0e08b8e909707244254b5d96ba2efc0d38b9e96bb06d40e08b889687)) (q (ReplayFast.packedGroup 6 0x398a791c641020611dc8e184969c67188430e8ac09afb16445744d2b863a13bc05f815699b70cc41a84cada20a3b02639d18322461a42636c1c11e091b4636886f104a531a66348a2b058e2942634c2bd058228ca630c6210aa52e8e27a832517460a4a30dc4cf0821185e1bc837308d914b630d852d0c2d317619a914898b30c540f14ac18bbe2b020f3c31503cd315600380e697fb0cac5fe4c4d8baa38ba5fec0d317fa45e25a1cb4314a20b1446a4c498366339a622c4211aad310e2b28029204130fe07989ae987711241c28fcc8adb15b42e4418581ba061413d4c378eea19ca617c5150d2130b613a8279031530a62b885c88c4708d4311861f1199309633790369843112427e838508d9306e27e8f70981f165c1d54c0b89fa3fda603ccbb195e06a46564c0588a2137a600c31506a5214642888530041038631284ff01c12ff613c8eeb04e92d1e3078b4697eb0d147be427984ea15d413c41cb84ee0c3c0be81cb03c503860708f7096632cc40f344b7896e19da145c33b0dce0a2a5f8c33506a507860e681e097db1e148a44be99efe0d4a5f1cf7f1ef12f7e27e840e896f12dc3414bdb837e3a425d1c6d717452f5e19d89b697ab336466381bf19c12f4e26b84c908dd2dfe5bf8cb31bb606d46ff4bcf9f260d425e3c4ef178d2ee65dc8e57223a33ba5dccbb9036a07047204bcb89de0c5c5e3c0bb02ad2f0e07f9054977f33d474b81a71cc12ee666481a919ad2ed62a2854b0bc517962cb85e49763070c0e381ad1d3d2eb60d58cda97530c947c04b17889e18d430f8b16974b064c6f44b6d80e22db25d1c77f03052e7e3b98f6908152e5e1418acf038a2b7a141cacb17aa07245f241ed850607b25aecb5d19cd2e3e5c781bd0362371a5c7ccaf034a32b25bfcb7f036606c465d4b7f9bbe0724657425f84be0c3a0f6c337050e07b48244b719d46339c0de8e4c96db1ac414946f5846a18ec157426d8dea09b23acc05b0eb12da689191830d152d96231867496c7117c779416789fe059a5b0d1831cee3fec02d849696bb33540d48d2496b30cc4161835096af0c5c7b14b01816a2c025a1c2cd05822342533cb4314cd2d5618c867496a3191c3484b4f8a1a1d3a5a6c62501b609ea2c9c5930c912d2e2f09014968f05f413b4b438326288a2eec50f0bb92cfe3608496967b04041d284969677131426a841696733e94149428b851607c2596cb2d1f012cd67b58676966713d419281571f4a3de2598c6e30da52cbe06580dd00412cb67c9835295b313f456c4b2b84f6438c2394b278666256a592c07123352c8629b8d7c963f165c58dc05b03392c6618282f704ed2c5e11c860c9607169c5814b1584ee09e4589c03d03152c3e406880f0aa52c362df89ee925713c427a892a8e3718e438d4b0b955e2682584c2c110612c0e3118660956713f41c28ab308d92c06307827c95fb0834574821095f3073c10a4af780760f8257acf9721660c3a578c33112f92bb601c90b895d3015c1d54ae59f260b8a570c03b07352b762de8e3495b30e142074acd8b7e37ca564c4ed0b7e19da0b3c0e102cd2b1618c8aae958317842a94abd86623e5255ccf79016a183c2394ab58ba6181233fc32b0cfd2ace26a840e955f16f48b94a6581b611ca4f5c38508e5242616682e2919b154c31f8197055d21762df8e348c7f18dc31f855286ab0cac1aa484b867645ba3f4c32522151b2e33486ca809b0f1c0264765812e2fc23a7c33b0bb91c46224919685cb10b417246db82d642ea364c31d22051b162b48e328d8700cc85e44cb8642132a205c33908150a4e19282928d7f13b48a146a9878e4202350c0331a5512362ca848c8d3b04ec8b8467f89fe43e2318cf91204d17ae1948162833315cc0cc43ad80be0eb20c7c041031d160627284390a35132e27991a4897f13cc1a691a488eb142421a912e884713b405d832502ad102e28690f28807144c1a2868c861718942384307810a467217cc63b05610a2e7b486830cfe12fc14586a8854b0cac0b142958c4a4492149c4f502b10a262808164850b100c20584de84db0a541748292833300fc85840c38b5a03062ca85e2814f015404940a5802e4102046c16d10f5013609786da80870f4c48440239f8e19da001c02d0006008c021804d0ae2009c1e78007031501360268be303822e2a026c1c71f85010e011903915922b740138bd6804715940118175004e0f3c00b804d0b1a1d3c0118027207202340218bed0386303a021c023004e40e404683cf0086017c0538057084a0292053d1ab17b5029658c81c3162d0236329804d809a008c0139039079e016c02e805500861b245e3808d084a2f6c0d68bb8811b2c5c0d68b14809b0134011802720721644021865b238d01360118027079e001c2b2818d2072013432d86c905a6471c185830100ae08440cd404d8aca008c01383cf000e063400b903902ea0c2c180830709b20ac40218057033608442d685530c3e1832021c04323622eb2021c1ad03622f4a013c03922ed008e0118ac9158206dc0538acc8047008c5c589eb2351008e0de81b917a6196c5fc4005a35e2eb48d98b8a800700b400180050046009c5c4865b1751009e2b28027005315042e44027a2ee013401c90210b9a10fc8154023800a13742658c3300460234014802706ea0f541eb90b7169e) (ReplayFast.packedGroup 6 0x1684327864b0ca6169c2b585650ad226ec4e74aa7834a337a508cceb076633b24e7d20913ce0dac1168a11240628e40bf914311b643fc2e08a831f66481c4e7892715262a9c0a486410c72296c1788a96a2870b2c8a18135199548360bf82cb1c9d48261b5822d241d39b67368d0ca40b481466a81a51a0148165b88d0d075a0ecc68c50d186524342900c4d5098e11b27aad2051ea943fe0a280f91eb33d646688cff034a338a7accf59037a06c47244f599cce069c7504ba5838606f472c49bb8c9e194c2b585652412193c329856b0aca163432585a70ad2483429c90ff0b7e481c1b59201045a273c4dd89f7139626fc30985e70bb23d624ddc36b045a483c4dd89e10936278a4e7c4fd08da13545ef8099082d26ee4dd864116c2273c3798ba4a1ff16fc903921113ca22a425184a913c643fc4f05211a42222c425084a7115e43fc4565211895a12ac25289f721fe27e2907d211078e39b673681bd1de54836907920ca423343466a8d010766069468c91c319cd483e2df85bd12813d160348f45049a3c02906c64f0ca615ac2b29208a4173c2c74481a51d6948266968e89037a3c2a722c45f1c89481e22091fe98ab004c62a520588be3c92901c32723960d9a900d1cb22fd47f627b91fca3ff13e48398520a3fb11b42668524a1ff13f487f4631862608a42df8630a3f713dc7b851f98012001c892429184660a428fbc229180147d618c82290b7e44c460051f384520d3a8f8c2bb069d47be0bf8068a3db163c1d3519780ae40126acc1870312001c29b83aa8deb0b4c37a492b89fe465a3b2cd590ec9113618b844c8db7139c49545dd86761772246c31d0db5114e11f845286df017424640b786de02da8b2c22122c91bf618c86fca2bf0c6c8af44bf864212fa011c4e700450e3624d899c846f0e3411b8020a1571eac0b587909e1324040b588a081c7189430b80e321563c2423951eb912205ac47851e984ee121413a51e7864619d20acc32102b14796081804e889b0c8422651e392e6102c4c751afa35e1f6a553caa7151e126c5444aa78942129c55348499d76212424d8846966b0c6459a4b4d85ba2d32861c011000e022275dc4a1094e217a72ac1771ca93a6606390c299ef1f740b687aa975b2eb474c81ad19ed2eb60e18bac9d1f33ac74781b11d75478628485051365477e7d28678a0a7016c82951dd8b3a154a53cca79093629ea8edc9b123b3126c4d551d78936261a8eac03b072d2b862068ae0a3a703e42484ea78382069c75341d383a616da8e8c6771ed60cd4382834ea39f13542638470a39b0c840ab51cb85fa0bcc13b51c781a6051a8dfc509066a40725cbc3350d950a0e5cb8282a0870c9c821444d864a27720b3c32b02cd08de22682369d2332c46f881b51bb12e5e5cb81c3038e30225d8cbb11d2146f627384e310c92fc618c8bf0a187114486151bb93aa0df44ec51b99cde0e4c351857304f546de2b3856b04ed46d62b4839899fb139c2718a7897d30cd45f44bb1976233f40d781c519b133f65d88ce1035633f28d9c93d099623ca8d8c9451362170c4cf509d8106008211bc2372139430e11b90c2925b139c27484e5125946be0b687a89263139c27484e3126146b61798690a3571b3c26551a9930a05b447b408d811a224c0b588f2811b05bc0464e658ade0e4a570c56f15c1243618b8315063224325eace65235646a40d481c117a946ae73281c903662f528d4cccb036a390a732ce65235206940de8bd4a3533a7c0d38cfc9ccb399472381b1199d3a468d48e8d1d22072466b51a9a35233bc0d98ce8a35306d40d88ebea34f139c27289a2a34b0c5418c881094eb139c2728a74a3373dfc1714be986322fa45aa4289810a0a22147c337051d2a7627384e509c62a728bacce9025e36128b9c013000e03b2630c61d18c145c62658f93180145be19a89b6a287372c8668dfea28308648a042f18672089c18d866905e145060e681f0a273175c1909174a25f438c882905b082544967e78146a24705fc1138e60a23b170403b81e4a2171d3c881cf9f155d1a9630786a49617262c4b6831305c61c147b58b0b1369440607f8195056543e682d90dd02bd43ce4b690eb82fe251a61fcc3f12f9436e2b28faa8e2313fc38850d189fe05927ebc05b1fad42f60c7818d0ae2103a61fcc3f113942ee27f846ea16f184c05f8c969fcb09a42ba8fe48483090418750b3863a13bc87550b1829223f2043c50101a2021a857c17f2281422e385840aa10f3dfc81950858b42198a840cb9f0e191bfe0d48d1a83af0c6c0eb824d048a1bfa83ac17f1b910d9619e836485e3175c0e682f084af0c4c12b4087810e058282ac70320933da462e5045863219da820ccef077633b2352c0b504ad092636f86a50492078a81ccb0d154217044ff4b0d8b7a2c3281bc2c915ca1b22815c5710b8d409e31c906ca04708cc12a445388a61832807c46f08e218841cb500b8a8e15342f14fc38c2613b405e91009f033e047bc80b51f853fde1898f629feb0c7c5574fef9a563e9435f436585aa0d92512c5d50bb22892148c0f305213f8e11d82b096a30d145a84fcd8b1e154a7e3c2f505613f167b4874e9f87183c7b84f67867a1a5431d8f669f7f0aec4be4291867218ac148840a8dff1bfc3bf86729f2b15ac0c64f7d847a18748094e6383ea)))) (q (q (q (ReplayFast.packedGroup 6 0x1ad45758ad30ad60e74143866f0cda134426484d702ea18a4236849108be11fc542885f0b4a154a3a8cad3050e09cc55b86590c962b3c577847f1e9114b633785c6850f1d74460852d0b1a16440c783b11b861d4426883030612135c45490bf01b60abc24888cb050e0ef45774287877a2afc5678ac708fe04dc14388ce91972b5c5dd81b1180523063a8855e881f136c2648411004e103a454c4c909ae0c2a3aec75d0ea22b7c1de8c388ebb1d441e883bb15ad1d463ae83d10c6a1d448718c228ebb1d448718ad28ea30f1431a83c715bd18d60ba856b0c691c4e337866d06ea477236cc66b0bc51b2e3288c648d6b2bbc3278af28c6b19bc33683751f99186610085e88b07160c57346158baa284a308c3f5205d17163378c288b5719bc33580c08b0719bc2f68c2915c5157e2af8ad3077a30722afc3b3078e2b5a2adc08d113a15564c5816911f914d631e849080a72ef40298c348a5b19bc336817506e615dc2a944b180220faa247d00909bd122e21c85bd0045057e194815e88cf117c2af861888bb0d841174459980e07040da8dc6883b175c3654181864616fc01140ef83021552028c6cf1ed603bc7bc40438086014468c43818916166215ac3b1050b0fbc2aa4173827204c464c407b96e206c40d28cd480a30f1c78c404387660ef4686402587de1634865864f0ca63404327865302e63704092804700f6350c01280630c9e194c0b98dc100863be424081250702192c78783ef0d6a1ae48168fe90a5a01442588ea30b060ad478683d91e021d4c622407b8c9e194c0218ef9070243547808c450c9e194c1c090d51e0201ec7518b9b0ea63b142fb8f0c80f7069c8718e688087193c32983810c9605cc6e0812507aa107486783ed008e0fbc2c682851e02435c0218f411a863c2c6ab802500ca018c35b86bd00f6077c8088e68850b193c2c6864b0ca60fbc1c0817307aa3704092841d219e10ac22c8399182a30641428405091e11a2142c38107de0f54327864b0ca605cc6e08125083a0e642c690cf08b2119c27e8c1518321174142848f89160e9a22ec3ef0b1a10542cc88d707ca18d405244599b82049420e839909fa3dc41d3441d9e1e00fc020827b02863634734825111810ad622a8463073200fc6c641738702194c32781731df20f5424741738702194c325864f1e1e0fbc2d080f91d46185422a84631b1a00fc1cc83d90db23c046a1845d08b216240b9804b06e2305c6098e090a5204d428c85c5083e1adc786841d0842106c6ab84c10eaa1c4c76286030402156c2f482b50c7616ac29a861114cd1c4e10b80a28c2b193c329804b01f23a8c1c086150e721aec70481350b8a350c86a86d99e0210846ab80950db11856327865301f23a8c329864f0c2a1b660d68ec48c2b0e0432786530b1a1b1478084211aae382409a84b50a32025c78045c5804a018a299c125090212c21c0c64f0ca63bcc3258f0f1a021aa438c86bb00560e042998dc1024a011c03145338a660fbc2aa901707b515562c685a88a670fbc2c685a90c9e194c779864b1e1e340435487151fd21c3c816838116c60fbc1eb8ef90a6614b42588ea3024a03e46e045339a02012c35487190d7612046e080f91d46069c7348b131a0200ac5c98d8c8a5b162481e43ef830215a42b585a70ca6163432783ef1cda0f1c1d9920519aa19040d28b711a32017c1d543ef830215a41c0c6530c9e450c77942c5824232820b8cdcb1bb6069c6594035806a05c2156cf4301323bb20c0c9bb0b4e0ab4537864f0c96194c2d3856b0ad20ab416282c716c6193c32586530b4e15ac2b482ad058a0b1c734864f0c96194c2d3856b0ad20ab416282c7045606040bf82ad0ad215942b585550ca6192c3278f0f1de63c2c76283830e261c543a8875d0c2a14cc2e283f507de3d1404c8d42858b155451c838104560b041628a5a87033c3c7798e6916c600d4296838107050b1631486410c762a3c1628a970a1a0b3419a8f8f23110b1613d88db151e2a5c05a91a3169a143448689271512453427787850d9e1bcc0ab42ad937615a42b2856b0b4e1554329864b0c9e16841568983058a22a436c82c1145122a6162864f0b1a194c2d3856b1376260c11582c71d8a39a445486d51d4522a657486c12306355c77c81fd084a3c3236ac1a71a010b162d3863b0c8226ec4c1862913361bcc4ca822b0da90ab62aa88a9055a293c12186d9058a234c5a68a691eaa16fc4ea42ad8c8208d4535827713aa0ab42df8f372416120407c8dc49153090c2aa8629122e1b6416082cd1196190431d823511b2237413b83350a1a22a419586810b7e22043c28f6b23911b667798f0b1cd216f42df80350db1245e115827b016a472c8d18b4d122e0cc449186f306322cb2491c92305822d8a48bc917124a278c2df890309ce3d7c0b689e98d9e1d147b049e389ce0c6433b8f550efa248c3588f5e924b2a1c7aa85bf13c9245e31489170c8218e452a8a5d1eaa16f452991ff08563e8a48bc91714ae249431d84f515221bcc19a91f513c5245e4f4863b0a26245c34785d324121bcc5d4520986321b4c36b86af0efe181c557842b23fe294a4f4c6290de61b544f48a8b0b7e3d5236ac3350a1a1b545f8520389f2443a5b1cb631e1d450e1e38d00a1ff13f420b42ad85e60bd424783ad0559273e27b846c9377) (ReplayFast.packedGroup 6 0x3c2a7801b053a10fc4288aaf0efa1ac42658b0e853b0fd425e84550b560c9427a81490cce152c29e83750b1a0a741f185c7155e16f43b98f2b08f6130225ec3f50a06103c2878875097a14b61ba837920f512f6285886a87eb16ac27a835707ea12f43ef83730e8a1b3c7b58293239201c42dc843f08250fd6181852d0e8a1b3c7b5829307ea4722296c5ab09ea0d5a25ec5ab09ea14b428d8503097914b618183730e8a14b42ba884c897b0dd41bc851b0a0a1424427907b10b50c0e2d885ab06061f7c27a8373097a15d43a283570b7512f62f285ad0b560c0c25e88608bcb1f7c21f85b08b8b13f430b45ad8b5613d42d685070a361d143678f6b1752118c7bc44bd897a21322d6c5b10b560c0c2dd87de897b0c9427a848b155e16f425e83f6860716b418183730a3a147c5bc8b771f1516ee19284f5003e005c007801b087e44ac42845b18b5616b61b98e0c8b5715ec3ef4597864e0da22c6c861053a214a2c1c33506a115ee215837306ea0f6a2bac6cf1ed62ae45d44499893211b22aecfa5239114b63678f6b175211947bc440f86e60de427b840f093311bc30780b51665103e1b98379139d0dc60388b3923910c3622f846116650c0e1b98e14853b0ddc1b9837909fa11b45ef84110c1e16e40388ba2850f2eb4747428386ea0dcc1e683bd1e2109ae14e876a842316b42d882108287011c4ef40f5864616fc273867681c7038c6f881bf1bd5038e0dd81b71bfd03061109116814b0b4c8004031a1c600c2029c6c320ed00c601880c100a62b7c31a8ad680a7030401880531872029432d8c46814b00c405285a502ea19b4337856b0aa6003c85c40a5a022300c2c881b11775014e06086351846014c0528c0903622f0431a91c303f62c8c02281750e2615d462f8c0900560a1c09c9090814b014c31a80c118460a1c0528c5f0d52117c38a8fe918ca19ac1b0869b16fa145c09a84b480a718d406085ab18b6014c2f88be4818300c406080e3183a16ac61540e38182038c07a803115ad03d62d58ae681c7030401880e31882014c01885fb17ba1d440da8bba81c700ac0608053050e19ac07180a50b5631c42fd8c7717de0d845c1869b026a145c72240e3818216ac0e48c10818317b402940a58cda0dc2029c03100a6171461e40538c6a014c2e28c5680a719bc33580c10b8a309c633857b0b8a2b8c01582870cde19b40ba86b5036a2f142ce86c11fb23f9414082a316be31ac2b184830e7501360d7828280630134207803100a6312c337866b01c62f840528c4f0bda31442f28bbd036a2b6a071c1c715b5014e026840f0ad614b42b5803101ea01341ce82870cde19b40ba8c4f0286154c2c6859118a6014c0718aed15fd038e2ae80e30e1e40b483c414380620134627814318a203d42b5840f0cd63bac57f83f50baa216a0a1c66f0b161b62018c66f0cd600c45d38031009a103c052826b18ae050c2fe8be4828719ac30c814284d700c41358751009a103c05285f9178a06d4571426b806209ac337830d060619ac2f185e90b2e082a135c75304d62ebc141c1c7158d09ae0da81af1595050e2108b228063107c02680f5081e0294633814318b600c42fe8bee806315ac0528c670aba0a1c7758b070062038c38c86bb15ce012c031842116522e6c5e481b1182242fc5a481291705050e20f804d081e02942fc8c6681eb0134207866f0286308c2b580f50286308c0268c1f0cde19ac2f78ba71855050e0268c1f083e10846158b1d0ea62edc0da8ad281eb171c61340e380621842052c66f20550136052839d050e19b41ee80e318462b7c02582830aea09cc5e98b410c4e0134097846104d6050c07a8c0918c606c407c8bc0850702940718c2315be0a1c62f845f0d521c3c38a902d1fd21c5c2998c6316b603e45e081b10d963022071c0e315a606d40e38bb717b21d442e28c2b0bda309a071c6a7014a19b414180e306e315d4139826b17a6189a071c5c509ae132423680a5073a0f742bf86a705060dc414380e309322bac0e38bf28933126422f88451512160c2fd8aca8b07155c0e386a917f616ec38786510d3e182c5fb449995c6071c5f540e389ae132423680a5073a0f74143866b01c631ac571845f036a2a2c5e287510baa319a071c4d7099211b4052839d07ba1a9c14184990b06038c5754583850e117c54485bf13c112663a885830bda1d4463b865109310a0e1418acf0b8a06d435a8bb30bda1d4460846a78afe02941ce83dd050e136c26481c903662b4c563871d0b8a1a9c2ba82731dd62f4c55b8417156211841fa8a7e8d4f2b4c15c8aeb08be1a9c55d80f90cc11a9e09386a68ebb1bcc5ba47518cde19ac2f2c1fd0bc91c762e28ae28d8700f483e46b5981a072457140e3836a2f32052c56b0d6a1d4421f852d0b4a05d4336866f0ad6154c00d80a50992003c7ca80e30cd6178c361871d115217543ae48a99856319c22f884d10cb16f4432471d8e3a193c3258c7a8e3b31e432a8c7e8d870e74268866b09ae18a423f8491093217544374499850e30ac6338c750056157438b871d1f7612643618c7104e62d223aec66b10b621e443485bd184e118422f8b4504e631aa3a8c30d0ea2025c2b58e79060640442c8820d0d6a0a1c3798b73232e06b45b747518ad639e414386f31706109458846b58b8a2b8c569855d0ea2)) (q (ReplayFast.packedGroup 6 0x2e940db8cf0802f16342a2854b0a7a17243ec857d0b56007c00b800f003608b404c818b1caa057c7ac82db01d5151620785ab088a0ca4888858d06ea0dcc1ee854b0a7a17242a28017001e42e41d587ff9eb2196c7448d2d03723bb23ecc5ab09fe3ec404c8fb306e60de43ff846d166e19643a447c196ba069c0e08eac8a9f153c6eb4791839206fc66a475b8eb61e440db81bb03463a7a3c8c7d9034a2f6a2bec57d0f220d8400b801f001e006c1168e550b5614f40c5854b0a8a17245ea8f590b5210fc2c647918afa005c00f800f003608b472a82df001e14f40c5854b0b921f04905468b86821a2a2bec5ab0afa10fc2c68b370a9614f42e485ab0856103c3f887910b4211ec16f8807102e17546938ee903863c1a403c791100e1d5c7b580f510f217541138ee8900f089c30447ff8b56103c22247f59e7e3cec2fa8ede8fdb170442547e99a3e069c75447e78372068c0dd8ce08fc7390c72781ad19951f6674681a91d7d1e7642384a90f391f4614186f28f8f10b43f146c3864e1b0a38ace611d0206bc72643578d9e1d141ab437786ee0dcc38a47c38b1a38d23e0c7d10b7e1fd22c6c58d1026170442b47b586ee0dcc87f47ab8f6a1eaa3dec5090ff11e462a585450f22178a3ddc32922f6196c87a47158a021c523d0c32906c51e46207847b0fe11dae3c8816f0fb909060ea824088f71b2c23d876a8d971eec23d87bd0d9611ec2a58545003e005c16f836b045a05142f387a08f7b1eec23d86950d9733dc36587ed09361f9a3ddc18d0fe91ee611a8c2c8f670d043d947b5853a1fd23d9c69522d11e8680381108ed71e4425187ec8837106c37d475380e20b923a8d1ab0e890d961a282d50c763f1c1b247358c4a2992365c0d50d951c760bf82251c9d1c5e3098d748e2b02142084713885e455220bc54b0a7a0ddc1b98501010a172420b470f810a059a37ac169206d1b660e6821d0fd11b2e1b9837921751b0e16790b48d3f14048c34635955e16f43bd872507f10be611a834505f1184672e8e4b035a334a2f2c31f1f221afa2e2cf9302ad16c618c8b588af715ec05d80770f2915ee42680bb0f41153e66281a71bd106362d8840f031a20fc273861106e60de414e87b9125620f435f877d0e5e3d8441f418d8c22090c207853d001e153c1b98379031a15ec14e87c71256218431386131ba605fc407457b8c2215ec1a0869522d214f40078243031a0a746eb817f0f5d15ee273857d0c220c7c2f286350a120a742bd851b0e8a3dac35f86750f82183c2e28aaf0f7918d614e87cc8bcb14f4308824305be0dd42a7837306f224ac31385e510d2184c24d8e0510de0af48f288348bcb18441bc83731256142431a861109ce0c7c33a85e50ef918d630987e68c2316c43ee829d05be18442078825238e1f1a308c507086a0a7430882df0a8a14f400b800f0d3e45ec8e3819d0c691a7e0c087ae8c6b06340b8cb8f02e1184619483270f6516c63088319081e0dcc1bc8635104a139c14e85b10f66208449585050d3e1d147b586770b7e1ffa31ac6350d6b0b1c11582e28d4f103c3f846358c22103c1b983790e0a3dac31a86a7104a24ac35f88608d4f18d4384872f0e0a3dac30885b106f2139c5aa860f20ce1a7c282885f0d7e208234fc84906ea0dcc28d842b07b518d6384872f0b620a7420787c70f86139c28285ba8c2316c414e840f06e645743e387c309ce18443828f6b16aa183c24d8a650f81184618c86110c330b0466d461185ba184411a829d050614f400786190f760cac069818b04e918662d88319053a103c1ba8373238e0f6c3e387c3087e141424587bc8c2f0d1437a46118b620a74207837306f220c43da882f1256126c41545b18b620dd48f2847b0c2e18443fc461786320a74207837306f21f1c4958b0910c2336c3828f6b0d7e4574412461185821424273831919b61c242f2c72f0b7710d428d45b186ea47943ec45ad8a124532207c283081d16ae1ba837307b615f22c6c5bd0b7e201a2bec2830fbd157e28884928abb13ec29242838762151429e837506e60a0c2d4852d877a0f441e38f12856b0ecc1dd8d0685070a0c2be837306ea0ecc1e2855d1a210a0e2be82830a9614f41ba82b508f20ecc250855f0b8a214c2e388730b7a344a15ac57d0506152c29e837507660ad42af85c50b8e14b468942b586ea15f41d983c51a22345c1b983790b1a11b426182b5092116362be845f0fcd15f61b983750762151429e8d03077616a4683455f9d7621ac24e88608abb1954021452d909e16f4436447b8a2a14b2141c37306ea157c141847b07660ef4568855c8aeb0f14688447b85060dcc1ba855f08f62b542ae447b85060dcc1ba855f0afa0f1c23d8f188abb11ec02144bd909a12a43d0447b86ee0de428e851f09bd0a7614e837506e611ec25e8e0b0776383a25ec29d07660a741ba847b078a385a23dc3b10a8a14f42d4428385060dd41b9847b1a060ee4682447b87820ecc6874283878e0a0a1fbc55d17510fd68ef84ca861b088c39a430389ea0fdc8e4429d86060fd414e840f061a2182207c7df06ea0dcc22183da853b103c1fa829d08f613f4007801f0036005c42888750a9614f45da85c70b7a313224cc22d1ec90a761fa847b09860a74296886a88f70dcc1bc8498853b0fd43ef83250a96151429e801f002e) (ReplayFast.packedGroup 6 0x15342a3868d105a1a22424c33520aa44da423c8271fee21da422c82f22921fda3f0caaf0fc120e627c911888b311646038ddf034e373241bc17702f6406a41ac7f30b7e1f3a3dbc8350a8e14fc006801510921edc22185290cb60f7c1f0852b20d23f223dbc835108e212416f881d0a8e14fc00680150aa216a441b85a310721a4c289910f0f3a43a429588450f6e3f9c313883b0a5a42da41cc54d0a7e210c4268441201620e42e385d50b7a3d1a426c8371086402c2ea84331e7921262a3853f02ee05d45ea85a90886412c3ed4845801a007442248478a8e14fc0bb817510820b7c8258443108d20d641a87f2908b13dc27d80ec906b1f5411583190a8e14fc0bb8175106a1f5c16b8845108f16a45ea484582ee0b5c40587eb058e05ec0ba84430a522f543498025105e1fdc15791370a1a0d0c3818fc50fa520fe0bb8175107b393c74681a719d120d61638319066244dc2f287030fca3da427b910f22ce1fda418c4f7221d20be19a87f6905b0d1c2f3482b8d7e3dfc1bb48258f5202e43ea48218f521f547f787f2902f1e5c3d28fef0f19204e05d80bd0f61203e1158f629017040c23b48078a2a409a3fcc7f9057e0aec3cd47f98f2e0b0c40e4275801a00740bd817504ee09d431280e68fe31ff43c980b90f591f7e2df87a48fbb107c65b46478c8e1454809863f20291f662c78e728fa30ad468147cd843640ca3e5c6930f391f1e18c913106a51f0e289869706821a322e2c3170b8a10723dec6cf1ed63e023dac0b50d9e2ea23d7c471170211b23d5c6cf1ed62ea47c486748f3b13ec8a547958a2617a23c1c42f0e811dae0338037001d16ee2a082d3046a150c29b85ba880718ec201476780b20ea229ac511089214d2293c4f90882149a3b0c76721d11d7607d80ff0af5003e0078f348e87003c8fc4237801e08da365c00f22491aae0078b2e8d4f003c6304623801e188a31fc00f158118b60078e328b9f003c57a45bb801e23322bbc00f0c7d154e0078fce89bb003c7e84405801e18b2134c00f0aa50086007802082873f9c2a083ea819f00ac1db814280a73fb400390ce808301042dd8e6f080a0ffc02980a3013a2e6c6ee40419cde0f9c1ff840509ba01046e1818f0aee033c7fc82691cde0ffc2028059013915de6e18e6f09aa063c312907684d300c465b8e17038e07240da8ded1bf6377486480570139014e0c88e6f09aa01046e1857700a616ec65b81b11bf642fc13490768b77003c73783e5031e15dc0ba858f0aa62c5c1d3405396fe09a4029458385a63ff21d6c03d217100d601a83ad0062160c5c881c1159d160e01881bf03922b0a2b0c5090ee61df47b4872f0d0617cc28d44c98576336a184c3090b7e16f44e34309948217044e640358ac2160c1d6803105f6132418484d70b762b3c56182850caa2bbc13b8aeb049a173c2c88c330b522b8c2b4846d15a6117c01a8a448b9f00c45618acf034a2b1a2ddc561075a00c42dd8b6b0de60f1c1de8b950ab22e622ddc5bb0ad216a42c881bd034e2eca2ddc1bd0eba2ffc1e38ace8ac300c45d083ad181206f456f43ad8b0615842dd8adf00622e8433585cf17ca0d8434d86510a2e2df463181350c2a30e41d681a717810eb626884d70759185602583bd2125173e01881b91741172e1b989468b7716ec0d485830ca216ec2e586f303822afa2e5c4d109ae0eec1e88ac7075a2b5a2ddc03116d61bcc01883d1158516ae5c681a9175d0eb673e83ac8b1b06ec0d18bc0875b12541d645618cb6160a233c5d90c2900d6305856108ce1d8435585bf0069160e0188bab0b0630640de8af28b07003c0188bab0cde19b426884c909ae2bcc0e081a718ca2f440bb8fb90b222d9c2a986590ad231ec618846d050a117c1e38c7f092a120c542437986f2251a2bec17f03c915ee007807f2139152e00780810f0511ee23d8d991966045c6b5447ba052324408a8ca0882f002c837440fa35226820d7ce91035e32ec0d68dde835f071c0d78cae86f323ac0b6893c86e723ac0b5888a85070b1c11282e2801f103c3f882830d96003a0c6c2d1218d003e20787f10f7a003c20b8743031a13a42dd418d881e1fc423d91bd001e0a0c0c6837306f224ac3e5447b882e1d0c20787f10f7a003c2dd441788f641243fc4375862644da007c40f05061fc400786cb0ff1003e3f8847b001e105c1ba8373066a1f1c3e883dd0b4245242ea87890d5e08ac303400f801e103c416453d8efa1cbc7b0437786260b241a8428385060ddc35344bd8a261a2223dc00f0fb90dde25e87df0f5611ec28b83770a9614f42e7800f0d361f0a25ec00f081e1dac3f84377887e0dda20ec3170b050d5e192815a853b0cf42c641598a121d3a00bc33b0839003e00b857d081e1fc4855800e803736540948d2e801f16ac215840f0fe2003c00d84e90a9614f42e4829d10260d5c265815910ae01c43da401b802e103c3f8801b08f61f3200dc40f0fe2005c3d785ab085614240c087ca801f103c3f8857d0b56003c21f801a803f0c845e3401b85061e72007c0170afa103c3f884bd001e006c044854b0a7a172c00f80e706e61e542bd8d7116a638422bdc54b0a7a172c3ca8d711a6a15ec03b880a8f2b1e5425488648f2b17043ca458d859e353200bcfb3002d15162a28e591cce070c66845458a8a33fc0dc8ec08a8b))) (q (q (ReplayFast.packedGroup 6 0x84c00e82190f690076293841c802b09443c7400d84a21a043d4834904fa18a412682d304ce1e943cc8331238a0d2412682d305720c5c006801d002a0d44073860f04c9099e13e862904a21a043d487f302d20d2412682d30572003400e801501ce099430782670cae2ccc2e2832f0ff509f612887a9238a193412886810f5209f43f9432f8a221a2213ec349049a0b4c15c8317001a007400a80e704ca183c133865706a231f463f832f1f2d09961a4824d02f605d413e82f30f9e0d2412682d304c900561a4824d0a22005427b84490c4a3dc47ea84948c9b094434087a9062e0d2412682d30c7219344068265101e21da20ec85907ea2052132c2b910020994402881484cb0ae419a85c5083a1e5c132870523f63dac3868808900313d43cc83311001203612891c50f512016386822923351ff67b188768faf05d43da87d684a31ea418b83490ffa093416e882f0fee1fcc1288bec8ffb1a0428886930c721a223e7c69304250a7e0e685d9053e1c32340c7f30d02144c3d4869317ea1ff48e2874909ea47d43e74801a3ea1e4a3fec6810d26144c00e801517ea04441a4824d05ba051210cc17702f2085c10c900b04191ed627a8be917e2183c38287b504f51a0634087f68faf13d48fa88148d031ea43fe87f305720d241268317066a1f5c34082510f091f5e3d487fd0fae1fca128c4f502ea1b3c7b586752392183c2dc827b016a056c03887eb04a22abc40247eb888220e23ebc2b9069209340bb817b02ea1fac28687d7055e20dc8e587d30c1e43ec3a747d785821f5a340c6290d0214343f547fd8fe61ea418b87f7066a1f3c1158f910e19171619a85c48ff705ec0ba80b5017609f431288668b8b0c5c0bd817509ea0d4458085c48ff312e417147f189ce3d820edc1db10011f962e884f721dd1ede41582e91f851eb61198fc28f47139c5aa435197c60d423cbc317179e2f2a3a4c3310fad1a0e28486828b570c8c245421984321fec1148818843308741118802800b001410c82f302ee05ec0ba82db04ee1d243ad4219800a0cfc3e987cf0faa0cf43eb817702ea08640c9817f1c8116360e69034809b45ac07a4005800a0bec1b4858d000a196c026458d800a0bec1b1404d82ee05d402685ab17c901360bb8175009a16345d0478d84a220442de88048e2b0b6c1b146118d0617bc28d435d857a089c72742518b7e170442a41db8b7e20ca002c78d000a0d741b58329064e076c0bb81750c2219645dc87e70e29076e0ed91150fe205dc0ba87a30f2e2efc12887b683b7183c006801d02ea44542a880e503b61ff43d68e3c8f6f33540d68e4c83b705d46c081db1b111e8e3d181db1bae04a466a47a39bf204a467a435d86d200163c6817702f205ec0ba835d000a0c3a1aec35d064e05dc0bd81750eb6193c15787cf0b7e05dc0ba8827106605fc15e87e28ce7003400e80ed0ce6051c3cd87a28f1b000c7cb878d06ba1ec62a6853f02ee05d42e48f588f1b44543d846118c221e3474a81a719e51ec619385510f6e0c9c19487f90fca1ec23fcc7ad02ea448a3d6c7ad101a05ac3c9471582ee05d438a47e5904605ac3cb47c98c9e0aba3dbc54d0a7e1f243db854d0a7e05dc0d185c91bc11f260ba854d0a7e17246e747b78b9237ca346c8710b7e2032339c5510d1a19cc3db878f05be46bc3f747b7828e1e3a3c6c1b903463392339c67302ea1e342318dd28f1b05dc2318de5034e3302339c17702ea19cc6b3468d902615440ba868d0ce604d464b84a91046184c438468d82ee359c09a8c8c8ce735940d38c888aa31edc126853f0aa21a34313800d003a03ac33987970f461e94309817702ea1f2427c90950f1a42dc05f8d7f034e360a3e4c7a50a9a14fc0bb81750b8e1e7c2de8eb11d0a069c69446738f6e0934339868d001a007407582b30a8e14fc2d4817702ea1efe09581351916324c0d48c8c8f3704ac09a813719211c5e09581350242321a346c015049a1a644a985471f9214a4339853f001a0acc22086f3072e010a339c24d0a8e14fc0bb8175056616a422c42b38886412a126c7b71052093415984f7221e210c80585d51082153429f88030b9216fc71742b38f36210440e853f001a00742a8862701d61c5c41d424d85661a343e488290f6e153429f85c9049a213c3c9424d89f6443c18c82290b7e38d41268e310ce6195c3bf8e010d660b245f887a6849b16fc0ba8dcf06320934422468d856613ec3e4831910521ff48878229102d0ace3e488290f6e14fc006801d0aa2039415986270d1a1efc410881e8f7f1f9405e80b90f7d1f966ba86130fc90ace00e87b7001a039415987b7104a1e3a159c4f7221e402c4148d791ae60acc4168d6e856720a40ba8d6509ee1edc0bb865b0caa193c6b58f711aea1fe4423824d0566206a423c015003a042a416c54d0a7e17cc2f68d6d1ae211042e347c990521edc006801d0f4a209c41680e50f9202e442384f7221e21dc80585d51ae5211e414882110c520b640884fb221e08a44234829905220b4427884c83cf1dec3bf86e30d66079c175834e909f1f5427d910f05920c4c422c7cf04522114417870a909b20b427d854d0a7e05d440e8841100617242df910f1086402c2ea817f1d0520b641487a902d21f6a414c7b70f1d1c5e05e8716902f20747b188288d1b1edc40b87a28d13) (ReplayFast.packedGroup 6 0x18b623f8e1a8c231c2439787031ed20cd428484e70c220972233c4671c7116ee34a868a8af71a4c25e44b78eaa1d5c7b48f6b096d15de21c8f6c8ae31cdc3b445538baa3d4205bcdb908fe36fa002c005016d1546002876a8a9b0014323454b800a1d722a3c0050b7514fe002854a8a6700142bd400f800a003a297c0050e8508de002823689bb001436544db800a1aaa20ec0050d4d1056002841c84fb001431f4269800a18b20edc0050aed05ee002855282ef001426e4175800a09a2010c0050041003627c8523099e0c1c042913b0fd5001620a800d02ee05ec0ba827d0eb6136c17987c902ea09f400681770eb6153429790a91eb2001416081da8a5f0014115800d04fa20fa26dc415000a08ac006817702ea09f43ad817b107e195416382770fa9001600680051082200c13e85bf0f6109f613e8415001a05dc0ba865b177106e60dc8ce6890b06b466a445d835606dc6634415882a09f6113827c884b196472e4421823604bc64f4415801a05dc0ba8bbe87e30cec7bb435f887e028a1acc4fb20d10aa68d0826384c63aac0d38d2084c707040d48ce2803b0cac144400d8a9a151c29f817702ea003411685e7003a0aa41f885c90b5210843c685ef087e1fa4034401d801a0d841af83590a7e15342e4854702ee05ec0ba801d08ba2f547ac8f970b5219543c684db04ee3ecc21f8ad90ce5003600687da849b16fc1284015802a153a0bcc53d01e9003600e800d090a00341268217234a20d43f9853302f2174c2974179868e1fcc41a853f0a9a17248d2821702ee05e410a8097012a108421282b905ae19443a48691069e130c2678705082a098a299c2170fa61764297c7ef04a310d42738f6e801b1e3c0b787ef049a1f2c006424d842e1fdc29787db066a15c4126879304a214cc3ef847484a31e4c10b85510fbe0cac1448250849b1f6c3fb8c5d0f161acc805824d0baa15c419a82170a9a14fc0b785330aa217248d2832b069e0a24099878d1a4d09363fb85d52016093471c45718a5e1f6c00687c50fee1ea410b8b568a5f1f6c242852f0a671fdc80585d50a9a14fc2e4869b0d1a3d42297c7f7066a085c41a8474890b15447bd800c86030c04269868e884b14fc2a685c902ee05d4212445d82ee05d45c4865b1609109641a8f5880f701ec75186d51cd110860bb81751d6a3a240d38d2c87e305dc0ba8eb71d16069c69743c3864619e42e1910885531f045ae8e4d036a3a02153c5bf1edd098e7b587e0803b05dc0ba801d0a9d097627387c6816f1a9c05b41afa1c600f4239419f835e196c6fc8cc5035a37a205bc4ff09ba3dc203cc6c123a5019619a914904561c2a030c2a9054e0c3a020c3d5090900ce6618b87170a00cc71681c71bee072470381b51bce07046ea80410ac617b471f8e3703fa1172020c57122ee0624004800704c609740cf8feb0a8207541358ffa8067330c362806100ca1e6466180411c2610846bb80330b2201e45cd8d51008a02dc35b86b91f763fa43b28e07037a375480883b107ae38742308533084a36843ac8e36816f01041e18e1280f31e6466180411c2610846bb803300f2354402280b70e321aec1e1c3c700c502de03c8cc3016e158c3b28e07037a3754013809a816f330c2108d7700822bec709407980ca1e6466180411c2610846bb80331e8238741db804b00c61adc7dd86a10d1101966618e270e6a381c0de8dd500ca00e685c8039014501962108d770082384c6618e2707861cd470381bd1baa1e640198b9b15da354469b804500ca0fc403186b71f761af481780790a5e02da39accc31f72368402380411c260f0c3cc84211aee00cc03186b71f761a8439a4799998610846bb812d022e381c7dc8da08d8b1b1470347658082384c32c86a91c751cd632c8e3a88431084362c65b1c7d1a2671d86551c7d10866618e07037a0eb46ea40618362379a020c04121c63752020c0411c5a0704661404199861cd40208d510ad201841ec8e790ab238dc2128e1c80c3354471384210d11010639a8d510082368402e8e1d00c215a41ec8e79084a38da020c73501e201046ea86c5034e379a362cd510b22017c3628e1d00c310847134041800e2bb402080610b221b1404e404195da45dc1ce858f07aa433c3628dc30082400a39ac73521a6375239ac7351bce2e6c6fb81b919851cd60d38cc28d133fcc70e4681887a2f7a14bc2a1052e02ca326c3230452466c33b462386fa0c0a279c33b09e51076169841c86cb1a541b242b5877a0ad2148c2bf0521183616b880a8b8b05a45e542f985a60be2201c0590ec90926349840283df00c45c641df863609220ebc1df03ad07b60f781ec851719a414540b7806602da279c21d227110761a1862286a30b547b3423d847a1832109c3410d2a084a197cb4d21c61cd213ec217000a08ac40142758a12122a126c24d02ea37440bb8de3034a380a126c65b0499099e3f181a30372336212bc2bb0466095a132c6cf0e8a1602128c7a7231a1e7a126c17702ea378c6e881a91c55086616b8f2281cf0c5c2798156803b05dc0ba801588b2196c0b8400d801a094434087a90692093413a82f3002a05a400e831701ce086434987fc8433084c3fe40e7844a204200ec7a90d0200341288349049a09d4179801502d200741a4824d0d26086441787d6803b0d24126851102ea)) (q (ReplayFast.packedGroup 6 0x175c3c486af0c0a222a48bc92b087226e44a585d9122d24ae284892b087205642eb87890d5e181425489491286442c070831f127124ae3ce892b114221ec284889f064a442a495c16b0183240447f84390b7a1424060492782fe0f0a380c6790b8601dc38049258e4a0b92490c87b113e223c8a98898923b26e44d689710f5a26023e0c4cb00ee2cc200fcfb7003d1e763e0879d02ce084c4d247c18f3a25548d3863c8f3b10b43e0891d02ce084c446879d01c221da3e0c91d0f81099628382648f8325743e088ec923b059c10984e5002e26e43b0894a92132284256899a9167430c04d48738b7a1704459486b8b7a17044a4449389261242405c4a91359200628385808f7b17544af47b7862a0c644f847a5885e2472027c04f10e51e6e27e87a48eb305a43ac42a3868e0a8a137c2c90f6d05362fe814c821f1e6c087425f84de097a3b0c5070f9d1a061c2868086ef05bc1bb46fb864e20022a3c3430a8d0a7e10e829e8ce30c943de41d78cce075a0f6c66903d9079e18a81e681830cec06045db89ee1d8222dc333066a257a173c2c31241059e21a8166843f08ac484416782ce21ac10f8955234e24944d1421f82ce21ac10f85db12b9087e0b3886b05ce139410f8f6085cf0ccc44f822304bb16f412e421f8e961acc10f416790d629d42838985131a199c1f1851b0e8a3dac39185bd155e1a4440582e5225219c417388f312c601c437d816708b6261a492c50706321f5a10fc21f1211248e199821b1801248618b8cda923b176430248dd803e29c2302c5c10c0921ae46e816f112e2234435889e8f9b0c543e6479386321e4a48bc323043a1d0246ec98d12a2236e2ec893d049b087412648718bba0c948814605843a18121f4c5bd1405074e1f481d290db243443890628d1f194424a41ab83563b1475181ad1a0106ae34781c30355169610c8b608b3f139443643a3874616942cf463d886a005a2cfc63d0b3d20be4178dc091b31e4469244c3898641ca454c51516a1190e2fa8e24889f113c32144938342124a321c6430479206e0a3819907b9069e034881b19f6069c74e481b837a2a9a384c709103634040da8ea282e705cc4548d0091a73d3c248410f821e32240988cb2919f45d409c8131191d23367ec8b3e9197049c64f48c19dba053479d85f51e7d05362f885fb1e7902ae0a680aa915304bc6c6487987be0f6c1f7839a90ef12a44ab41ab8356339a23bc195020e11da43ac50710151e764af895d129a1e744aa404fa386164458d804e90e739dc32785911fae125a438c31f063a2482437c3d1078a3412028c32500a121b621c801680a301443c247c1864a1f023cfce9905ba1e7a435c5d90f9121a6224849100ba41b2433c33506622602432c53d0d7d218e1c3817490c3261c4b18d2b11e5217e27484e31239216e24a8491020236a242cc14d1809215e01f813e90ab00fc07648538c4e1982428c5bd2089213e29b839a909b169c1cd45b38b6601b603683ea908f47947ed860c908b13148624377866a0dda40dc81b0e11097e018825e908716942d38174908337040928d008033006422890e4831b040c0c644c98626132241ac101106920fe25489aa907712a44c348378c26267214ac44909fa0a5241ac0fd00410e961d283da8f5b0afc3d641b983723932419c013000e03aa417c1171b1920b621e838507b520ae11d82b68c6718cc13e41f38bb207ca414c2d3218d1e1e2cd864884db09b43c348278cbe0a1433240ef81de1992412c5b916750a2e2eb81cd05161dca411c5d504992086386873d8eea1cf240fcf9f0d7d2076273851b1f6a19e240dc1c9189120662769044902f3da440acc5d1365204e7b189b290230c8c564480d824a368a33ed0e10d461db225dc4f50d91077e7b58667208a40c425d81de8bb70c643e045858bb619f42c28426851f08cc147424d86460932405c31f09152026198897a8e6f1cdc33a48038652444a400c3410d2a458a3fec5d504a11fee25b86028fef1c347bf86a68fe7453c38647ef85921fa619a87a68fc71a5488a46318c2618c2380c70105c91f8616d87a08fbf0cd48fa47db862a41fa2b0c4b70ac2180a3ebc223066640723eac3250daa46fc2f88b968fa710d42ea8b968f9f16fc1918023886a008a0d7c1871d0e06ba308c61117e11d463a885808f930c6411187408f8b0e240f447c18a0e122a3dac62518411ec61c287a9887e0f823d3d0550d4d1e961c2843f24021042326c5bf0c991e7e8c980208f3b0c7c13a46c585761b123ccc0d31d3245e429f8101027d1e5e218851a8f2719e410d90868f1f03ec07f853e8f1b1a5c3ce476b8d3215723b4c17b00420e44237400d810e00323b2c4ed0b7e2cd43c2475d806a137a3adc3a7075214dc00383968eb30c5c164834d0d911d2655790490ee51d1e1118319085e17643a046cb82d21e5a1b8c3850d96183c55992010b720dc4812474388861dba39bc60f0cee16e4559473589f6148a38cc4f10b7a1f1a385c4f91fa51a462de91c885470a8c0fe86908e133c1469281b11d591b5619280228d9713f45998f79016a1df45b6908e8d8b0c6455e8b548d7b01643a346b7818a14fa355c4071cc91a9e18a91f28d4314244d6468f99ea06c474b468d868a30bc20b4689890611fc6dc467384563b12323c2bd224d18fe67c81ab19b9) (ReplayFast.packedGroup 6 0x1924e7c2d70f1e0512455c8ab131505068ce80d50f1e05024ddc2bb2045247637483dc91cb0b044be48e3858244ca470ce59013201a2455c37d207226d44a384f1208a1dec3bf87250d6622ac578897d05821a9a455c9b509e2251c81c85cd05ae1c4c455807100ee25b48bc88fc918708d45fe48ab848605fc1638e670f1b43740a340c7818e035c010476b93b601dc48f46198a221daa1bec37d112d154e05a90fc86fb1e3444e861906fa14442a9833f045a1a6487885970a9e24722a9c5cd0cf617a434c855290e70c94191887c8f1b18641be8213114118663c6837d113a22ac30c455390e6154a455c2b30de6225c34c82b30b9a21cc455822d041e226c1cf8f36915721cc33d85e90aa51e361be889d0c320acc37989bb11c22394455839f0a261f0c3c686fb0b9a238c87885991106230c07485bf11be02fc6c749bb9142144c3c686fb21e22472490cb9f0cf12476490888a86fb227430c8893113e225c18c8aaf0ee63da41be885d98ba22821bec319155e1dec39285bd09e2144c34990e9113210bc894837d0e861bca287c50f221520a6111821d114d1ff60868db68fa31c4c392877b239111c627b84708f570c943d5420f841e0e9a065c32b06aa032c29f81648f6f17dc71547759e360f1c68d420f8ece083a3a4c52d0fa1083e2ca8fdb041d1c061f0858f07b5160619d85808c33227430c889f0b9a1c0434c885d11551c0630c85cd113e1a6456e46f78aca171c2a090208c33227c44e88970dee09244498319155e1dfc3598619112115ee31c857a8def228444f8893112e0c643a446c98dee24aa302c5bf01ea1dd413c45818bae459206fc4a301be00644cf454f865243d21fcd0070c2e2c7c17c4299864e441a0b3c3410c76441c16a8fc6821308a449b40df81be05bc28381090b01037e00c81670532006406f84a3128a17042e681350d2a34b20b3c16707f50a5e14b853e82cf0fe425181670a9e00644c4454f8652037c302832906821a548838b6921f2153a302c69521e9059e00c84a30a0e059a265c8eb0cf223fa1fcc6fb01bd059e27285810e8a1b3c0b3412b839e04aa06fc4cb07f2037a2bec313044a05fc62c82ef04a5153619491108a8f016c80240df81be132e00c826e81bf037c1fdc0190533128c4c44279844e15f206fc0df09460064194827912b208b48bd82db128a21ac2e683fb12d509e621c81590bae1e243578605128909be25189b281bf128c00c826f23c2160406f88fa84df05ac47d41858ec225120b3c8fb0d9225aa06fc7450d9e132c4a2401980ea225c3fe816f0e0201d40b382790e361edc2ef80df1376006454e891c803318e428a866b0296006206fc16f030a037c4d1899d04de259a06fc6390e36145422484ff100e09a4238849110d211b406f8da9219e0e2c33082990a9909e603a89a500ea1ff40b787db1281097e19a89a4830b19041a1814b06560b4c2a38235162e20a423b8c2502ea041420a8279030a008413b81cf04bd26ee1988976923b141c21a8f61203a1d2c11486b313e216c44e8480193d21232380c0750e02145c20789a30ec225023fec70100ea2612380c7010652059c19f8075045a1e8416d89a312ce43e44a085cd0ec705fc11385bf1cb11c06380807513751c060b3822d00ea17344d18941044e2b322d6c22720e9155e0bf81e28a631704114855687f313940b787d280eb01d41fc889302ce14c421a871b0ba6227c18c888b04521d022abc31522e20bac3e0453180ea0fe444988a1066a145c44f888b0b8619e43b9877b0efe3da435786b30b5a18a434d84390d4e08a415c90850c110fe603a8167045a0cfc44f85bd111617341fc887b06521e8416d888f07f743e41c143f98e02227a1c1c22702fe3962132c33523ed04ae1a1903a80eb01d44ef838282131d2c35989ce80eb01d4132814b07f2059c4b9891d100204ac33585150e3618e42ef84a9130e006627f880710d20064084412b931e12a409b812b130e03844b1893d0b820c6c1198339087213941f1916708ea1e14377872304a607641fd407593be01d41c1c16f100101d61fc816713be200449e84390c820a042728479131a1ff42de877b0e4a1abc2e6856313c219ec38d85310ba61d8c1729129095218047dd84ad00ea155c1c149e1931a16f428b869b026a34b24efc74b0d6624744e7c16f043d24763a28f6b07f226343fec6791279033606f80cd0ea3023c048802084cb0fe40468265100213943a286cf1ed6214447f84cb1291099613291b287f3059c19f822d0ea20ca47e087a10426444416d86510cb6195c87c85cd07f2247443584a91356250c19182270ff90fe622484ff21a22734434846d00e2140c1bd843910d60fe439187450b0204d46688cf1037634824e6c32921a2413429f479d844e48323a8c2130f3a26e447f850902d61d444a4479d8426145c3ce816b120216f42e685cb0cf21dcc09a81371ed227348b388f0939b0b5467f479d84261e74480850908720604475479d84260fd44a58509087221ac36a416782ce084c3ce424d8bb209324ddc89702d623da495c33713751e763ce89cd125625524e6c79d134926ee0c9914092571e7448bc1590f0a3dac4d180f512811e7648b888d02ce245c3ce816b11da25742de893701ea1dec254872512ae1d4c8684917922e228448b843902b2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ed4224836d10d212447ea88d7014921be46d898c90b7129c21f86f2905f15b441745018a0223fa417c8f704ba23fa3c0c223043a24f22f0c94d054b178438782a512ba0cbc49b895701ea1dcc7b487810df6257c16e8b9d104b459c4a742a592a205b447682a50f32255c3c0c49b12b11c3e3c0895c8ce3031c0a345e1929a178444680df0ce200743b4467181be25742738fb311da12a44ab84fd1ec212a44ab87450ce2128c4ac45e1911a1c3c04680df12a223b44ae84a912ae13f410f87050ce21782387c0df0e1e21da3c0c761126d1da60b588ec8eb300742ad47098452228a0f9c21d03e5048e417812d0246358a08cccab1a02046464c46e180f6433438446dd8442168c303468b8526472403888248ccb10ec0c0464d887e0f7a2f3c21d0bcd18de80b86628bcf14242eb85c10f0117862f0843f0c6e179c45c4637894612b450745e18bc222f445c83710bcf128445b45e1894612b45108371141d16d627489e88b0310fc1b841e1862a086c0f0456d862e05b427485558a0e10d43eb450f8c6e3df2280c4e709720c321b6c62518350d8627e867086b7415c01b809a8697173472c43458a2a1c6c31c85e110d20012177c5150e3618e4134885a854713d43ac429b828e09cc332429789fa1da2135c32921f1098e5208e4f0b423ebc5d841d58d7e184c05f8fa882bb25b44da821703aa05747d9822d12b623f44a38247863a411a0eac1d5131509161a2863b05ae08f607d8fe283af0e140eb902483ab07544b641e589ea47d20eac1d51369075e1f284130ada1e6a0d9c1cd0b7e199c0d9824503ae293a0eac15d042e07540f2831305d60ba41a5894721d616fc0f186e10dc61bc43bd82530e1a02d434f88fc83cb0b1c0f2894702ba140410b8313069e1c1437785bf047a0bbc0ef41e5842e0c4c1a787050dde1b7c0ea81e506f2156c2df82d70afa02d40a341d5842e075418982eb128e43ac14185bf238107561638313042e0d4c3828f6b0d7e1bbc36f894721d626a440285bf03a907960f28946847b0c4c0428161016a43cc12941e5842e2bc41898c69069e1c1437786df0bca43ac4d485bf0fee07560f2857d11fa01c405a8e748367199c36e8247186e078a0d4c1df0e0905760ae81a9036608b44ff89cb13de26fc500831f0a1d06ce0ae8217115629d40d98a4b147e28cc526831909e22a048e841b3915629d40d4815d042e40e44ff89ef1402276c18f81d48353057410b85cd207206cc11681a9047a292c51f8a05149a0c8c2c08678847b08b481c85cd042e05fc744823d06c20b2c1be82010caa3a144da89a10786184c33c81cd14361dec2f586e3223a243a0d4c1891dfe28940d4423d9d120d8473341b3a0721734455869b022629d478582e103663a240bf8a4b147e28cc526906303ab13c48e841b3a1ba43346c98f4b1a5a045c0da8dc505423ad20d4d0cd1f5e3d1c69381b51d5d066e00580070221059e0b3819b037e0694755419b9cfe06cc72441679e06399c0d48ea082bb057411e90cd03aa173481c822d1eb216440cd8b1b0d2a059a11ec15d0d2a08f2120ca8f048206cc0e48ce284833aac0d88d208403080412081bd037e3482120ccff03823c0a11ec1d502ba40e42e6822d21e608040c4818721ba14dc29c800b000e179c0ce868b06da2a3c31d8111027a0df4165896c8403399c73f81c919a107560ae90390b9a43cc0ea90cd1b9e0b7c536837c83ab0574116836106b640e42e6802d068219ac100823d055206240c385370a7200242f381d505361a2a11ec66b211a09ac34585b5207d0806016866b16d2098c8d08189030e14ec29c8009001609020aec8ab040229d40ae8aed045e173481c855514ea044c170865b0cb2194c5fa90071cf6417c266858b0bbe08f442181750c9a15a423689e482bb22ac53a8113040208bc2e6903920b600b44378a8905c2025433581f503fa06541518f53099a0cb40ae829690df43cc8d04775950a21bc3ba4a8587820f2c1e68d068403080445585cd150a26d44d085bd219a43cc5364a91997a04bc6b84a8f9e0633fc0da8ea09517356c0928c88950b22ac53a821716152a062de8a4a94ff346c1dd8d0e93cb12ac2528aa48d1b00fc1cb4555a1e6399a100d0390b9a2a2c4558113042e40e42e682e10c76080421589e50aaa43cc536818721ba43e438b868d02c20c442e984e11ede26d2536c13519a1279665e812f024a35c46cf90dd05421162100c5cd040240e4542420185720804326ca9313ca1bcc3264201845e29b4100871a94db0f840c783df0b9a1ba44b68947134205fc53f420184020272326ca8114da13c43264a8b915629d4544ccff026a3802543c1351a412a162198d1d07a23cea53fc06923420fcc69c8d3d036a320253ac2cb059a28ca210c4211aba04946474a718456088450640e5800e0392537c78b0d660dd2535c5371f4e2bf2534c05b0289299e7c6834e92573dd449540c98476032488f4a65a0b6026a52dd13f07b5295e0f4805d07b5295616b8b9c94a70c848be4a4f843a36424f0c22713c1291658c821494833afc8668e4e947310fc04e4a29887e0e140f4485b9842216a031c3b100c5284e0e689230e0e3162501c2c313bd27c66aa82b68da313ac05f86d091870b4446148ab915626824f1c835028927860bf8e5a93bf0cd484549d18582) (ReplayFast.packedGroup 6 0x129c2b0447588ea034c06d82dd065e09f42bb85608bcf25cc0b688f088eb036c069832f0ac211d40c6857688eb036c069851706f20cbc2b082dd054e11d4037879f0aef126c1f84475844e146c8d485c108ea463419c89728a37146c4c7456191f205b44c3451b82da2402044c19b21863f8404443f3931a05b447f43f191562622190c98d05b316fc49e42a781ae051a152ce7d1f720f72136c26d0815034e12180d3052b005c19382db22f5072e06f851a806300c40e540d3865e090c7cd8051054a034c12687b483c31a442de857682bf0c8c15340d383c2034c0af8071214e090c4a489a31f36230c152897f066e1bec14a41e181b61bec16c82431f360cbc1528051129223fc4dc81ed0a0a073410e83210676179c3a785d70de60fc44d18785028e10fc04586cf016a466206dc0db003e055e8d390a704b9036e121815700a21c3c3e0856109361f54121815700a212842b0870f0f820734282801f01b618945a691cf02fa1e043eb8333062a407450981e1085616e403883f3200647d44d147d7931a260c1e189eb13091f564d58987066647d22b0c7c10486055c028870f003e1bec197849b135a26ac0c9821d0b7e175c19d83230ac11f06121815700a2007c19787b58936250a0f0c9230e0e07820abc01f065e055a3cbc8eb0bd624f23a4c97f1372102c4d84157803e45740ab473d893625121f4c3e913e51906421866082af24c43208943129223ac7b08745064a1b3c7b58b6502ad190600f876113563e6c16e849b094e26344d8899904fa1f6c4dc435390ce0d4a0c6c641031909f658b863904fa1c6a397d167129509f6581827c8dd73de48f388ea8d071b041d5859107bd166e360859b075519263d5874484e309c446c8d0084e309c46368e6884e306f43c88e808257053c095426184e209822d2cef11a6206b475c407580ea16922d5c89710a2227a28dc64911422e7c448436d9136128444a41819132126c44d401f803e02962d2850501be225c44f85ab1115007e296801f0cfe02943b08806814b007c33f883e803f14b400f85070301007e00f836d0f6a0294280c7610a010db600f825d06da146c47987df11d5146e284801f04ba0db428d877d01ea24f421a87d48a371ac43978ba913ca1a0a00fc25d11fe252428d87b5014a007a28dc36d131a09743e9436d8df614b41b691e10303146c0c084a3128906060c08665085612a425189a711f60dc44ca451b894626c21b6c25d0f6a14241b688eb129212a44a1862509fa308422487ab127e1d143cb436d8a121bac1b680b5086a097428d81810e8a23fc36791cc8dd7097400f876111fd1ab64a287db13651a0e4988f608c93225c44f86791115169600c85a480df073c04783e700fe01ba2f1c43f0142028c04885328b3f10fc812459b8b36125a2bacf5b0bc514b645e888a806300c413b43fb8b7a1c4a1d1c22b044e229a15ac7490a5a0ad42ba4123898a44b208cc123023103068db8b14802f01442f0801707f60e8c37d88a1169e1e147b580c110dd0fee1d180c101190e8e1d183fb0df605ac4808b4f0f0a14ee7b588b687f70e8c7d980de874705bc28b875907f504f629d85370c91005e2f08051027a0e8c37d80c100ea104c44f88a110f6167c00b8897085610ec1b888948c0f0c843e0441389ce13a444343a3894601420c9c0f5128504f602885e10946224c060850510f6097444f8075062e0c343eb848b0e0a128421588971ed61cdc44a40c18cfe01d624d889880a301442f08945049a26c2028c1930bc201441f6807505b204f410980c108260e8c19b833b04322602209c94910e2252a1d1c077052b179c39e89b883a71b8c529413d81a645e403e8081106a04f2028c1930bc2253402881d30426245c4d241f1867624ac34141ed894e26aa0e9d0a71172084c2ec85e9052a24c416c81ed149e0c9419d86830f0a1b3c7b591c90b72074c07a882e83a72c5c16c8147087e02d406b8b9d028a056c3cf916100e2074c1d18863082507b60a485d90a0e26e44a489ab06761a0c0e6821d064210d423a878907e216e437586af094e07c430386f30322168421f860d1df607b44bf463d8d5a03d2028c21300a2469c31e89a480a31e6414a8213126229042ec8a4f06761a0c3c28f6b117201448e485bf128522e645c88ea949f09344a54a418c7a26e2507c551028925360c9894d0bc1279605a836c929b00641098fb3129a236c78481590f0a3dac07a8372929b084c4a6863d0f6b0064450890909521ed44d6494d90ee038412e48db913e05ac47f48bd8ec2227a00fc7611ec2007c4d548b9849a23fa39ec1cd043a1cf407a44939cee124a455c16d11f520be4a184a7127d201e44585018952250a12ec4e709d223fa0c9c1930bc214044c4899f0666088c27285a5136216f412e885102da1dec47d86e322f22c944a245a581be226a280c1930bc2262400e856d11f5064e2f08807032600643cc850102da46a43a388fe8a03088c199882e8327140400e816d0a2e1d6414a88f905ba10d42d2821911e20b040c9885b1d3914062808799115522de47580f511fd21be43d888b0e1a227a280c86f0a0e140421a80170fae0c644dc450189d221dc33f850090df029443748ab8ada1402437c877097221ba43bc4e709c626aa437c923061a2522403c86f0bc1029628a8639100e)) (q (ReplayFast.packedGroup 6 0x34b40da8f4a84f328d40bf822711c10956069898901a6475a129c0d302f226120f6c31b02fe07b2069c0d312920bbc0288939062605e44a0886b155e1dec39282e500e24674283894300a224e41898aaf0efe1acc3bd87250ee610e433384e507c644a422b84c105da0dd20abc6c11771034e0ab827900a20a0c069813f028a02d415c82d704a619e42e187790ef61bc4371857c84a70c544bf8465066208cc1128a6704a5034e02882ef02ae09e414180fd020214fc8ce8255135619e43bf86b301a509560ab805104f20a0c27582550cf113ae13c805102ae0a0c081897f057608cc198831508ca08941a787050dde26ec2318252871b44cc17583c281a7040c0698978850713944b785c3071a0a0c0a2438d862a0ae416b8961044a0cc48994283862a040c4b08331044a238a13cc17905de01440ab827900fb03543888e75007601f441a813e84f3268c4b3899d09d609563bc86f10c260c54112817f058e095417485e482af0bbc0ab814101aa39d4038805105060e3418a82290b82051c15c81e701ea25fc13c870703e50e364b786790ef61c942e180d50ea639d2141c17900a2259c177815701aa39d40a0807112ee0aec4d180f5045215da0abc17900a2055c1c6855512d626c427582830efd15562168505103a47621c6c38d133d055e28c805102f215540ab89b109d61dfc35991b1136201444b583150b9a08a431e81f30b4225ec31d82d70cc2051c13982008aab055c18a817900a2173428c849b094225a44d582290b7e18f437984eb0b421dfc35981f312f218ec16b86611036051c374827305510ab6163857c83e70cc48f8415782ae07ca12bc5bf1545055e177814101aa39d4156817900a2145c0ab869b0b9a38d42e1825682af0c544b3899f134a25dc112815682830b5c0a044eb8cf21e8c41b896688cb05fc4b742ad85de05e428b81f301aa39d434d85cd04ae08a42df8eed013214647a14257855a268a0f9c179086a07cc4ce9191135907ce21a849b133e46444d941ed857a408a0bcc2ef00a20c1c0bc8cfd03da07cc4e289dd10ca27620f9c1ed02f213aa0f6c2ef060e05e434f80c5010e021449e8987131a216c04e8751049a25420bcc1f305de0a2417982f5060e014443b8179127225244a186130d8a24ec5bd873c82f30bbc183887703e60a24188869f018a021c04281ed02f215544ae41ed8ea228e404e842b0136085c0f68761133107ce177828905e60bd434f80b5060e01440f989391292250c30986bf0ef2126c378894504ae2dec49d41f385de0c1c34f80c5010e02142b6808b0ea207cc1778307010e1a7c062875108ca129c37982ef010e1a7c0628751010a08bc1af4429849a17820f9c9ab12ba141c21a83330bb207cc37686e70e4e1d5425384291eba1bcc1ce85a10c9915b651c809d0de610ac04d821703d91196126895683db11940f64561903e317229dc5d90f79146e527895e89bf02a407644658b4618f2064c0fb01910fce4b881590bc10fc624d88f887230cd45378c5c85df0e4449e84eb07220bbc4a884df12790bbe1c888f309d224f4028896305de46a42e080770e2646a403b85c10e521b9413c42ef8a32119402887b50de612841f882ef108e146c2f391670f0a3dac07a83f289d7141c3e7898c89bf09341f9414f829e137a265c63b0f3d13267b084490c910e462658391099213a4275856d126d13ae2758f60899323ac476853b12450e46265805107221f542648561128221d44a445618a621582264c92d0fb50e4623284cb07210bbe22482ee872318841c887d709d213247b0439189d201bc1c88f608c4309743ed44cb8d1646a428b8379045205b402886210da60dd43828f6b09951b4e175892707e51a2e0b680510c421a2c47686d30a7714ec38246d386660dd2345c51706f208a418a851900a2188423287b50de612841f88449108e0bbc2f388670a360aec8a845618ec2268a275c7450e963dac35980f512462572264c74b05071acc14143918e961acc3a28051127223ac26487d31276252c7b586cf09fa18ec4a4879f0f560e44345446588ca13ac028885f13d22182275c7df0ac20144310851706f2146425386f30f6a46a403b85c109d6249436947df88ca23ca38ec2c70e391f5649c89670a6223ba232c4650fae24c43ed87d51ec11f6e3e08f608faf01443c0c723127104263c081088e471d844b74465926215843eb91a9093614641f8816d00a2188428b837908ca23b40b688b888cb1704114919108ca146c3ab8ab50e35119639186ef0dbe10e42e09129058e457c232857c8faf158402884a70a321bcc3dac43f0f691f563a2874b0d9e1acc695828312851f0629d87448f6b188428b8379225e47ba310c62112c51e7e16b9101068608f4010462182da23ba26fc4fd09be0f9c14b446f81aa13fc833846f0c424752308c2290c211a9e6d784811da1138e06c839108e50a5634d904e830308a43fc41578576277a069c2bb06621a9a028c05109d2138c27280d302ae007406d80d30a2e156c121829482af037c441867f11bd034e0ab805180a21e7c00c80df01a6036c28b855b0cfe06023cfc0db00a2145c06987588e1f020c51c4051a2ba01422bbc5bf03cd0ab64c684750b8208a415644758872268a028c24308ea036c069805109360cbc2b0447581b611d437980d3065e) (ReplayFast.packedGroup 6 0x1631c8515029619ac2248c0b09220f941f38869000a05dc2ca91ad083109b600b883b04b1097600b8989002e128c12cc003112509562cf83e718760e141d28176802f014400c8fb30006084c00b825b04b2095402887611391095600c8003002e3ecc028825b0946095212cc01700a225ba00bc69500a200647d98017045a000c12c837311b616fc11390ae84b3094c12c84e704ba3d8400c8fb30f810976273880084b300647d9825911fd096e447816b11dd095602888c90ec222920f6c0031115005e0f68113002e095410984a312d509560f680731f66095412d821311f5096e12d81ed091a1b3c3a2816b0fe1096e12a81ed00e63ecc12c821312650966274816b1001095625181ec83af10fc0eb41ed84a6093400181ec849b3ecc00c41ed86e6236c12681ec84a7000c29642478d920af41474233a0b643740b041f3863605fc165825a83e320d48c0802083c30c6c0bf81e083db1da444641e184660af436841cb87160f82084c3a9014b016404d408d88de467200cc003014a01cc0018019042e023411681e1112e223444581cd02fe0f0c44f408d8032085c039800300a2225c449888b111e139418985c102fe0b1c1c6889e80eb000c0464019800601cc03a810903da07c4194854f0d2a000c0398019039507c60018073112e21ec44f83250b7a2abc3bd872505ca01dc44541ed800600640398517112e226c2ad889309ca141433f888b111e170411481ed1142227c2d585cd0efe2f9c359815311220f8c31d86fd08fa158a0f6d18f11150426001801900e6078444b889b111a1414084889f1fea1dec37181ed063e442c43d8803114107b6529888a8213000c039888d112e078444983330626042444585c10b9a227c5f381b30f25072e44d91110395078600b888e829f053c14b41d58c5609b20c9c7171515058e18e81d482a70c4c0f940df82d20b9a069c5e11409007e089801e802f090c00b40738226037a006c4410019000e069819300a2058c06980030bd607b4039893911d625244a0894b063a09d2039c1ed0b9a091c1d8816301a6000c2f581f100a224e4475894912820c740a486670d2221ac21683e30a0e1dcc3bc877b060613047b4872b0de21c94357871302a601cc129894b02c607b44a0886b1292034c00185eb11d6014416f86950fc614bc7858217030e1e440f042538baa3e748a491670b0a3dbc300847d05d206ec39d8258848f07b437980d302c6145c21a8445048e17344a0886b0d2a3d0a123c1630a0e07b406980030bd6014449c88eb129225044a5831d155e21ac1f185d50ee60c0c39583b3084d07c627484e5120907b60b181f101a6000c2f5894905be13a421a8247128a084c52a894b127617548b387850f123dac35786eb0c1e138c610893f03da1b7449b424782c6000c06982df08f2128449f8385087e296c51441f182c6034c00183490f2d07b603789e282c7034c0b1805105be1e340a281ed02e2151c82e41ed845a16b4391416382c6034c0c9c2df0d2a4454069822d00a21e34370827102f3151c0a2416382f2034c116851900a2034c16f878d02c605fc1138e4f00d2064c379843f199217340e483830c7a17044d14193844e0b7c25085a30c7a26c452a81ec82f3034c00185eb02c605e412e805105be1e3428c817f044e01a40c986f3087e14ec0af81f08327128411385a30c7a23fc4ae89b102920bc452a897e82f324044af89b9043a091a0b1c0d300a225bc0b18695222a08b4214416380a225bc07a87731ed216fc4b883f301a608b419f805100060b7c1b182f522ce25845e1852f09ba061c03781598b9a1512001c0031286000c06980511272252435f849b0ee625147b48a5504261cbc49d404d82f2259201eca0f028d000e06980030f66013435082df1f660ca48bd803c809b126c06980031f661ecc19482df22f607c407a87731ed2146c0ac895914aa209201ec03d06361a840f8899d135a442c4ab403d80a20c2451d8a470bc210e442540038006034c01e89ab03261dcc7b4821314aa26b48b38978807b034c00182131262013452a84a702f20b7c0a3805104a603f4076803d04aa058c11685e30b9a07b42df854483db25fc232835c80070134069827923b6000c34a9115042e08b40f6849b048e255a0f6c24712b1000e02691db01ea1df435887731ed216fc06982df00a207b44d389ad09422d3c205817912ae25e40a3833f045a45ec0a2917321ba000c17d80fb0a8a10141af85cc83db47848ed8279094e126c8a990b302f201c40f6427987e223ea026c0d300a225a424d896b042629544b88961009a25ba0f8c9a3137214240f8416382c609e44bf84f3129d09e60a4817f06360af4178895d03aa255a0b1c8ed02c623c212ac9b9120226b44c080bf0c8d094e16f814483e30fb44dc84750fda25720f6c99f13660d7c3a7822d12b105e647a899913261bcc7f741638bae07c2069c0d3127a0bbc0b1807d01a6094c0288179130e295433c87790de2258c30981ed12e505e6069898c82c7034c12985c102f21734177805104aa2624282828301aa058c73a831120b610e424582788507141406982530872207453c425582f21734177825301a6014412a80d502c639d4188807120b60a0c53d860514610a0e2e08071087212843798147027e09e431a837b08e60a9432b86591d6a))) (q (q (ReplayFast.packedGroup 6 0x12ce0018bd6895f000c57844ad80062272254c0031161129e00189be8947000c45d44a18006288a24dc0031541124600184ae891b000c259448b800612d223ec003123111d60018a2a88e7000c52f446f80062962232c00314a1116e0018a9a88af000c4d4443b8006239a21cc00314c510d60018a768863000c50d442d80062aa2214c00313f110660018a8c8827000c4d7440580062aaa1f9c00312f90fc600188d487cf000c53e43c3800629ca1d2c00313950e460018a3e871b000c463438b8006290a1c1c00314910dde0018a3286eb000c5254373800629321b8c00311a10db600188e886c7000c4e9435d800627fa1aac00313dd0d3600189da863f000c48f4311800624d2184c00312290c0e0018a1485e3000c48742ef80062832176c00315590ba60018a0085cf000c54a424f849e04c446242e580062682152c00306fa05a42178984852f2034662428f8c8a2d2a141c5110e1509e6336866f02e909d618b834d0b8909be349826f04e30d1c759426f8c66462a136c4fb06a90976001898b0367000c02689b5000601344b6804d048601340d9825980062bc47df825380061fdc4a341b3800601344b68003009a057416b800304a6096448581b3045216fc1638cac84b30954163880484ab000c4a3425386f208a42df82c7195a1c72126c003135e26dc5a7895a8487000c47e421f800645244db41b380061c7448540c98ca6397a026c0bf221e1a4c27c84f70a52110c12981b3009a26744d1821f01921bca10fcfef1c3e28f41cf8a36809b06cc05f8693221e13dc2708249062e14a4221842b043e0f8c0268999093a26c2026c5bd0c46013210fc969135625e416385bd066209320d9c0bf221e13dc3498529088623ec47a849d11f1032624e899e817f090c12c8255137208a42df870d0ef21dec3bf86f10dc61acc10f897102a626040d9806f019226b416380bf0af906ce1148149062a116c0d9895e843f1c342df84f512e2087c4d242558486096412d833504aa25ba12dc3350fe5096612c890081930b5c0644259866a23bc12ac2c70f4d032622080c90ba2051426680ff052d094e7ab83a922e604fa128c6f3101d090e121894a849b08ac899424b8ea2026a121c243062e092c27c84410a4613344a4893909ea31743c286cf1ed61bac8e486bf0c1e16e44a190770aa620e2125c3350722259c4b7914f0d21090e480839111dd087e3be86b10ef61b8c114831500ee44740ad824b03cd06ce0d987f683db016485141858de611620c0c003139627fc2f289f682ef000c4ed817f146505be00190f282db000c4cb416b866218c207ac86b130901d6001831f13a627dc500861309da01d206dc003136d01d65cf867480e7000c4b640518b7e16f44eb40238f9626e200fc00313690066001895a802f262c001c01f002e05b40b7800310f60064001801f002e05bc00e888f003e005c0b780030046006403980511136222c03a889902ee1bcc218919480eb005c039856100a101ce00f8003002e05bc44f40518006007c00b816f03d9008e00c8003003e005c0b783490a2e156c0428184802f007c001805102a20dcc00b816b1142036c0114051803e008c001807500e603d4028825a81eb007c07a887b06e6005c480822d116e16fc3b98f690302459c8f54181803e0dcc12182d50596089c656920c81eb007c43d88b90ed101ce0398075849a01d206dc227104501d600f801904b224f400e896305120c44128802301ea1dcc3bc8f690de2128c4c484a9229212b409b898705d209543794023803e008c00188da80e701d400f4023849a263200fc0db003e006401180730a1206044b784a912d2087c36a842b08760dc44b2421f8b7e24e20c0c0030046223a039c0230301007e011801f11dd008e039821f004501ce011807309d2006412984fd0b021324001836c84a7008c0398fef00061d844564073804613a4400825c804701cc25684a90046007c13682530ec2240a136c023003e1d8448340738046005c00f80031112142403982531102199443e4253863e139c00c843f0a7a1cda039c4e70006007c4328884804723fc00fc26d00e6008c129801f127218444b74073849a008c129801f00e609bc126802304a6007c2548a2e84df128c2568a3102ee28b2136c02304a6007c0c0c01712e1008e011825304e2005c129807304da044c0c08253002e09ba136c25304da008c138d05506ed09b612980171015008e126802284ab30ec3528c20804726341298073095a021401181d70ec22752011c98d063e0954284802304a6263425485bf13b109561268251802e263a0f6c017114106064848177810a10fc12a401783da05dc00b851700061d6400c4177800605dc0c0816f111d07b606d81770f0106060bb801712c505de0c0811302ee005c28b855b030207b410fc5b5091907b60f6825109ce06047b0874b0d66087a128c17711fd07b600b817711e506060bb80170a2e0604001855a830306040018177082612e435a4181802e09620bbc177030205bc00c81ed0006227c04283130b7e03d4114877f0d66054c4488185113622a42e98250830b000c00c849b094222640eb86f28303060400c826d000a0614251825284db06042808252830300640c080051362128c12e418182ee097416488770302252212ec003113d05de00c825d04da) (ReplayFast.packedGroup 6 0x6861839115045a0b7c1838663028a0a6c0d0845880670c1c16f8827060e0a644ba917f067e05b48c2861f06d2266c4ca862b0066164c2334369860e45fc14c833f02da412c16f851121da131424983690d42125433181011fd90da63258b7e860f1a640b6426584a23ecc0b682650d320946128898284cb1bcc2e68e35221a1ad2128c25104ca266a181c4bf05d6181a132c93f13321bcc0b6830311ea0794198826486071f2c0b642519f1e0942046c00d01190b9e28986970a4d046e08d837c8597133c29242ad859a0b2c1bb426592ea1bcc15688f5127e1c347bf8264855b24fc2df82650e0a1b7c3778f6b158a264434f801d016a0ab44b2426584ca09244cd419183223ee4150805b1cfa1a0c1e5816d0a22191c03c41d5826a34720c8c6e91f720a840c880f105720c0c1ef830706d2106423781d505cd0da61838fb907be0c0c150805b0de614a43288c0f0066265431683690baa29721b4c62b13350c1e7dc83df06060a8402d8c0f22c2462c0b643039f720f2a178c4f505e213b42788431060e0c0a1adc0190bba036a0eec44303b90c7628083c2862f0f9c18f83c307ea0d32189c31906460d32184c31306ee0c5c184431386260c7418f41e38c7223320c1cf6b0dbe0c8c0c18b4703c50a5e75e84811b5509be27e83c2841f1a64106c22d222a083c07182b3041a14a4220837d04de41c408d426f872e0e542b985da841b08b419f836905ee038c10684f90882149c2619121005214bc57e420d845a083c19f836905ee038c1be820d14d6084c086811a841b09bc116833f0b2e06241be82b3041e0da417b80e30236043428890ed098a01e41068f830c89083e19f822d06d20bdc2cb836b1f82038c07484f712a60434159820f221e14a4220837d14d61a348fe8659056a1bcc14b411d823a3252071c22d21b2038a13cc2790b9d0776336803d0141071e1d286790721038e116854d045a12640ee82d506b600940e380e3090a12b2071c78d01c6372a242c22d09320d6c0ee82d5004a2ec415581c701c6372c86e9058838f0d6c24c82d5045a07740128485095a090c08980730b9605bc05c8227038e393a0eec1dd045a0ae41b5835b0c9e12165d882ab0289077624c8073059612b20e3d105219a437482d81c71a6607746c241b99dc617bc77241a383722efc0d1848486b70b542d6822d06b60dac24c86d306d61b5434c85bb01b51b562ea877704aa089c4f085bf220a3ba2369c699003d16b6116836b0d321264039435b845a0d6c1b54545871a0db43b184a886b708b41a187a1093245ec17a82af0562081c53285450d321b4c1ad86db0b5a1b741ba83a50b7e089c36a8dc921b6038a36ec2cb1b9635ac0bf80b911d516b61c685ad09511b6e2e584ad0f3a01ca369c54b0135151634c822d22f6173425c849906860bd4157820714ca15120dfc6d3037e39640e28e7e837f06fc0db8ee28dab373c6f981b71c011b4e7608f030376399a0e3cec11e06071c67f46d1868627c2364c129023a358a362cc99022a32aa35aca830b82279a352cc8f026a35a2350cccd0a491a463488da7024a332a348c12702723272345c68b1b72049467c468b824e04e4651427582d209d22d8c2c3059211d2298c37707ce10d43d68464851716fc1458676837306e474b447d86ee0c7c21a8fef07cd0c3627a816923e9034e2df80d305e20c2416481a881a705a406941a9866607340d487cc81a713d418c867707ee1dfc05c86b3061a034a239c2c707190d7625c86db208a1dfc35985b108e60d74298847c8c7b13d403b863c8aaf089c2ab466d8886028a307cdbb024a33ea231c66d0bd1093e669860f016a09ec6658463049d19d60348ea70dfe337a1e5c675079a0f2c1dc8d108d1313b489a46818bb2006233aca7f07a20ef479446718032007c3a382e48cdb2c843a18e788ccb23dc0b48984854b0a94326c42f11ed192609a81211951191e26290c08c8b1efc22c41938d123bda08bcd9f197a045c6b8411f823e04cc653411b8e2e064c097811b193518f62de87d08c6b235c7a78013000e051409f82dd01d918ce2ea85d91431188e25780168c430b1c4b3461b898e422230ac4f90c3644f2308c6250bb518167bd801d06f903ae224845101d5180611585eb844e0d32111c223094d0a461d282e9095210a414883628947128c10e84a88bcf0c9c38a45e5a2ce11922f0cf330bf63cba2e1c5090bd2141c77745b594220f1c1de8ec68b5741041de83d11da5167e901837c8b0b16fc191833104520b0c89945818d320a622bec4f9088241a22bbc2dd0ce115d653483aa8adb14b47ac438b86ea20441c54561845a00622aac2550b7e007a2a9c24121723d622a3c681099e4192014c537005114f62df85bd137904c629e81390262321a29ecca1025e357a297cfdd0ae90fa61f482578b82095a296c86b128216fc4d1451b9b0e37cc0948cf0893706cc1704473893611cc2d883c286bb0d741a685b106c505360a688c10bee17fc7a34519803e090c34882e4857b391c0d68cce830b0ad40c24163857a058a28bc3192265000e0018b268a13000c5124507800629c20aec00302b9141600188e486fb000c1be450180061daa275c0030c2913a60018e4489cf000c61f44e5800631a2271c00322dd132600190b08983000c58644b9800640e225ac0031685)) (q (ReplayFast.packedGroup 6 0xc9c11a82d30c4a09dc0be82898486007c36c825484f7057413d801708ae0cbc2ad8243003e095425682cd100909ee0ae867f08ad09be1be801f06ba0c5a134c3430b05098e27b900e84b3131c165424b9d92041c769423b82d63b1a111c3b1091908661d8837e84270ec4245420b87620e82019c3c7006507ce2d1803283e30f2401941e3878a00ca0e7c4330065071e1e68032836712940194185893a00ca0c0c3bf006505de1de803282d70eec0194165877200ca0afc3b7006505661da8032820f0ecc019410587a200ca07ec695056903ae36486c481cb0c6c2ab40df88821852069c4f107f502f61a481b28173001c3e2409f8ad21a32009c01301c9020601985b51fe216aa002c27b000901f61e08032800b037c28a82130c72001438d801f00fa027c1bb831f0102156c1f8847d017209a4836844907ee1ebc2de826e81032954040409f8c72037c0ae8005010203f4109807d0612007c38d85d300e6090c27a822b0dea1e0c25682e50c1a09144238533040e10fc04f40818426005c03e801f01020964121408181be01ca03ec01f000a1c6c2e980df02ba084c05e807d01a60c4c07584b9020a020406880a302c2139421584e1020e17ac7b74107862612bc21b410581be05740028347017a084c38d801f00fa034c07585150c7219ac0828107011e16cc3a88835108a2162083c20b060a073c0f88b3d233d041628a828f03c615d2075c085010e1a7c062824a81a7034c07080eb00e612bc08283630c6210e2082c7ad08ad03ae070838d095210ec0b5837081c316c414c40d38a620fc203ec71b0bbe145431c807d20da21a47ef8344817b007c00280df02ba084c52a80d307e20ddc05e84350e36177c1a2808f0c7203f428a906d020a038205ec6130d7e02f43bc86f103e60d32069c63901be05740028a550e36177c28a828f068e0bfc0698657089e05d4075869f097217341be822b0a3503f60838091032a1b42075c0eb10d220ca075d0dd0cae196c0ae80fd22ae1a3c7f3845101d6178c1c785cd0af103f608282a101fa00843a886f881fb00fc2bc85cd0bc636a40c240d3800a1c6c1a380df02ba18e423b80d3020a038410382af05ea0a2487c84b902b1038629f809a81a70d1c15882f5047614fc4228164800b037c109800504321394311842301c2418406984a105e2129c2df913281a7037c211906101c2084c00282190c46139428a86390cd60d3c3828f6b04aa034c1ba81c701fa0e2a069c2130432037c27281a9003d0016109801f0a0e057c15c801701be0064002838d035212a2002c00304260c4c1a787051ed6037c0bb83a5038e0e2c00280d282ef084c189834f0e0a3dac56280df03520a8c0c088eb000a0d520afc2130a0e037c0ae815f07e205dc156826282bf037c0398213003e006428382c703520952070c2250445037e0af82d305ba09ec21880df01c20d8221bc22b08ae1a241724361803e0fcc22b84ad09da161412a4251958a12e440c845a81bf09ec12180df02bf057c13d821304a109f6386825482bf09ec28a82130c7209f438d803306c2174c300801f04aa115c276843302bd10c613d84238426005a20cc3250cce16343864361854e4002198c3070c1d0a9e836844911a5037e10980df04f715ec349863921da0f2c3a18f871089037e16982dd057205442ad801707e612b400f833101be08ac36587050e32115c1b082e4829f12ac01940fd889221a483680fd029d0806221864706b2419c068839b14ad00be0ae915d0762044c2e684b90402169c01784190132430c153839b03d10806100824121be2472017c15d097217340178d2d1e1606f42118e88805f169c25c85cd02ba0ec4089864f0caa158c211827b1eb2035c374839b005e13ac2188ef4805f3344694802f09d23422218c1b1037a13ac72486e91ce1108e15390b88833353c69f8c831a82437c0e48d451a8e00ac32a84e91a950fd6240847f1b690f9e6d684831db10f2e28886a0873f426c042837c837320a4384414d829a23041cf81b8875f14ac834439f918217cc2fc8ee88723167402f85111f910d462a8810e8263051c087837c816311ec0938130815b02b4058834a8237315408d434b827e046a15bc4d909aa0ebc24482b681df0d2c1a880ee86d704e4465430782720c1a01ec03d01450da63ba83e100650d9621b803286a317fc321434b9be21edc7104307824e3292028c69900a1010e0218441209624f2021c145028e0c1c019893d0d32209c0cc80431e9e18da183c2b312790b3e08684e71b610aee1cf8032856b038c8038351163e0d9214fd0e323d10a6e156847307e10a661b882bb07190a2e1ef83cb0065099615a8032835316fc0d44251802e094400e867084a3005c10dc24304aa068600c821b039a007c00186810e8e0a7c39f882105ca022c2198071147200ca0c1c255065208742df816f21f205747d9834a82e305c400c8561067e1f820b8c25502e20fcc00f821d0cfe115c19184ed05161bec06d4171846a0b3c12a81cd043a19fc22b83291f66007c17284c109da060c3ab87a482db410c00c40ef9bde17cc6fa403384a21bcc077816d0066099447a8895133212ec5d4842312ca02d44c986990c2103be36b877f04ca23d44cc870d127d00ce379830705be00cc077865e8067068401982df1d0e159c2d4859102e1) (ReplayFast.packedGroup 6 0x1247298cc9008a3694092804b87aa39441168424809333240228da5008e04940bb848109d6088c72f8731205a082c2bf8250808b332402281390092393a022ccc9008a394c118821d1ca200cc1ed843f06f9012666480451ca6012c10e8e5100660a2472b8fb91c821624024820b0e4209dc12f4049808a394c1448e5708fe0322022ccc9048e332410e8e5100660a2472b83d70146332410e8e5100660a2472b802b051e0a6410987331f7608641f68cc9005600cc03180450092354c72085511f7204c214cccc9005600cc2308d7b0aa2354c0228062851f332410e8e5100660a2472b83d700ba1ae47f4822308f207a210ec2891cae332410e81771e9e394a10ec2891cae33241ea8e53043a39040d88e4f0192332412384ea843b0a2472b83d51ca6332413b80f904390a2666485a11772072407c82771c9e397c73e84eb1ca509de1238cc884bf3fa4111425ba1062ee2123c1351b9108c60bb8247046212046d280f91c822ee40d886531c9d09463298e568463091c1188e510096044c12d83d904a1096e730839d0c9e0a2a128ce570afe088c852820a848f044c10e4231822608741ce837b07ba044c3258e5d045b117c3548fad042508762758e5e83f704140198e57013e39420f3c767014107864d2831904be079c0f08849138d079e12f81e10c421fa20f0c02f042e19fc30282cd0327145c27680d28313430c04e4185830a00bc11681930882173429681e10f2a17a42318b210682092437d8c7303120aa20f0c6990bb23d420ccc4410a5106160c2802f045a079c0cc82e7049220c437d89c11222285c5058a1d03c2281a0ccc1e7030a08b40cc8a2683cf00bc34c832903f63dca0ccc1e7045a23b4116802f0332412c2208954833300bc34c83ed0b8201dc0cc81fb813214a20ccc5cd045a17542f48d48830b00bc34c822d0332144400285270b9a14f42f48f510baa0664002822d005e1a6428885272096186404c85cd0a7a17a47a8863312a60acc50f89c3122607cc8a98077141206146a34199845a256401782b30d3208b40fd904b05be11044138147028a173429e81991eae0aec68980331e2907ee01782b3045a085c0fd88a306fa0e7c43985bf05ce21fc45f84f50baa073c7b741fb805e0acc0d941e7845a24da0c9d04b005d0616116802f0b02439c193869905660b6c1b38c4305fa030414f91b70c4a192c2d492070b1e04c41e58273032628840c28a1c832714f47ac40b7816e12040c941d38a2213dc29291fb0cae04c20d0ccb3024a36620c6d0e3213e009c7de417d94d23fea0aec5c10605034e22b80d312d2250c18d815d135a05f44c389ab0b7e06844bc8339044e063434c820d12ae175c3fd41a182ba26b44d589430b7e05f44c380d312d20c6c07189570676175c10e84b70c0606360be898708ae0acc0f9417d928605744d687e901a60b1c4b4415d88ae144c3498005134e05744c387430a4e26741b2817d12ae462c2e983e30a160aec213872d1ed62b144d5417d8bb205744c384570d26144c3a18527133a0d943e489aa82bb115c12489790d26250c069896907fa1f0c10685d30c52091c4ab40d381a605744c3817d1286089c22b89ab0b7e06344ce867903ce01c403b877111f10636069920308ad057637d80d39356034c47c815d130e26b44a184f312ae038c8b6897881a7115c0ae898712863ecc84d899d00e226ac33c877b0e4a034a0aec9ad1286057447c801d231e26720bec457058209244bc415d9356096c4a14031909a07a2017c01f02ba07ec01882d103a606840be8455042e08c40c684b904a200bc3bd86af04f508c60d084b903a605f427690450ef61b8c1a481fb02ba00c446181a10006085c3e3840f04aa090c5298018806305f40e981a108aa0df425c85cd04a200b43bd877d0dc61ac42e2867102ba07ec16981d304aa0c5411a82170686090c1958c250061074e12a801f034212e40ae81fb02fa13b419186770ef61b8c11888c304ee074c8ac427782ba07ec11888c3034212e40be84ed064619dc3bd87250ac20f0c18e80d28463068425c817d09da0c8c33b877d0d621dec37185cd005a05740fd8235042e08c42b082ef04ee0d0c1958c2505a600c620a80308463068425c817d09da0c8c33b877b0dc605748ac823103a7074c18e423182ba05c400b41fb83f6005c282801f02fa13b40d08217003e14b4257851683f706840ae856103a705c428c82e5048609540e9877a8343007c0d081eb8b7e09520d0c255034207ec0f5815d046212cc19b83f30532005a118c1fb046209bc0d0817d002e0574276867703d61bec2849164834309542df81fb06920ccc118817d09da085c3e3837903d606820fdc17d0462158400c801704860954386877d0d621714256877b0d5e01bc2df815d05ba07ec3fb82890a0907ee037801702ba085c25784e30c2e132c0fd870f04f50a2611a8bc30aed09ee0e781f30c1109de18f855b178e0fc2118c01d02b906860d0824282fb08c4002817d04f509be192832311d508c60ae8231065e115a118c231051e139c0868457096a057433f855b04de36646d1865b1b3a1ec40f9423182ba1bec0bec56102ba0b6c19384b308ae19fc31284c9051205f413b823105420bb4174841906210a8600f825509e6090a147c15d04f6158422b867f051d0a6634a83f8851f)))) (q (q (q (ReplayFast.packedGroup 6 0x342a5879f007e1042006c02d005e1104294865b028a051c05484f920d2003405e8185131a010c32a822f0c360634088809100b645cc04e87e5081a16fc7ac402d805e13e42209069001a02f40c283690516063c3b3809d081a0c841458fdb055100460c2802f06fa012c0188011005a00d42218097045e295405e8037022e01ec7ed806080f7099480f81a680c3166480c8f571f3100de00383a904ca00fc16b8130806b00b4008818505ae08bc1a18035013a023c04884dd023900d60178095218604741458145026205ec2e8836f07222be2016c011005e061486680350a5208bc1a1807b05ae193c52a8e63028a04c411e832d0b9a02f401b80ed022e174401684d100c208c203dc185006a08bc0088343005e14a416b864f220208f404e8a55026201ec3a8803f03d101ee01785290b9a0b5c1a1864f047a027452a81310d7a1d4405e80d9013d00d6008802f030a110c04b8285045e0d0c12482d7017e3e0c0a28e63042a30cc1968117006a00b40304011805e06140a08011139e3dcc3b6807b05ea034416b822f0b9a2f0c3a88a55013a110c7ff8100802300bc0a0801108860da414589cf06b202743b68e7301a2213a008c02f09f6052c0c2867d06d2099404c80971fb63dcc11782f505e60bdc17d82151b5240640088511056e123a018c37d00960b440178605028a04c43a6810301fe06240c586e901ae0a2c2e6852d006202220c5c131005e110c7ab85cd02010626168802f028a040c3a681850312110c8dc8f5704ca0a14134822e83130b4409880d70e9a06140c4828b045e0d0c7fe887905090626168814501fe04c406b81030e9a06240f481f50735056e0ad84ef01a504ee7838e83037a349a04fc117011101e678b81771a15012e025802f06fa01e404f8443013200bc3b685cd233a1a8c27d813b0cb643b48f6810082771734100409f805e012c03c860509f614a429182330cb6173414583910a5a0aa203cc04b013e04ec01784430a52191c2e6852d00f2196c1f090e3055104ee04f804b005e0df409d818b050a196c31a83ca831700bc0c5813b8a22074c4a9844902761a3a0c5c5cd0316080629680d4831717341ca8393000e14dc7f3813d8a5a069a03cc5110d8201e42af409f80960df40c5802f027a1d6c2e6818505ba126c08b809f034f07cc0d3409f8cb6196404f85db1fe104f62e6818505ba126c08b80d50cb647b409e41a79a4205dc796418987521d9c0c4418b809600bc1be8443031614dc10081a707b508060c58537005e110c2b481a70515062e0c2802f088614a4100818b05ba196c2e6849b07be045c36082a88403066c42b81f98cb60da20fac537034f3f247398188827b17342968d2d1e6e057c79241018a5a022206ac0d51a12078c69040d58066041478e40898d4601360268d13020e3422026c03302ee3c52025c37d009a00bc2888185045e05140988101011215d40fc86c1009607d403c85430a6e14d42c8866109ae13641308626811304c42e68089075a15b2044c5cd043901361be802f009a026429481450262022427d860504661adc02e805b0516195406a85a70401035604c81cf034d01ee062876c809b0df40c2802f045e0514098819b015204443a8805b013a110c03d869301aa08e409e8f852172089402691cb148904f6330813d03162f5211cc1310caa09cc5ea40d58c0a03547b982f305ee08547c18fa70a92164c429407b805e0df40a2819b030a08bc09880a90ea202742218131104e09cc0a280a90222016c03d42318b9a15b2112c5cd022e3d62111c0e11e3908762968240823b051409883690152215208ac5cd0a5a045208bc18501e9045608b811d02520454653411d823a358210dc017043618ec10e824505ae440400f822b005e090c12a85bf0e1a18f43bd82e50d5e14cc1af827a843b087425682cd002d0876121855b003e005c40282548433173425c8eec8307156c6fc40e183c6041c796405f81c2017c1f8417182e2060a109c16f0001082e121801f0416034c05d81eb07ed082e1f98243003e044c273820b01b6459c3c286cf1ed612ec5d4851913ca01ca105c113000a139a0fdcecf1db6057c67a41ef895a0df417388a111160e7c43d889f22da1c34448877301c63da42ee888c837320a40dc88b482af228407cc59f095903de0bb810719d50326125806b83c608ea034c2250001018e113817f0001017e0708465057e0dda025c0f90b35012611c861f0181011e69281e31a19011665b8107196900ae035802a80831a4c138402b88020faa000ccc90002393c01581c91cad00ae66480451b4a011c09280411cbe42642758e530092088c1ea87391ca21aec0158062809333240228da5024a010472f84eb1ca600cc2ac8e508083193c7304001999200040828e570066394402485591ca500060228da51992012472981250096012472980451b4a000412d9098800333240008d7b0092394c0228da5024a088c39886c700be34ea000d0a11992010472b81050092394c0228da5024a426411187310e721b1c35d800080bf0a040ab40019992395c0828047024a018c5dc800100be1b047358281213203da020c0491ca633240228da5024a07bc5c580c9038e00cc0fd80691ca215a4020803f07fe397480683991c82115423483811cbe42643058587051a12442b8862e8193) (ReplayFast.packedGroup 6 0x2b14008c8170ee500360258011042e00340118035030a00bc01f8043121a204a017c03500462514017804b0cfe00d4011896b136213dc2df823302fe00c2025c035004606144c4800d004600d40c2804b007e00bc10b80510a261a4c12485271012014c02e89290e3224ca02ec03500462024006821704ea0b0c4bd405393ea24bc5308a9905860572028c0350046012c0068185007e1ab2025c035004600bc27d910f0086034c4a289b10eca2052021c023030a00d44c4403f931205a447d4035801a044c0c2802f006a00fc27c84fb0a3e17342968043054a0752021c02f09ee13ec27c84e1001a06147118043131a09bc33b877d0d6210bc4eb88dd1235010e01784f709f613e4270800d121a034c02186770efa1ac45e3864c808710bc4d1403f805e144489e852d005e14442918099007e05843b88443227a173401a800d0226010c0258a870c9e0a9c4198fed0111012e01785110a46110c0f9403f805e14442918443227a173401a8217000a012c0288043007e0fa2028c00d030a085c332852d02d24634480404b805e110c21585cd001a061410b898d00a209bc02186650e8217544c74043997a041401981771c5238440298e18807f24347b140378cca1704475816901e900d601a802f0a5200340178443029e034a01ac953005d00c6006803114da373a018c02f0b9a00a4220808503ae00d2016c08503ad008e0c2802d008600c401b898d12de252401187ef0019008e011802e806f003401b803f120100de0c288f3001a23bc16487e911d500c6021802d001a061401888f310da23bc164849f01a6004403289008063010c00682170062012c29680370cf60cd40f084f1059a145a01bc043009614b4018800d006e00fc4a54037801a00dc0068217002207844b88ac509e20b243bd85170dc60bac072404b806200bc27d800d042e1104042869f2242012c4b8894b059206a424f895f01a6033404e404b80620cd4830800d042e012c49c82c922a1012e042800d00ba16fc10b8031039e451a018c00d030a085c49e80310646034c008898f0baa1e0c4c2808500c1010e0168185005e010c49e88f3131a16fc27d801d019609b406e8771064617344c280992242263c2868921221625cc4a882d3032a154a021c02d005e012c12480710632010c480800d059a0192021c043001901c647f8949137200748c789a28097012c23c800d0226043403888ff12fe007416180f30a5a17346de407188f20034089810d009600bc10b807109f6007433f87710a5a1734069809909da448443387c7023e145a038c31908f2044c08688f1058603cc5018dc10d262402025c00d042e0ae4169804b063201c433f801111e2280c4804071801a00bc10b80d309da01c427d801d221e14b4433819280e323ac2c288f08097003447f80438cfe00da016c479001a00bc10b802d008605a403b80b50176034c27b80110616012c15c82d305c6219c3818f690e92085c006816905c61c14367802f09ea0a4c28b80710b7214b4220812280ef00340b48185089a085c166807701a62b945e34077801a0b340b48185089a085c17187050d9e039c5d48155134601c4030c1d70365010e10b8185127a26342df80430e1a1dec35787731ed2478c169877d0d6213d4006804b06ae01c403b898504f601760eb80368097003405a80bb01a618945954043801a00fe0088036805b00340168037893e034a018c49f001900b623c800d005a00c40d94035a0420e9c1454031805e054422180310b4e072a018c02f088606bc018861d006a10742e48843006e0e14235852d030a08bc0068113005e14a432b8167032e043408a4037805e110c3804035805e110c01a838507c219542944035830a08bc0e8802f0b9a00da018c185005e110c1178035070a00c42e681d1006f186c2db4035805e110c3f24031805e110c2e48ab3035e06141178011001a044c01a8175108600dc0ed81970062197201bc8430a5a06bc17086410f0e059a01ac02f08862acc29681af001a044c0c285430a1e112c170810d08e2004c7e4813b0662107c345402d80223e9c017802d0886061411781fd035e14a47d58547006314b47ac865b055100b60d9800c802320c4017400d805e0044006802d0c0a480c45080311116223c16387e8806306140068892805b003444f8185001a224c445887b002200bc38687731ed2480c42e400d805e00440068605065e0614016822f005e110404e806f012215da016c02f005a01c4041807f00622434901915b016a00d40ad88eb12021fa415c82c1028a152c4784035805e44f42819203042e1b343678f690e0a00d40a2854b10ce0d3c160911b130100d615c82d110ce0d3a018c18511e600bc9018185131e24f42208529045e193c4c6879f22da25ca016c02f0882186c27c906905161ba40c682dd17a90036017801109f211048348185001a02e4117802d0d3e02140628751147100b6006802f088214a427c906900620e14017800d227a134426984f9088241a405c8185045e14a4196802d147200c477e80bd131a186c85e8037006a196c26f8146806b02f40c2898d05161ba401a4037828a196c16b828b0d8200d616c82a880630f6c0f483e100ba196c0a2402d83ee07fc3a8830f015602bc09f400d805a00bc220861b0a5213e40c2822f050a01bc32d8145028e)) (q (ReplayFast.packedGroup 6 0xc547b581df155e0074039401584aa00c400f85bf0692004c00a8005043619ac00081130072105c024832b05a61ee430b812b032a136a024c18700d100e605c8013001a36c417c910500d100c61a48013002a0014209821b000203c417c8069093e08cc27f80d2802b02e40008113002a02fc08684e704aa12bc006801f07e6104c18685bf058616140388243059e36ac27685cd0052195c22b80850f360e9a00ac005002702e41a4869b003e036c00a81eb00250056006904e8003003400a800107e200c4254822902ae19ec14a403180020db400a83f1095208a42df81570cf6004e006869b1f4e3eac77640018026000404390a7002a180400681870425000600a8013001e003425c85cd0c023b8c8ae8cf1039207040da8ec100023a4c16b8d58802b004c7d9837d06520b7c8bd800d0fc6173425c800f0bd214247838ee9038a3d1a009c013095a0b5c00a80d9002e003c00686010ce63b9c0e48cf4802b090c52a801f001a1f8c07180490499004e009801502ae07bc33d805e802b090c0068015006203943f18f9b00ae017401c801e80bb003c006836308ea2ec46ac80628073003401c81af00ea01741748227000101d620580498f0a3dac13e40398072012202bc00f001a03846ac8bb08073420401c404980ba0dcc0b1842c807301d41d24015802a00c616f82dd04b90056007800d02fa2ec2009c00f001a001402f84ad05be004c5b08bb080271554002805f05be003c0068f9b0f1a2ec40df80290ae9003e00780150b22003401c8057067a038c07e82d5033a2c6c3d080770026012408c85e9094600c2024c591163601240f740778d86193c14e40578072005400690e71afa0cfc3dd80770bce015a03bc00d0aca08442e44057802a16441d580072172016c007800d0026151402480eb0416368a024c65b016100e60078049053600e400680570c023b1202bc601002a003c024829b004a1a6c00286e9007200347618ebd08fe104a024c0150b2201248738b1b05f2032a024c00f0c02012432a869b000a12b404f8039046a036419580c08093180401c800f002a164400680c517f23b1419584b5009208d41a191b704f100e600780150b22196c7ec803905a6194c36084970c0202fa01cc00f002a16447ec865b001a180486680011b6e01dc0928cf4801f033c16b8015173a00e402b80dd01c6023c0a38145018e003c068825c81bb00548cb8038813b037407b8ec68073005406782d702f2033c16b8145019e0b5c01c80fb01c600342f1809b139e086c04e4039802a033c5ce86e901c616442d490210ad2003401c878f0135033e00a8591019e0b7c2ba40cf802a16446be86c10756180402d80e502260034050809b010a435425c85cd1d963b546788db11dda033c327856281cb007c00b8505095e094c12140e1801a10a4031838281b3086c34d40d7844e095204fc10d09ce003405f865b06d636aa022c017095e079201cc04d0086007c2df8378802b039c2b58039002a2c4c09840158072039c87185cd008a003432d86590b4a00e400a80d7013e12e4696409f835a027c75240d7801a33d4767809f826a08b2022c65b0072039c2b5800d1cde16a404f858b0b1e011406c403981ce15ac006803901ca16a406b858b0b1e038432d90e3008a07ea070c0e70ad600e42d4858f001a06ac87180e081cf00340d1865b019b039c00080cd1079039e13381c308b903962b2800d0072009c2d480a30b1e101c01f80e18cb60a1c06e80e1038606b40af8e9a81c3041c31f40dd81ee00cc67640d781ae00e406cc0d70ad616a42c790e30099035e00687fe819b06940de8cd68073003421f8038802b0054006819f019a0884006860102da4332066cdd91bd606c4658408d801a0282034c00d04aa05bc034401d803a0b9202fc0cd003e005c02f808d07e6180406d821f0f161acc0a980730f3209548b68242819b0fcc00f80170632033430082c10632277c06d40cd93a21012065c69b001a170a02fc01700be02e6114825480bf032c00f800d01b61a6c76280b90f161acc189801700be0df416183f280bf02341a783530eb2017a065c2b9002e023400f8319069e1c0c06d8f69017103160068182817f003427387fc817b46d401dc00d007502ee0828ed2817331742f240b59936049c0d040ab826a365a054c1350272068204fcecf006633d204ec69b0c02086204cc10500663c8204bc1c702ca01f4681403b8076028a04acedb02b23b3a046c4e3002d022676b84811b6501ee62e85d51f4101de1c6817f095101c614b865100cb0fd41f34061826e04d4674405d85d205fc1b940538b1616a47c18f8507de008a028c00d0145012e070822302d63c52022c5f11e72041c7934043808a00cc0bb8e0a807f00fc0bb80331e3100fe68c81071a1900d601a8d0502ee3c4201ac033020e343a018c5091ddd00be2888487005a1574459402d8a3e1d72011c4bd04e22c82008c00d0022251487b801112d60034135806280232624008842b088200b401189ed232a2a7a011c023005b1f2c4d940118f9600340088031005a00ba018c7cb002219fc2e889b1099a0234018894513661fbc4b5403182ae22bc0e79194802300c404287cb0fd616e44d880d309da004482240318f960034017c99f004617344fe8257045210bc76f40238046463c4fd40238f96) (ReplayFast.packedGroup 6 0xac085834a800301fc0028001012d005603f801b000201dc00a807f0dee006a00ac01b003a01fc03b80150726010c03f8077002a0e4c006809c803b005c0068f410135006e03f8077002a0e4c0068045003a027c00d807f00ee00541c9800501aa17c478f80331a45007604f807f00ee00541c980ff0095006e03f8077002a0e4c2e6807f003603542fd807f001a0014035401b80fe003400d85ed0bf6078c766401b80fe035200ac00d002a3e9c00e801b004614dc03f802f1e961aac0018052805f003400a8fa7003a006c011853700fe00bc2fa8eed0d56000c04a402f801a00547d3801d0036008c29b807f1ea21aac0018f2702b23ce2011c0230bda17ec77740239e9a17c4773401b802a1684011802f002a01dc0068017003a008c1f485d51f4e024405f80a7003e03a400d4023803a00547d38017001a008c0688091017e029c00f80e90a76006a011c565003a01fc00680170ad615a403b8e891e4a353c77681d9045646ec4eb401d802a3e9c29b807700fe00342e68003007e008c2d0801d009a00be03b842b01ea0fa4115807a8047012c06485f10bf603e40838f1e802b0054039802306020034017807f07de01dc2e68040805f14e429b807700fe003413f85991fce12c40174041807e03ac0fd403f9fe203c40404015800a00fc590804107de005201fc07700fe3fc41ca80071b52025a002c01700fe0012016c02d02ee02ea016cced02d633ba001c01700fe000a015c08701061124016401780fe00ac00b808700ba03f48f6803e802f005c02f808300ae00ac03b807f008e00fc46b8f4f0c6a046a023c05f005601fc04c804680a7014c7988f1903e23462021c04d0be2010a00bc07f01fa005c034865b00f23d3c0a280ed003d01e604f802b00fe03fc026404381f6041c03c401781fa0404015807f014a010c32d8f4f028a005c00f410181fa00ac03f91ed008503fe03b852c81fb027c03f802b00ee0802076c137001d014e02981590302343204fc0770b9900b60168068805701fc03b90d5012e102429c802b0a6e43847f3875b010e027c224802d0296430a04bc07700fe03b200dc01b1c7101160228ec9006633ba01ac097006903ee03c80331a2903e62f085f50be23cb207bc64f092d03ce32d807081c7030403380a0815b066c0888395015a038a078c1a70bf617c479781771a4503b62e6813c81d7012c2fd8f3100a7041c790400180a60002017c02f000100b601680008047008c000401180220002072c1990001038e13180008083010400040e18722000206fc283000103767de800081b711c400040d984b2000206bc20f0001034e0ee800081a3083400040cf8e6a0002065c0df0001031e1d78000818b191c00040c18cda000205fd0f7000102e63b78000816b1c2c00040b38fd60002058c2b3000102be8348000814f426c00040a5a1da000204fc953000102468a28000811f41ac0004089a0960002043c5110001020e27b800080ff110c00040778882000203ac43d000101ce349800080e314a400040698a4a0002032c5230001018e290800080bf147c000405d8a3a000202bc4fb0001012627c8000808b04140f18cea806307b4050401f80020df4220800d003e07bc01881b9008a3b842ec888c808b00043ca913c80630004024804506fa015c1418441001a028400f85e31136017402f8207041203e445085290d4e193c018405f80020df4220801f001a017477085d52406228202ec1ef0745015e000837d008a0a0c006844101421f64024c03906f90116000837d0afa07bc1d1800106fa110400681e70002007c1be8441001a3b4415d889a803f0df400f80398002110400680a301420a2c89e836900b2144420690a30299007e1be801f00020df4220800d0106021403f80a10c8e186c294913d2406134426985111142073c3ec85d507b6004c1c3840d113601143a880390b22080c10382050b6e05d411f804901660434155865508a5012600080e904c242b4229404583de06e434380a7011100e6000837d010a44f4288889b0882003405087d9240622840f785030a52020c3a880391126073c1be80130baa19a40068c5d0f0a222c43d80d304520524277844708363b5a01cc89b0fb207bc104864f00620e8c032403183de043405782af1126222c15c87e8803f00042208050803b1a640004019908204e40938caa802f02a405a401587ba0992009c82d0001003e0d080a9058900162ca80039fce0034052400181ae004c00080e3000a005412a4001801e090c0018001022626341a6855b018a03640224015801e090c00f83f322da036a002c00102261a5400280be801f004c00a80e30002044c2aa8fb30b9a003400782cf067e1e842a7869505b6089c148400f802a3ecc2e6800d00260cfc3d080e30bce09ac00b85550002044c0078019055220cc34e859a80331554000800f001a146c5488a87037629b200bc013002a153c19f800d0bce09ac3d086571f6617342aa800f139a13fc2248f71012211b4050844507a6455c34e82a8802b000c00b40138006005c12a80130486007c00c870d0db21dcc7b4835b0df605ba009c01902e2007a001c015000602e40008255062a007c186801304860fcc00c82c3039a40cc00e870480270d24009821b04aa005400180b9000200640e6801d0e0a0b343e6401d8b7e))) (q (q (ReplayFast.packedGroup 5 0x2b840fc401980020314038800d0142028c02a8551000607a42068ae1003a04c2008c01b0022008c0928013003217f46cf40238032004c2fe8cbc80370004008800d014602842a88a91003217f40094019801a000405180a119720044092812f1b3615446b64013801a000405080a319620044011812f0aa21a92003c001001a02841a880a2800b001400380130021001e00080068027000467d8137197100160008005000f001c14540058016007c0098001003204cc0028d9a803300040098dbb000b000400680a1014615440024013824a0046005801e8013000c013807500560e2414588430cde0f9401780090022196c072400980ea01240438009005a2164027805b00de0082008c02f004e000c03a802b0516438c005801f001a004c00d810f051600948298019016e195400880e918aa472c6a686828037006c829803306d5006e00d8173038606dc32a824f191500ce0db8690805f009c001807500560a2c87180e6805b03dc0044027800601d4017802700660034016402f8006009c006802f0067038405a402f80ea03cc0664027a1c6000c3d480750092163c1ea856b02ea0f947ad802701b900b633a8bb90fce17fc15e402b87b600d2011c1250155006e2108191119d002e000800b06d2006c16e818f00060034050828b00b20b5c34180c100462b8433a8bb90bfa0aa2011c003001a000400580e301420a2c02c80c500e2006c0bd801d8cae036a00dc00d01a6000a00bc00101110056005837d0e3e000400a80710c9e196c00b8057019e02bc29680110ac604dc090847f1b7a0dbc77a4017800201c432d800b06fa000c0588017026a00dc67f4017801604dc1be40158a5a1c7c005837d000201c432d8e01027232f2005c0030002003407980d28013021c0314005800a362c0998d6c800b04a40968dfc8007000400680a1000a000401d80510012000c1459097017a0314038800d0cb6195401e9077003e1544345816506610026041804921c1001600080710016196c0008071002a007c004800500a20d4419840158016000400680050cb600f2004c00b0012000403e81c7006a31bc642400b80020da2004c08b0009001e00080f2800b0004046400380020034032808703cd000600b807700fe003404d8001000a000c04e85cd0085000e00a801700ee01fc00680030212100c2a0806d00550016000807f001a001429b85690ade000c00540058002003400a807700fe1a341cb8009000e00140a185af01b2473c32a800b81e200b2002c017001a01fc03b8397000e0f3c3468015005604c41a5800505ae02b2002c07700fe1a3400a8017001a0e5c00383cf0016) (ReplayFast.packedGroup 3 0x33c1b48af7054a14b43af87f48027003400080a1051639cc29b8541029a00e42e340118022004c00c801b000200340508cb9197e32ec3ec87dc8023000405c801100523f72009c01b0002004c65c401d8002003401840138bfe004a00cc011003200040388011015e2114342800d0c9e03ba00dc01d0046006c00680010146028403380110006002c145836915ee01642068ae10ade031c010809306fa035c11b8fcb004a0b840544025868620aa011c011003a003400080a300060a2c1b48af70dd215bc063401d8036002c000801f00e2196c054401b8022006600680010142028c2a8800300e2006406f808f0262)) (q (ReplayFast.packedGroup 2 0x1402b80af003a005414540078006001404280b320a2032a002c0010172005c00280030a920022002c0030022002c00082a50a5a001406181d4800700440058001001a000c00f80710cb601840038649001e17dc183400f8016007c003800e8007005c006800101460044001800b0026021c06f80af011e) (ReplayFast.packedGroup 0 0x16007c00380030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27916 : (runProg 6 (evenMask 217) (s27916,get4 s27916 0) p27916).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h15 h20 h39 h44 h56 h64 h68 h72 h79 h80 h84 h86 h103 h108 h120 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27916 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4322 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1184,(R Z5502 u86 86),Z1184,Z1184⟩,⟨Z1954,Z6498,Z1954,Z1954⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7439 u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u72 Z284 72),Z4911,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1360,Z5756,Z1360,Z1360⟩,⟨(R u44 Z2198 44),(R Z6717 u68 68),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z3234 u64 64),(R Z7556 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z547,(R (R Z5072 u15 15) u79 79),Z547,Z547⟩,⟨(R u93 Z1491 93),Z6078,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2364 109),(R (R Z6838 u64 64) u68 68),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3613,(R Z7711 u64 64),Z3613,Z3613⟩⟩,⟨⟨(R u20 Z897 20),(R (R Z5257 u15 15) u79 79),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1735,(R Z6334 u80 80),Z1735,Z1735⟩,⟨(R u49 Z2586 49),(R Z7214 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4448,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u56 (R u20 Z1208 20) 56),(R Z5575 u126 126),(R u56 (R u20 Z1208 20) 56),(R u56 (R u20 Z1208 20) 56)⟩,⟨(R u39 Z1984 39),Z6546,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u124 Z2986 124),(R Z7462 u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R u72 (R Z404 u68 68) 72) u80 80),(R (R Z4936 u15 15) u79 79),(R (R u72 (R Z404 u68 68) 72) u80 80),(R (R u72 (R Z404 u68 68) 72) u80 80)⟩,⟨Z1394,(R Z5809 u126 126),Z1394,Z1394⟩,⟨(R u44 Z2247 44),(R Z6768 u68 68),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3319,Z7583,Z3319,Z3319⟩⟩,⟨⟨(R u44 Z572 44),(R Z5146 u126 126),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u29 Z1508 29),Z6146,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2482 u108 108),(R Z6869 u68 68),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3647,(R Z7758 u64 64),Z3647,Z3647⟩⟩,⟨⟨Z988,(R (R Z5280 u15 15) u79 79),Z988,Z988⟩,⟨Z1789,Z6380,Z1789,Z1789⟩,⟨Z2628,(R Z7305 u80 80),Z2628,Z2628⟩,Z4088⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4546 u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1304,(R Z5623 u126 126),Z1304,Z1304⟩,⟨(R u72 Z2071 72),Z6588,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u124 Z3035 124),Z7489,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z483,Z4981,Z483,Z483⟩,⟨(R u20 Z1418 20),(R Z5974 u68 68),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2312 45),(R (R Z6790 u68 68) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3385,Z7638,Z3385,Z3385⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R (R Z5213 u15 15) u79 79) u86 86),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1583 93),Z6212,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2511 113),Z6987,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3756,Z7810,Z3756,Z3756⟩⟩,⟨⟨(R u20 Z1005 20),(R (R Z5429 u86 86) u126 126),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u44 Z1829 44),Z6428,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u56 Z2750 56),(R Z7352 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z4164⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4656,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1343,Z5687,Z1343,Z1343⟩,⟨(R u44 Z2151 44),Z6666,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7511 u64 64),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z504,Z5023,Z504,Z504⟩,⟨(R Z1460 u84 84),(R Z6010 u68 68),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2329,(R Z6812 u68 68),Z2329,Z2329⟩,⟨Z3530,Z7663,Z3530,Z3530⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z5235 u15 15) u79 79),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1650,Z6278,Z1650,Z1650⟩,⟨(R u49 Z2531 49),Z7183,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3849⟩,⟨⟨Z1116,(R Z5466 u86 86),Z1116,Z1116⟩,⟨(R (R Z1870 u68 68) u108 108),Z6464,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2831,(R Z7418 u80 80),Z2831,Z2831⟩,(R (R Z4218 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4342 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1194,Z5520,Z1194,Z1194⟩,⟨Z1963,Z6512,Z1963,Z1963⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7443 u64 64) u80 80),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R Z298 u86 86),Z4920,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1370,(R Z5772 u126 126),Z1370,Z1370⟩,⟨Z2230,(R (R Z6749 u68 68) u80 80),Z2230,Z2230⟩,⟨Z3258,(R Z7560 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R Z559 u79 79),(R Z5096 u86 86),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1495 93),Z6090,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2385 45),(R Z6843 u68 68),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3618,Z7725,Z3618,Z3618⟩⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R (R Z5262 u15 15) u79 79),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1751,Z6350,Z1751,Z1751⟩,⟨(R u49 Z2591 49),(R Z7237 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4466,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u56 Z1216 56),Z5588,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u39 Z2002 39),Z6554,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2999,(R Z7474 u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z434 65),(R Z4956 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1403,Z5846,Z1403,Z1403⟩,⟨(R u44 Z2255 44),(R Z6775 u68 68),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3326,(R Z7611 u64 64),Z3326,Z3326⟩⟩,⟨⟨Z576,Z5159,Z576,Z576⟩,⟨(R u93 Z1529 93),Z6156,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6875 u68 68),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3679,Z7770,Z3679,Z3679⟩⟩,⟨⟨(R u20 Z993 20),(R (R Z5293 u15 15) u79 79),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1813 u103 103),(R Z6398 u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2677 u84 84) u120 120),Z7312,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,(R (R Z4122 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4568,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1316,Z5638,Z1316,Z1316⟩,⟨(R u109 Z2110 109),Z6606,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3051,Z7496,Z3051,Z3051⟩⟩,⟨⟨Z489,(R Z4989 u126 126),Z489,Z489⟩,⟨Z1425,(R Z5982 u68 68),Z1425,Z1425⟩,⟨(R u109 Z2316 109),(R Z6794 u68 68),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3427,Z7646,Z3427,Z3427⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R (R Z5220 u15 15) u79 79) u86 86) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1606,Z6220,Z1606,Z1606⟩,⟨(R u113 Z2515 113),Z7027,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3763,Z7835,Z3763,Z3763⟩⟩,⟨⟨(R u20 Z1009 20),(R Z5437 u86 86),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1834,Z6436,Z1834,Z1834⟩,⟨(R (R (R Z2782 u86 86) u120 120) u126 126),(R Z7399 u80 80),(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z2782 u86 86) u120 120) u126 126)⟩,(R Z4182 u126 126)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4672,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1347,Z5710,Z1347,Z1347⟩,⟨Z2180,Z6678,Z2180,Z2180⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7521 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z508,(R Z5049 u126 126),Z508,Z508⟩,⟨(R u29 Z1473 29),(R Z6018 u68 68),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2333 45),(R Z6818 u68 68),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3538,Z7678,Z3538,Z3538⟩⟩,⟨⟨Z789,(R (R Z5240 u15 15) u79 79),Z789,Z789⟩,⟨(R Z1656 u80 80),(R Z6294 u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2551 113),(R Z7190 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3856⟩,⟨⟨Z1121,(R Z5472 u86 86),Z1121,Z1121⟩,⟨(R u109 Z1917 109),Z6474,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7422 u64 64) u80 80),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,(R (R Z4229 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4362 u86 86) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1198,(R Z5549 u126 126),Z1198,Z1198⟩,⟨Z1972,Z6520,Z1972,Z1972⟩,⟨Z2952,(R Z7448 u80 80),Z2952,Z2952⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4925 u15 15) u79 79),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1383,Z5778,Z1383,Z1383⟩,⟨(R Z2236 u108 108),(R Z6753 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3263,Z7572,Z3263,Z3263⟩⟩,⟨⟨(R Z564 u79 79),(R Z5113 u126 126),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1500,(R Z6112 u80 80),Z1500,Z1500⟩,⟨(R u109 Z2409 109),(R Z6850 u68 68),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3633,Z7733,Z3633,Z3633⟩⟩,⟨⟨Z936,(R (R Z5268 u15 15) u79 79),Z936,Z936⟩,⟨Z1756,Z6360,Z1756,Z1756⟩,⟨(R u113 Z2605 113),Z7285,(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R (R Z4056 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4496,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1254,Z5602,Z1254,Z1254⟩,⟨(R u39 Z2035 39),(R Z6568 u64 64),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R Z3024 u60 60),(R Z7480 u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4961 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1409,(R Z5956 u68 68),Z1409,Z1409⟩,⟨(R (R u44 Z2266 44) u60 60),(R (R Z6781 u68 68) u80 80),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3337,Z7624,Z3337,Z3337⟩⟩,⟨⟨(R u44 Z581 44),(R Z5176 u126 126),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1554 29),Z6170,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2496 49),(R (R Z6882 u64 64) u68 68),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3725,(R Z7786 u64 64),Z3725,Z3725⟩⟩,⟨⟨(R u20 Z997 20),(R (R (R Z5301 u15 15) u79 79) u126 126),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1818,Z6406,Z1818,Z1818⟩,⟨(R u113 Z2714 113),Z7338,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4138⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4602,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1327,Z5658,Z1327,Z1327⟩,⟨(R u109 Z2122 109),Z6616,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3085 124),Z7502,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z496,Z4997,Z496,Z496⟩,⟨Z1442,(R Z5990 u68 68),Z1442,Z1442⟩,⟨(R u109 Z2320 109),(R Z6801 u68 68),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3454,Z7652,Z3454,Z3454⟩⟩,⟨⟨Z671,(R (R Z5224 u15 15) u79 79),Z671,Z671⟩,⟨(R Z1629 u64 64),Z6238,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2519 113),(R Z7080 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3813,(R Z7845 u64 64),Z3813,Z3813⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5445 u86 86),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1838 44),(R Z6448 u64 64),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R (R Z2786 u86 86) u120 120) u126 126),(R Z7407 u80 80),(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R (R Z2786 u86 86) u120 120) u126 126)⟩,(R (R (R Z4196 u15 15) u79 79) u86 86)⟩⟩,⟨⟨⟨Z247,(R Z4702 u126 126),Z247,Z247⟩,⟨Z1352,Z5718,Z1352,Z1352⟩,⟨(R Z2185 u108 108),Z6692,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3179 u64 64),Z7534,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z512,(R (R Z5061 u15 15) u79 79),Z512,Z512⟩,⟨(R u29 Z1483 29),(R (R Z6026 u64 64) u68 68),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2337 45),(R Z6824 u68 68),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3566,(R Z7686 u64 64),Z3566,Z3566⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5246 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6302 u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2555 113),(R Z7197 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3868⟩,⟨⟨Z1170,(R (R Z5479 u86 86) u126 126),Z1170,Z1170⟩,⟨Z1937,Z6482,Z1937,Z1937⟩,⟨(R u56 Z2844 56),(R Z7428 u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩,(R (R Z4236 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4378,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1202 20),Z5558,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1976,(R Z6532 u64 64),Z1976,Z1976⟩,⟨(R Z2970 u60 60),(R Z7456 u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u72 Z395 72),(R (R Z4930 u15 15) u79 79),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1389,Z5796,Z1389,Z1389⟩,⟨(R Z2240 u108 108),(R (R Z6763 u64 64) u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3309 124),Z7578,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z568,Z5133,Z568,Z568⟩,⟨(R u29 Z1504 29),Z6126,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u44 Z2453 44),(R (R Z6855 u64 64) u68 68),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3641,(R Z7740 u64 64),Z3641,Z3641⟩⟩,⟨⟨(R Z983 u84 84),(R (R (R Z5275 u15 15) u79 79) u126 126),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1762,Z6368,Z1762,Z1762⟩,⟨(R u113 Z2615 113),(R Z7296 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4074⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4518,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1287 93),(R Z5615 u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2044 56),Z6580,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z3031 124),(R (R Z7485 u64 64) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z471,Z4973,Z471,Z471⟩,⟨Z1413,(R Z5966 u68 68),Z1413,Z1413⟩,⟨(R u45 Z2299 45),(R (R Z6785 u68 68) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3355,(R Z7631 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u44 Z585 44),(R (R (R Z5209 u15 15) u79 79) u86 86),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1566 29),Z6190,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2507 113),Z6946,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3732,(R Z7793 u64 64),Z3732,Z3732⟩⟩,⟨⟨(R u20 Z1001 20),(R (R (R Z5312 u15 15) u79 79) u126 126),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u44 Z1823 44),Z6414,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2734,Z7344,Z2734,Z2734⟩,Z4148⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4618,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1332,Z5667,Z1332,Z1332⟩,⟨(R u44 Z2139 44),Z6658,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u124 Z3093 124),Z7507,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z500,Z5015,Z500,Z500⟩,⟨Z1451,(R Z5998 u68 68),Z1451,Z1451⟩,⟨(R u109 Z2324 109),(R Z6807 u68 68),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3495,Z7658,Z3495,Z3495⟩⟩,⟨⟨Z695,(R (R Z5229 u15 15) u79 79),Z695,Z695⟩,⟨Z1641,Z6270,Z1641,Z1641⟩,⟨(R u49 Z2526 49),Z7165,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3829,(R Z7850 u64 64),Z3829,Z3829⟩⟩,⟨⟨Z1107,(R Z5457 u86 86),Z1107,Z1107⟩,⟨Z1856,Z6456,Z1856,Z1856⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7411 u80 80),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩,(R (R Z4208 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R Z4732 u126 126),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1356,(R Z5736 u126 126),Z1356,Z1356⟩,⟨Z2189,Z6704,Z2189,Z2189⟩,⟨Z3183,Z7543,Z3183,Z3183⟩⟩,⟨⟨(R Z537 u15 15),(R (R Z5066 u15 15) u79 79),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R u93 Z1487 93),Z6054,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2357 109),(R Z6830 u68 68),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3589,(R Z7704 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5251 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6312 u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2574,(R (R Z7201 u64 64) u80 80),Z2574,Z2574⟩,Z3876⟩,⟨⟨Z1179,(R Z5494 u86 86),Z1179,Z1179⟩,⟨Z1947,(R Z6490 u64 64),Z1947,Z1947⟩,⟨(R u56 Z2852 56),(R (R Z7433 u64 64) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩,(R (R Z4252 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4326 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1186,(R (R Z5508 u86 86) u126 126),Z1186,Z1186⟩,⟨Z1956,Z6500,Z1956,Z1956⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z7440 u80 80),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u72 Z286 72),Z4912,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1362,(R Z5759 u126 126),Z1362,Z1362⟩,⟨(R u44 Z2199 44),(R Z6726 u68 68),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z3235 u64 64),Z7557,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z548,(R Z5092 u86 86),Z548,Z548⟩,⟨(R u93 Z1492 93),Z6082,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,(R Z6839 u68 68),Z2382,Z2382⟩,⟨Z3614,Z7718,Z3614,Z3614⟩⟩,⟨⟨Z908,(R (R Z5258 u15 15) u79 79),Z908,Z908⟩,⟨Z1736,(R Z6336 u80 80),Z1736,Z1736⟩,⟨(R u49 Z2587 49),Z7224,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3881⟩⟩,⟨⟨⟨Z35,Z4450,Z35,Z35⟩,⟨(R u56 Z1210 56),(R Z5579 u126 126),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u39 Z1987 39),Z6548,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 Z2987 124),(R Z7463 u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R u72 (R Z405 u68 68) 72) u80 80),(R Z4952 u86 86),(R (R u72 (R Z405 u68 68) 72) u80 80),(R (R u72 (R Z405 u68 68) 72) u80 80)⟩,⟨Z1395,(R Z5816 u126 126),Z1395,Z1395⟩,⟨(R u44 Z2249 44),(R Z6770 u68 68),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3320,(R Z7587 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z573,Z5150,Z573,Z573⟩,⟨(R u29 Z1509 29),Z6148,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6870 u68 68),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3672,Z7761,Z3672,Z3672⟩⟩,⟨⟨(R u20 Z990 20),(R (R (R Z5283 u15 15) u79 79) u126 126),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1799,Z6382,Z1799,Z1799⟩,⟨(R u56 (R u20 Z2647 20) 56),(R (R Z7306 u64 64) u80 80),(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩,Z4094⟩⟩,⟨⟨⟨Z88,Z4550,Z88,Z88⟩,⟨Z1307,Z5633,Z1307,Z1307⟩,⟨(R u72 Z2074 72),Z6594,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z3041,Z7490,Z3041,Z3041⟩⟩,⟨⟨Z485,Z4982,Z485,Z485⟩,⟨Z1419,(R Z5976 u68 68),Z1419,Z1419⟩,⟨(R u109 Z2313 109),(R (R Z6791 u68 68) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3412,Z7641,Z3412,Z3412⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R (R (R Z5215 u15 15) u79 79) u86 86),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u93 Z1590 93),Z6214,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2512 113),(R Z6991 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3758,(R Z7811 u64 64),Z3758,Z3758⟩⟩,⟨⟨(R u20 Z1006 20),(R Z5430 u86 86),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1831,Z6430,Z1831,Z1831⟩,⟨Z2754,Z7390,Z2754,Z2754⟩,Z4168⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4666 u126 126),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1344,Z5688,Z1344,Z1344⟩,⟨(R u44 Z2152 44),Z6668,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7514,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z505,(R Z5027 u126 126),Z505,Z505⟩,⟨(R u29 Z1468 29),(R Z6012 u68 68),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2330 45),(R Z6813 u68 68),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3531,Z7673,Z3531,Z3531⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z5236 u15 15) u79 79),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1653 u80 80),Z6282,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2532 49),(R Z7187 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3852⟩,⟨⟨Z1117,(R Z5467 u86 86),Z1117,Z1117⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6470,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7419 u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,(R (R Z4220 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4344 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1195,(R Z5530 u126 126),Z1195,Z1195⟩,⟨Z1967,Z6514,Z1967,Z1967⟩,⟨(R u49 Z2895 49),(R Z7444 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z300,(R (R (R Z4922 u15 15) u79 79) u86 86),Z300,Z300⟩,⟨Z1375,Z5773,Z1375,Z1375⟩,⟨Z2232,(R Z6750 u68 68),Z2232,Z2232⟩,⟨Z3259,(R Z7563 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R Z560 u79 79),(R Z5097 u86 86),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1496 93),Z6094,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6844 u68 68),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3619,(R Z7726 u64 64),Z3619,Z3619⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (R Z5263 u15 15) u79 79),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1752,Z6354,Z1752,Z1752⟩,⟨(R u113 Z2602 113),Z7240,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4488,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u56 (R u20 Z1219 20) 56),Z5593,(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨Z2030,Z6556,Z2030,Z2030⟩,⟨Z3018,(R Z7475 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z440 65),(R Z4957 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1406,Z5856,Z1406,Z1406⟩,⟨(R u44 Z2257 44),(R (R Z6778 u64 64) u68 68),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3328,Z7618,Z3328,Z3328⟩⟩,⟨⟨(R u44 Z578 44),Z5160,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u93 Z1532 93),Z6158,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6876 u68 68),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3680,Z7771,Z3680,Z3680⟩⟩,⟨⟨(R u20 Z994 20),(R (R (R Z5296 u15 15) u79 79) u126 126),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1814 u103 103),(R Z6400 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2681,Z7332,Z2681,Z2681⟩,(R (R Z4124 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4593,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1321,(R Z5645 u126 126),Z1321,Z1321⟩,⟨(R u109 Z2115 109),Z6608,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3080 124),Z7498,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z491,Z4992,Z491,Z491⟩,⟨(R u20 Z1427 20),(R Z5984 u68 68),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2317 109),(R Z6795 u68 68),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3430,Z7647,Z3430,Z3430⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z5221 u15 15) u79 79) u86 86),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1612,Z6222,Z1612,Z1612⟩,⟨(R u113 Z2516 113),Z7028,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3764,(R Z7836 u64 64),Z3764,Z3764⟩⟩,⟨⟨Z1042,(R Z5438 u86 86),Z1042,Z1042⟩,⟨(R u44 Z1835 44),Z6438,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R Z2783 u86 86) u120 120),(R Z7400 u80 80),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩,(R Z4184 u126 126)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4676,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1348,Z5711,Z1348,Z1348⟩,⟨Z2182,Z6680,Z2182,Z2182⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7523,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z509,(R (R (R Z5058 u15 15) u79 79) u86 86),Z509,Z509⟩,⟨(R u29 Z1474 29),(R Z6020 u68 68),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2334 45),(R Z6819 u68 68),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3540,Z7680,Z3540,Z3540⟩⟩,⟨⟨Z790,(R (R Z5241 u15 15) u79 79),Z790,Z790⟩,⟨(R Z1657 u80 80),(R Z6296 u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2552 113),(R Z7191 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3857⟩,⟨⟨Z1148,(R Z5474 u86 86),Z1148,Z1148⟩,⟨(R Z1920 u103 103),Z6476,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7423 u80 80),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,(R (R Z4230 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4364 u86 86) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1199,Z5550,Z1199,Z1199⟩,⟨Z1973,(R Z6529 u64 64),Z1973,Z1973⟩,⟨Z2965,(R Z7451 u80 80),Z2965,Z2965⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4926 u15 15) u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1384,(R Z5781 u126 126),Z1384,Z1384⟩,⟨(R Z2237 u108 108),(R Z6758 u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3296 124),Z7573,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z565,Z5114,Z565,Z565⟩,⟨(R u29 Z1501 29),Z6114,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2411 109),(R Z6851 u68 68),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3635,Z7735,Z3635,Z3635⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z5270 u15 15) u79 79),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1759,Z6362,Z1759,Z1759⟩,⟨(R u113 Z2612 113),(R Z7286 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R Z4062 u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4506 u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1255 29),Z5603,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6570,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u124 Z3026 124),(R Z7481 u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z455,(R (R Z4964 u86 86) u126 126),Z455,Z455⟩,⟨Z1410,(R Z5958 u68 68),Z1410,Z1410⟩,⟨(R (R u44 Z2267 44) u60 60),(R (R Z6782 u68 68) u80 80),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3339,Z7625,Z3339,Z3339⟩⟩,⟨⟨Z582,(R Z5181 u126 126),Z582,Z582⟩,⟨(R u29 Z1555 29),Z6178,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2499 49),Z6906,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3726,Z7787,Z3726,Z3726⟩⟩,⟨⟨(R u20 Z998 20),(R (R Z5302 u15 15) u79 79),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u44 Z1820 44),Z6408,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2719 113),Z7339,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4140⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4604,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1328,Z5663,Z1328,Z1328⟩,⟨(R u109 Z2128 109),Z6624,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3087 124),Z7503,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z497,Z5002,Z497,Z497⟩,⟨(R u124 Z1443 124),(R Z5992 u68 68),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2321 109),(R Z6803 u68 68),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3455,Z7654,Z3455,Z3455⟩⟩,⟨⟨Z682,(R (R Z5225 u15 15) u79 79),Z682,Z682⟩,⟨(R Z1630 u64 64),Z6246,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2521 113),Z7083,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3823,Z7846,Z3823,Z3823⟩⟩,⟨⟨(R u93 Z1088 93),(R Z5449 u86 86),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1845,Z6450,Z1845,Z1845⟩,⟨Z2787,(R Z7408 u80 80),Z2787,Z2787⟩,(R (R Z4198 u15 15) u79 79)⟩⟩,⟨⟨⟨Z265,(R Z4704 u126 126),Z265,Z265⟩,⟨Z1353,Z5720,Z1353,Z1353⟩,⟨(R Z2186 u108 108),Z6694,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3180 u64 64),Z7540,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z522,(R (R Z5062 u15 15) u79 79),Z522,Z522⟩,⟨(R u93 Z1484 93),(R (R Z6028 u64 64) u68 68),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2338 45),(R Z6826 u68 68),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3568,(R Z7696 u64 64),Z3568,Z3568⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5247 u15 15) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6304 u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),(R Z7198 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3873⟩,⟨⟨Z1172,(R Z5480 u86 86),Z1172,Z1172⟩,⟨Z1940,Z6484,Z1940,Z1940⟩,⟨(R u56 Z2846 56),(R Z7429 u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩,(R (R (R Z4246 u15 15) u79 79) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4422,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1203,Z5567,Z1203,Z1203⟩,⟨(R u39 Z1978 39),Z6534,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R Z2972 u60 60),(R Z7457 u80 80),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R (R u72 (R Z400 u68 68) 72) u80 80),(R (R Z4931 u15 15) u79 79),(R (R u72 (R Z400 u68 68) 72) u80 80),(R (R u72 (R Z400 u68 68) 72) u80 80)⟩,⟨Z1390,Z5797,Z1390,Z1390⟩,⟨(R u44 Z2243 44),(R (R Z6764 u68 68) u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R Z3314 u120 120) u126 126),Z7579,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R u44 Z569 44),Z5139,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1505 29),Z6130,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2459 u64 64),(R Z6857 u68 68),(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3642,Z7742,Z3642,Z3642⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z5276 u15 15) u79 79),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1763,Z6370,Z1763,Z1763⟩,⟨(R u113 Z2616 113),(R Z7299 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4078⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4526,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1292 93),Z5618,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 Z2047 56),Z6582,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3032 124),(R Z7486 u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z472,Z4974,Z472,Z472⟩,⟨Z1414,(R Z5968 u68 68),Z1414,Z1414⟩,⟨(R u45 Z2301 45),(R (R Z6787 u68 68) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3359,Z7633,Z3359,Z3359⟩⟩,⟨⟨Z594,(R (R (R Z5210 u15 15) u79 79) u86 86),Z594,Z594⟩,⟨(R u29 Z1568 29),Z6194,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2508 113),Z6951,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3733,Z7803,Z3733,Z3733⟩⟩,⟨⟨(R u20 Z1002 20),(R Z5421 u86 86),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u44 Z1826 44),Z6416,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u56 Z2736 56),Z7345,(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z4152⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4620,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1333,(R Z5670 u126 126),Z1333,Z1333⟩,⟨Z2144,Z6660,Z2144,Z2144⟩,⟨(R u124 Z3096 124),Z7508,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z501,(R Z5019 u126 126),Z501,Z501⟩,⟨(R u124 Z1452 124),(R Z6000 u68 68),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2325 109),(R Z6808 u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3496,(R Z7659 u64 64),Z3496,Z3496⟩⟩,⟨⟨Z696,(R (R Z5230 u15 15) u79 79),Z696,Z696⟩,⟨Z1643,Z6272,Z1643,Z1643⟩,⟨(R u49 Z2527 49),(R Z7173 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3830⟩,⟨⟨Z1108,(R Z5459 u86 86),Z1108,Z1108⟩,⟨(R (R Z1866 u68 68) u108 108),Z6458,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u39 Z2804 39),(R Z7412 u80 80),(R u39 Z2804 39),(R u39 Z2804 39)⟩,(R (R Z4210 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z4904 u15 15) u79 79),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1357,(R Z5741 u126 126),Z1357,Z1357⟩,⟨(R u44 Z2191 44),(R Z6708 u64 64),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3211,Z7544,Z3211,Z3211⟩⟩,⟨⟨Z541,(R (R Z5067 u15 15) u79 79),Z541,Z541⟩,⟨(R u93 Z1488 93),Z6058,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2359 109),(R Z6831 u68 68),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3591,Z7706,Z3591,Z3591⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5252 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1712,(R Z6326 u80 80),Z1712,Z1712⟩,⟨(R u49 Z2576 49),Z7203,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3877⟩,⟨⟨Z1180,(R (R Z5497 u86 86) u126 126),Z1180,Z1180⟩,⟨Z1948,(R Z6492 u64 64),Z1948,Z1948⟩,⟨(R u56 Z2853 56),(R Z7435 u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩,(R Z4314 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4334 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1191,Z5516,Z1191,Z1191⟩,⟨Z1957,Z6502,Z1957,Z1957⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7441 u80 80),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u72 Z288 72),Z4914,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1368,Z5768,Z1368,Z1368⟩,⟨Z2209,(R Z6738 u68 68),Z2209,Z2209⟩,⟨Z3242,Z7558,Z3242,Z3242⟩⟩,⟨⟨Z554,(R Z5093 u86 86),Z554,Z554⟩,⟨(R u93 Z1493 93),Z6086,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),(R Z6840 u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3615,(R Z7722 u64 64),Z3615,Z3615⟩⟩,⟨⟨Z929,(R (R Z5259 u15 15) u79 79),Z929,Z929⟩,⟨Z1749,(R Z6342 u80 80),Z1749,Z1749⟩,⟨(R u49 Z2589 49),Z7227,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4452,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1212 20),Z5580,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u39 Z1996 39),Z6550,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z2988 124),(R Z7464 u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z406,(R Z4953 u86 86),Z406,Z406⟩,⟨Z1396,Z5838,Z1396,Z1396⟩,⟨(R u44 Z2251 44),(R Z6771 u68 68),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3323,(R Z7596 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u44 Z574 44),Z5151,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1510 29),Z6150,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6873 u64 64) u68 68),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3675,(R Z7762 u64 64),Z3675,Z3675⟩⟩,⟨⟨(R u20 Z991 20),(R (R Z5284 u15 15) u79 79),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1800,Z6386,Z1800,Z1800⟩,⟨(R u124 Z2662 124),Z7308,(R u124 Z2662 124),(R u124 Z2662 124)⟩,(R Z4114 u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4561,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1309,(R Z5636 u126 126),Z1309,Z1309⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6598 u64 64),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3042,Z7493,Z3042,Z3042⟩⟩,⟨⟨Z486,Z4984,Z486,Z486⟩,⟨(R u20 Z1421 20),(R Z5978 u68 68),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2314 109),(R (R (R Z6792 u64 64) u68 68) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3417,(R Z7642 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z5216 u15 15) u79 79) u86 86),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1592 93),Z6216,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2513 113),Z6996,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3759,(R Z7816 u64 64),Z3759,Z3759⟩⟩,⟨⟨(R u20 Z1007 20),(R Z5432 u86 86),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u44 Z1832 44),Z6432,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2759,(R Z7391 u64 64),Z2759,Z2759⟩,Z4170⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4668 u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1345,Z5697,Z1345,Z1345⟩,⟨Z2156,(R Z6672 u64 64),Z2156,Z2156⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7516,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z506,Z5028,Z506,Z506⟩,⟨(R u29 Z1470 29),(R Z6014 u68 68),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2331 45),(R Z6815 u68 68),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3534,Z7674,Z3534,Z3534⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z5237 u15 15) u79 79),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1654,Z6286,Z1654,Z1654⟩,⟨(R u113 Z2549 113),(R Z7188 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3854⟩,⟨⟨Z1118,(R Z5468 u86 86),Z1118,Z1118⟩,⟨(R u109 Z1905 109),Z6472,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2835 u120 120),(R Z7420 u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R (R Z4226 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4350 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1196,Z5537,Z1196,Z1196⟩,⟨Z1969,Z6516,Z1969,Z1969⟩,⟨Z2942,(R Z7445 u80 80),Z2942,Z2942⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R (R Z4923 u15 15) u79 79),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1380,Z5774,Z1380,Z1380⟩,⟨Z2233,(R Z6751 u68 68),Z2233,Z2233⟩,⟨Z3260,Z7567,Z3260,Z3260⟩⟩,⟨⟨(R Z561 u79 79),(R (R Z5100 u86 86) u126 126),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1497 93),Z6102,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2394 45),(R (R Z6847 u64 64) u68 68),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3620,(R Z7729 u64 64),Z3620,Z3620⟩⟩,⟨⟨(R Z933 u84 84),(R (R (R Z5266 u15 15) u79 79) u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1753,Z6356,Z1753,Z1753⟩,⟨(R u113 Z2603 113),(R Z7247 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4050⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4490,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u72 Z1235 72),Z5598,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u39 Z2032 39),Z6558,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z3022 u60 60),(R Z7477 u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4959 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1407,(R Z5868 u126 126),Z1407,Z1407⟩,⟨(R u44 Z2260 44),(R (R Z6779 u68 68) u80 80),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3331,(R Z7622 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z579,(R Z5163 u126 126),Z579,Z579⟩,⟨(R (R Z1552 u86 86) u126 126),Z6162,(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u49 Z2492 49),(R (R Z6877 u64 64) u68 68),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3682,Z7782,Z3682,Z3682⟩⟩,⟨⟨(R u20 Z995 20),(R (R Z5297 u15 15) u79 79),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1815,Z6402,Z1815,Z1815⟩,⟨(R u113 Z2708 113),Z7334,(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4130 u86 86)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4596,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1322,Z5646,Z1322,Z1322⟩,⟨(R u109 Z2116 109),Z6610,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3082 124),(R Z7500 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z492,Z4995,Z492,Z492⟩,⟨(R u20 Z1430 20),(R Z5986 u68 68),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2318 109),(R Z6798 u68 68),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3451,Z7648,Z3451,Z3451⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5222 u15 15) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1627,Z6226,Z1627,Z1627⟩,⟨(R u113 Z2517 113),Z7029,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3765,(R Z7839 u64 64),Z3765,Z3765⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5441 u86 86) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1836 44),Z6440,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R (R Z2784 u86 86) u120 120) u126 126),(R Z7405 u80 80),(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R (R Z2784 u86 86) u120 120) u126 126)⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4688 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1349,Z5712,Z1349,Z1349⟩,⟨(R Z2183 u108 108),Z6682,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7530 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z510,(R (R Z5059 u15 15) u79 79),Z510,Z510⟩,⟨(R u29 Z1475 29),(R Z6022 u68 68),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2335 45),(R Z6820 u68 68),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3542,(R Z7681 u64 64),Z3542,Z3542⟩⟩,⟨⟨Z793,(R (R Z5242 u15 15) u79 79),Z793,Z793⟩,⟨(R Z1658 u80 80),(R Z6298 u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2553 113),(R Z7194 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3861⟩,⟨⟨Z1160,(R Z5475 u86 86),Z1160,Z1160⟩,⟨Z1924,Z6478,Z1924,Z1924⟩,⟨(R u56 Z2841 56),(R Z7425 u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩,(R (R Z4232 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4366 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1200,Z5554,Z1200,Z1200⟩,⟨Z1974,(R Z6530 u64 64),Z1974,Z1974⟩,⟨(R Z2967 u60 60),(R (R Z7452 u64 64) u80 80),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u72 Z382 72),(R (R Z4927 u15 15) u79 79),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1385,Z5782,Z1385,Z1385⟩,⟨(R Z2238 u108 108),(R Z6759 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3297 124),Z7575,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z566,Z5122,Z566,Z566⟩,⟨(R u29 Z1502 29),Z6118,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2420 109),(R Z6852 u68 68),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3637,Z7736,Z3637,Z3637⟩⟩,⟨⟨Z979,(R (R Z5271 u15 15) u79 79),Z979,Z979⟩,⟨Z1760,Z6364,Z1760,Z1760⟩,⟨(R u113 Z2613 113),(R Z7289 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R Z4064 u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4512,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1281 93),(R Z5606 u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6572,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u124 Z3028 124),(R (R Z7482 u64 64) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z459,Z4968,Z459,Z459⟩,⟨Z1411,(R Z5962 u68 68),Z1411,Z1411⟩,⟨(R (R u44 Z2268 44) u60 60),(R (R Z6783 u68 68) u80 80),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3351,(R Z7626 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u44 Z583 44),Z5186,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u29 Z1557 29),Z6182,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2505 49),(R Z6941 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3729,Z7789,Z3729,Z3729⟩⟩,⟨⟨(R u20 Z999 20),(R (R (R Z5305 u15 15) u79 79) u126 126),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1821,Z6410,Z1821,Z1821⟩,⟨(R u113 Z2720 113),Z7341,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4144⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4614 u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1329,Z5665,Z1329,Z1329⟩,⟨Z2136,Z6654,Z2136,Z2136⟩,⟨(R u124 Z3089 124),Z7504,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z498,Z5007,Z498,Z498⟩,⟨(R u124 Z1446 124),(R Z5994 u68 68),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2322 109),(R (R Z6805 u64 64) u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3456,Z7655,Z3456,Z3456⟩⟩,⟨⟨Z692,(R (R Z5226 u15 15) u79 79),Z692,Z692⟩,⟨(R Z1631 u64 64),Z6254,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2522,Z7087,Z2522,Z2522⟩,⟨Z3826,(R Z7847 u64 64),Z3826,Z3826⟩⟩,⟨⟨(R Z1091 u86 86),(R Z5454 u86 86),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1847,Z6452,Z1847,Z1847⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z7409 u80 80),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩,(R (R Z4202 u15 15) u79 79)⟩⟩,⟨⟨⟨Z266,Z4708,Z266,Z266⟩,⟨Z1354,(R Z5723 u126 126),Z1354,Z1354⟩,⟨Z2187,Z6696,Z2187,Z2187⟩,⟨(R Z3181 u64 64),Z7541,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z534 u15 15),(R (R Z5063 u15 15) u79 79),(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u93 Z1485 93),Z6046,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2339 45),(R (R Z6828 u64 64) u68 68),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3575,Z7700,Z3575,Z3575⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5248 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6308 u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),(R Z7199 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3874⟩,⟨⟨Z1175,(R Z5488 u86 86),Z1175,Z1175⟩,⟨Z1943,Z6486,Z1943,Z1943⟩,⟨(R u56 Z2847 56),(R Z7430 u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩,(R (R (R Z4248 u15 15) u79 79) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4426,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u56 Z1205 56),(R Z5570 u126 126),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u39 Z1982 39),Z6536,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u124 Z2975 124),(R Z7459 u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R Z4932 u15 15) u79 79),(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨Z1391,(R Z5800 u126 126),Z1391,Z1391⟩,⟨(R u44 Z2244 44),(R Z6765 u68 68),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3317,Z7580,Z3317,Z3317⟩⟩,⟨⟨Z570,Z5141,Z570,Z570⟩,⟨(R u29 Z1506 29),Z6132,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2469,(R Z6858 u68 68),Z2469,Z2469⟩,⟨Z3644,Z7754,Z3644,Z3644⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z5278 u15 15) u79 79),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1765,Z6372,Z1765,Z1765⟩,⟨(R u113 Z2617 113),(R Z7301 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4084⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4528,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1293 93),Z5619,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2067,Z6584,Z2067,Z2067⟩,⟨(R u124 Z3033 124),(R (R Z7487 u64 64) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z475,(R Z4977 u126 126),Z475,Z475⟩,⟨(R u20 Z1415 20),(R (R Z5970 u68 68) u80 80),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2303 45),(R (R Z6788 u68 68) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3373,Z7634,Z3373,Z3373⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R (R Z5211 u15 15) u79 79) u86 86),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u93 Z1580 93),Z6198,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2509 113),Z6953,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3735,Z7804,Z3735,Z3735⟩⟩,⟨⟨(R u20 Z1003 20),(R Z5422 u86 86),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u44 Z1827 44),Z6420,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u56 Z2748 56),Z7348,(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z4156⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4649,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1335,Z5671,Z1335,Z1335⟩,⟨(R u44 Z2148 44),Z6662,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7509,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z502,Z5020,Z502,Z502⟩,⟨(R u124 Z1455 124),(R Z6006 u68 68),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2326 109),(R Z6809 u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3527,Z7661,Z3527,Z3527⟩⟩,⟨⟨Z714,(R (R (R Z5233 u15 15) u79 79) u126 126),Z714,Z714⟩,⟨Z1645,Z6274,Z1645,Z1645⟩,⟨(R u49 Z2528 49),Z7176,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3847⟩,⟨⟨Z1111,(R (R Z5462 u86 86) u126 126),Z1111,Z1111⟩,⟨(R (R Z1868 u68 68) u108 108),Z6460,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u39 Z2807 39),(R Z7414 u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩,(R (R Z4212 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u72 Z275 72),(R Z4906 u86 86),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1358,(R Z5745 u126 126),Z1358,Z1358⟩,⟨(R u44 Z2192 44),(R Z6710 u64 64),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R Z3232 u64 64),(R Z7545 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z542,(R (R Z5068 u15 15) u79 79),Z542,Z542⟩,⟨(R u93 Z1489 93),Z6062,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2360 109),(R Z6833 u68 68),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3594,Z7707,Z3594,Z3594⟩⟩,⟨⟨Z883,(R (R Z5253 u15 15) u79 79),Z883,Z883⟩,⟨Z1723,(R Z6328 u80 80),Z1723,Z1723⟩,⟨(R u49 Z2577 49),Z7207,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3878⟩,⟨⟨Z1181,(R Z5498 u86 86),Z1181,Z1181⟩,⟨Z1950,Z6494,Z1950,Z1950⟩,⟨(R u56 Z2856 56),(R Z7436 u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩,(R Z4318 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4336 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1193,(R Z5519 u126 126),Z1193,Z1193⟩,⟨Z1962,Z6510,Z1962,Z1962⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7442 u80 80),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z291,(R Z4919 u126 126),Z291,Z291⟩,⟨Z1369,Z5769,Z1369,Z1369⟩,⟨Z2229,(R Z6748 u68 68),Z2229,Z2229⟩,⟨Z3245,Z7559,Z3245,Z3245⟩⟩,⟨⟨Z558,(R Z5095 u86 86),Z558,Z558⟩,⟨(R u93 Z1494 93),Z6088,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6842 u68 68),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3617,Z7723,Z3617,Z3617⟩⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R (R Z5261 u15 15) u79 79),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1750,(R Z6344 u80 80),Z1750,Z1750⟩,⟨(R u49 Z2590 49),Z7233,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4462 u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u56 (R u20 Z1214 20) 56),(R Z5586 u126 126),(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨(R u39 Z1998 39),Z6552,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R Z2997 u126 126),(R Z7466 u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4955 u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1400,(R Z5841 u126 126),Z1400,Z1400⟩,⟨(R u44 Z2253 44),(R Z6774 u68 68),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3324,Z7606,Z3324,Z3324⟩⟩,⟨⟨(R u44 Z575 44),(R Z5155 u126 126),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1527 93),Z6154,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2485 u80 80),(R Z6874 u68 68),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3677,(R Z7765 u64 64),Z3677,Z3677⟩⟩,⟨⟨(R u20 Z992 20),(R (R Z5292 u15 15) u79 79),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1812 u103 103),Z6394,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u124 Z2668 124),Z7309,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z4118⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4564,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1311,Z5637,Z1311,Z1311⟩,⟨(R u45 Z2084 45),(R Z6600 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3044,Z7495,Z3044,Z3044⟩⟩,⟨⟨Z488,Z4986,Z488,Z488⟩,⟨(R u20 Z1424 20),(R Z5980 u68 68),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2315 109),(R Z6793 u68 68),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3422,Z7643,Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z5217 u15 15) u79 79) u86 86),(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1594 93),Z6218,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2514 113),Z7022,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3762,Z7833,Z3762,Z3762⟩⟩,⟨⟨(R u20 Z1008 20),(R Z5434 u86 86),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u44 Z1833 44),Z6434,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7398 u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4670,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1346,(R Z5700 u126 126),Z1346,Z1346⟩,⟨Z2171,Z6676,Z2171,Z2171⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7517,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z507,Z5037,Z507,Z507⟩,⟨(R u29 Z1471 29),(R Z6016 u68 68),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2332 45),(R (R Z6817 u64 64) u68 68),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3536,(R Z7677 u64 64),Z3536,Z3536⟩⟩,⟨⟨Z722,(R (R Z5238 u15 15) u79 79),Z722,Z722⟩,⟨(R Z1655 u80 80),(R Z6292 u64 64),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2550 113),(R Z7189 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3855⟩,⟨⟨Z1119,(R (R Z5471 u86 86) u126 126),Z1119,Z1119⟩,⟨(R u109 Z1906 109),Z6473,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7421 u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,(R (R Z4228 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4352 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1197,Z5545,Z1197,Z1197⟩,⟨Z1971,Z6518,Z1971,Z1971⟩,⟨Z2946,(R Z7447 u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4924 u15 15) u79 79),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1382,(R Z5777 u126 126),Z1382,Z1382⟩,⟨Z2235,(R Z6752 u68 68),Z2235,Z2235⟩,⟨Z3261,Z7568,Z3261,Z3261⟩⟩,⟨⟨(R Z563 u79 79),Z5110,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1499 93),Z6106,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6848 u68 68),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3632,(R Z7731 u64 64),Z3632,Z3632⟩⟩,⟨⟨(R Z934 u86 86),(R (R Z5267 u15 15) u79 79),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1754,Z6358,Z1754,Z1754⟩,⟨(R u113 Z2604 113),Z7260,(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R (R Z4054 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4492,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1249 u84 84) u86 86) u120 120),Z5601,(R (R (R Z1249 u84 84) u86 86) u120 120),(R (R (R Z1249 u84 84) u86 86) u120 120)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6562,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R Z3023 u60 60),(R Z7479 u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4960 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1408,(R Z5954 u68 68),Z1408,Z1408⟩,⟨(R (R u44 Z2265 44) u60 60),(R (R Z6780 u68 68) u80 80),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3335,Z7623,Z3335,Z3335⟩⟩,⟨⟨(R u44 Z580 44),Z5172,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1553,(R Z6166 u64 64),Z1553,Z1553⟩,⟨(R u49 Z2494 49),(R (R Z6880 u64 64) u68 68),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3686,Z7783,Z3686,Z3686⟩⟩,⟨⟨(R u20 Z996 20),(R (R Z5298 u15 15) u79 79),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1817 u103 103),Z6404,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2713 113),Z7335,(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4132 u86 86)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4600,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1323,Z5653,Z1323,Z1323⟩,⟨(R u109 Z2121 109),Z6612,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3083 124),Z7501,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z495,Z4996,Z495,Z495⟩,⟨Z1440,(R Z5988 u68 68),Z1440,Z1440⟩,⟨(R u109 Z2319 109),(R Z6800 u68 68),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3452,(R Z7651 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5223 u15 15) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1628 u64 64),(R Z6230 u64 64),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2518 113),(R Z7030 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3767,Z7844,Z3767,Z3767⟩⟩,⟨⟨(R u93 Z1082 93),(R Z5444 u86 86),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1837,(R Z6446 u64 64),Z1837,Z1837⟩,⟨(R (R Z2785 u86 86) u126 126),(R Z7406 u80 80),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩,(R (R (R Z4194 u15 15) u79 79) u86 86)⟩⟩,⟨⟨⟨Z244,Z4692,Z244,Z244⟩,⟨Z1350,(R Z5715 u126 126),Z1350,Z1350⟩,⟨(R Z2184 u108 108),Z6684,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7531,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z511,(R (R Z5060 u15 15) u79 79),Z511,Z511⟩,⟨(R u29 Z1477 29),(R Z6024 u68 68),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2336 45),(R Z6823 u68 68),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3564,(R Z7684 u64 64),Z3564,Z3564⟩⟩,⟨⟨Z796,(R (R (R Z5245 u15 15) u79 79) u126 126),Z796,Z796⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6300 u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),(R Z7196 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3866⟩,⟨⟨Z1167,(R Z5476 u86 86),Z1167,Z1167⟩,⟨Z1936,Z6480,Z1936,Z1936⟩,⟨(R u56 Z2843 56),(R Z7426 u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩,(R (R Z4234 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4368 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1201,(R Z5557 u126 126),Z1201,Z1201⟩,⟨Z1975,(R Z6531 u64 64),Z1975,Z1975⟩,⟨(R Z2969 u60 60),(R Z7455 u80 80),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u72 Z389 72),(R (R Z4928 u15 15) u79 79),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1388,(R Z5788 u126 126),Z1388,Z1388⟩,⟨(R Z2239 u108 108),(R Z6761 u68 68),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3300,(R Z7577 u64 64),Z3300,Z3300⟩⟩,⟨⟨Z567,Z5128,Z567,Z567⟩,⟨(R u29 Z1503 29),Z6122,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2435,(R Z6853 u68 68),Z2435,Z2435⟩,⟨Z3639,Z7737,Z3639,Z3639⟩⟩,⟨⟨Z980,(R (R Z5272 u15 15) u79 79),Z980,Z980⟩,⟨Z1761,Z6366,Z1761,Z1761⟩,⟨(R u113 Z2614 113),(R Z7295 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4070⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4514,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1286 93),Z5608,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 Z2042 56),Z6578,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z3029 124),(R Z7484 u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z466,Z4969,Z466,Z466⟩,⟨Z1412,(R Z5964 u68 68),Z1412,Z1412⟩,⟨(R u45 Z2297 45),(R (R Z6784 u68 68) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3352,(R Z7629 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u44 Z584 44),(R (R (R Z5208 u15 15) u79 79) u86 86),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u29 Z1564 29),Z6186,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2506 113),(R Z6944 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3730,(R Z7790 u64 64),Z3730,Z3730⟩⟩,⟨⟨(R u20 Z1000 20),(R (R Z5306 u15 15) u79 79),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1822,Z6412,Z1822,Z1822⟩,⟨Z2731,(R Z7342 u64 64),Z2731,Z2731⟩,Z4146⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4616 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1330,Z5666,Z1330,Z1330⟩,⟨(R u44 Z2138 44),Z6656,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u124 Z3091 124),Z7506,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z499,Z5014,Z499,Z499⟩,⟨(R u124 Z1449 124),(R Z5996 u68 68),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2323 109),(R Z6806 u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3458,Z7656,Z3458,Z3458⟩⟩,⟨⟨Z694,(R (R Z5228 u15 15) u79 79),Z694,Z694⟩,⟨(R Z1632 u64 64),Z6258,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u49 Z2525 49),(R Z7127 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3827,(R Z7848 u64 64),Z3827,Z3827⟩⟩,⟨⟨Z1101,(R Z5455 u86 86),Z1101,Z1101⟩,⟨Z1850,Z6454,Z1850,Z1850⟩,⟨(R u56 Z2796 56),(R (R Z7410 u64 64) u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩,(R (R Z4206 u15 15) u79 79)⟩⟩,⟨⟨⟨Z267,(R Z4730 u126 126),Z267,Z267⟩,⟨Z1355,Z5733,Z1355,Z1355⟩,⟨(R Z2188 u108 108),(R Z6700 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3182 u64 64),Z7542,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z536,(R (R Z5064 u15 15) u79 79),Z536,Z536⟩,⟨(R u93 Z1486 93),Z6050,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2356 109),(R Z6829 u68 68),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3577,Z7703,Z3577,Z3577⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5249 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6310 u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),(R Z7200 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3875⟩,⟨⟨Z1177,(R Z5489 u86 86),Z1177,Z1177⟩,⟨Z1945,Z6488,Z1945,Z1945⟩,⟨(R u56 Z2850 56),(R Z7432 u80 80),(R u56 Z2850 56),(R u56 Z2850 56)⟩,(R (R Z4250 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4442,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z1206 20),Z5571,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u39 Z1983 39),Z6540,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u124 Z2976 124),(R (R Z7460 u64 64) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u72 (R Z402 u68 68) 72),(R (R (R Z4935 u15 15) u79 79) u126 126),(R u72 (R Z402 u68 68) 72),(R u72 (R Z402 u68 68) 72)⟩,⟨Z1393,(R Z5805 u126 126),Z1393,Z1393⟩,⟨(R u44 Z2246 44),(R Z6767 u68 68),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3318,Z7582,Z3318,Z3318⟩⟩,⟨⟨Z571,Z5143,Z571,Z571⟩,⟨(R u29 Z1507 29),Z6134,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2475,(R (R Z6862 u64 64) u68 68),Z2475,Z2475⟩,⟨Z3645,Z7755,Z3645,Z3645⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z5279 u15 15) u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u39 Z1770 39),Z6378,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2626,(R Z7302 u80 80),Z2626,Z2626⟩,Z4086⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4536,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1299 93),Z5620,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u72 Z2069 72),Z6586,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u124 Z3034 124),(R (R Z7488 u64 64) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z478,Z4978,Z478,Z478⟩,⟨Z1416,(R (R Z5972 u68 68) u80 80),Z1416,Z1416⟩,⟨(R u45 Z2305 45),(R (R Z6789 u68 68) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3375,Z7637,Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z5212 u15 15) u79 79) u86 86),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1581 93),Z6210,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2510 113),Z6954,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3739,Z7808,Z3739,Z3739⟩⟩,⟨⟨(R u20 Z1004 20),(R Z5426 u86 86),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1828,Z6426,Z1828,Z1828⟩,⟨(R u56 Z2749 56),Z7351,(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z4162⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4652,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1341,Z5675,Z1341,Z1341⟩,⟨(R u44 Z2150 44),Z6664,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7510,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z503,Z5022,Z503,Z503⟩,⟨(R u124 Z1458 124),(R Z6008 u68 68),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2328 109),(R Z6810 u68 68),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3528,Z7662,Z3528,Z3528⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z5234 u15 15) u79 79),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1647,Z6276,Z1647,Z1647⟩,⟨(R u49 Z2530 49),Z7177,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3848⟩,⟨⟨Z1114,(R Z5464 u86 86),Z1114,Z1114⟩,⟨(R (R Z1869 u68 68) u108 108),Z6462,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2828,(R Z7417 u80 80),Z2828,Z2828⟩,(R (R Z4216 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u72 Z277 72),Z4907,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1359,Z5754,Z1359,Z1359⟩,⟨(R u44 Z2197 44),(R Z6712 u64 64),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3233 u64 64),Z7552,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z546,(R (R (R Z5071 u15 15) u79 79) u126 126),Z546,Z546⟩,⟨(R u93 Z1490 93),Z6072,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2362 109),(R Z6834 u68 68),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3596,Z7708,Z3596,Z3596⟩⟩,⟨⟨(R u20 Z894 20),(R (R (R Z5256 u15 15) u79 79) u126 126),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1734,(R Z6330 u80 80),Z1734,Z1734⟩,⟨(R u49 Z2578 49),Z7212,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3879⟩,⟨⟨Z1182,(R (R Z5501 u86 86) u126 126),Z1182,Z1182⟩,⟨Z1951,Z6496,Z1951,Z1951⟩,⟨(R u56 Z2859 56),(R Z7438 u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩,(R Z4320 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27916 ok27916)
