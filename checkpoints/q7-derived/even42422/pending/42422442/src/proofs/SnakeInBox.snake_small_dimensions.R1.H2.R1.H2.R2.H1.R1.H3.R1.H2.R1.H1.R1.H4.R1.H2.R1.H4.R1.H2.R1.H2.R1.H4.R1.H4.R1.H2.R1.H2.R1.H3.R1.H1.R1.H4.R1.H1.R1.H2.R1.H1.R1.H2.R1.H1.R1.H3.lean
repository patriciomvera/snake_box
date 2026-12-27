import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s35459 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 13086916648) (lf 1098979474081218580) (lf 77978150488493595035746308)) (node (lf 62126769446953) (lf 963880277192015912) (lf 62126769446953) (lf 62126769446953)) (node (lf 12544200348022960848916) (lf 9371864829330008408128) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2023543) (lf 2056240) (lf 2023543) (lf 2023543))) (node (node (lf 13490004103) (lf 1144009973803499566) (lf 1044917583902015510) (lf 13490004103)) (node (lf 136901614297269) (lf 8855301941074556616748) (lf 136901614297269) (lf 136901614297269)) (node (lf 8389369933) (lf 1080987063388209236) (lf 8389369933) (lf 8389369933)) (node (lf 2089087) (lf 130856380489838) (lf 2089087) (lf 2089087))) (node (node (lf 118209782145159) (lf 1135012667535679552) (lf 11140726822) (lf 118209782145159)) (node (lf 17114341567) (lf 9298059828740921819182) (lf 17114341567) (lf 17114341567)) (node (lf 7986798631) (lf 698140415009931276) (lf 7986798631) (lf 7986798631)) (node (lf 3506479) (lf 882780299124572168) (lf 3506479) (lf 3506479))) (node (node (lf 22542605918217) (lf 1117015865977405536) (lf 108864805060676) (lf 22542605918217)) (node (lf 110514274869385) (lf 9150548929844295155764) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 882790749182656534) (lf 1957999) (lf 1957999)) (node (lf 3473755) (lf 9076536752677232869390) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1089541) (lf 819749701120606252) (lf 9932767252) (lf 1089541)) (node (lf 1482805) (lf 138546787287080) (lf 1482805) (lf 1482805)) (node (lf 122610110881991) (lf 9298239982621621616704) (lf 122610110881991) (lf 122610110881991)) (node (lf 136905775308983) (lf 2056376) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 13758472325) (lf 1008905283517022260) (lf 8560036937906308562980) (lf 13758472325)) (node (lf 11585104751533025017898) (lf 1080958476085788716) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15101321433) (lf 9298276023513268551766) (lf 15101321433) (lf 15101321433)) (node (lf 3318163) (lf 1130538762373087342) (lf 3318163) (lf 3318163))) (node (node (lf 156136825651220) (lf 1135017070347386952) (lf 107757508788272) (lf 156136825651220)) (node (lf 581699) (lf 8855401021365870575662) (lf 581699) (lf 581699)) (node (lf 62129453998121) (lf 1071941932861472780) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359035) (lf 134149546344456) (lf 3359035) (lf 3359035))) (node (node (lf 8633859947400709554314) (lf 1144052856904466556) (lf 13288210502) (lf 8633859947400709554314)) (node (lf 15772262603) (lf 8855301946572114755638) (lf 15772262603) (lf 15772262603)) (node (lf 9372026984762366017710) (lf 882795697320525860) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3211625) (lf 1044936278150021134) (lf 3211625) (lf 3211625)))) (node (node (node (lf 11074117765) (lf 1080958479508570156) (lf 828753600967917590) (lf 11074117765)) (node (lf 9002857885867424759972) (lf 6641611587432091074604) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159866687688) (lf 8265105225299742343240) (lf 123159866687688) (lf 123159866687688)) (node (lf 1693419988264583272) (lf 13154345028) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 9530605704) (lf 100061195821110) (lf 972886382169604132) (lf 9530605704)) (node (lf 9224227824150015983770) (lf 7379508373079091216430) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925315) (lf 1130481580922486792) (lf 1925315) (lf 1925315)) (node (lf 3375385) (lf 7305577260705321746440) (lf 3375385) (lf 3375385))) (node (node (lf 1351843) (lf 1144026466477916236) (lf 15570108464) (lf 1351843)) (node (lf 1026932878649893058) (lf 7896026217641687826484) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1117024664621465828) (lf 137998239399950) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3293509) (lf 891813890684928012) (lf 3293509) (lf 3293509))) (node (node (lf 26941189349415) (lf 963865983540641832) (lf 15972810832) (lf 26941189349415)) (node (lf 990904631520952460) (lf 1008906378532257846) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7986913395) (lf 891803996086911014) (lf 7986913395) (lf 7986913395)) (node (lf 3539321) (lf 828744804740546580) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4765048839) (lf 900815593925050414) (lf 891813891356016662) (lf 4765048839)) (node (lf 135802505339063) (lf 8855247897879028072492) (lf 135802505339063) (lf 135802505339063)) (node (lf 2056415) (lf 8265105227498765598796) (lf 2056415) (lf 2056415)) (node (lf 1121531562716496056) (lf 16845946950) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 5704687637) (lf 900827140743299136) (lf 11140464678) (lf 5704687637)) (node (lf 16980091061) (lf 9150404811357684154414) (lf 16980091061) (lf 16980091061)) (node (lf 15638241445) (lf 137997836746760) (lf 15638241445) (lf 15638241445)) (node (lf 3522847) (lf 972868788104249352) (lf 3522847) (lf 3522847))) (node (node (lf 8412526040113556504708) (lf 139646433132611) (lf 127555697705040) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 8855337974269622157364) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980517093) (lf 882790749048438804) (lf 16980517093) (lf 16980517093)) (node (lf 3211601) (lf 6051207674188580175886) (lf 3211601) (lf 3211601))) (node (node (lf 131403384938639) (lf 963870381587218472) (lf 131403384938639) (lf 131403384938639)) (node (lf 7584096337) (lf 9298276005921082507318) (lf 7584096337) (lf 7584096337)) (node (lf 68727329169461) (lf 12349300784) (lf 68727329169461) (lf 68727329169461)) (node (lf 100066497421366) (lf 972868788909555732) (lf 100066497421366) (lf 100066497421366))))) (node (node (node (node (lf 1335429) (lf 123156241842216) (lf 972885281584218132) (lf 1335429)) (node (lf 11216124835161333678124) (lf 1135017065582231592) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12544308438262509764628) (lf 1116998268757901376) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 66528440148023) (lf 138001998348358) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 13624254603) (lf 864790095440904244) (lf 1071975468637208598) (lf 13624254603)) (node (lf 1116998273120780468) (lf 7527172396562072010796) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16980386013) (lf 1117024657037197396) (lf 16980386013) (lf 16980386013)) (node (lf 140204310388927) (lf 138005219836022) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 963870385950048390) (lf 1144021520621748288) (lf 14496874534) (lf 963870385950048390)) (node (lf 1581121) (lf 8265060175009817395246) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 85221546786828) (lf 15638257863) (lf 15638257863)) (node (lf 3309873) (lf 107761266884616) (lf 3309873) (lf 3309873))) (node (node (lf 57727112241161) (lf 1144037461594194016) (lf 1098986069003206724) (lf 57727112241161)) (node (lf 128107668906181) (lf 9150593965840568942644) (lf 128107668906181) (lf 128107668906181)) (node (lf 8523735147) (lf 1044920335768289302) (lf 8523735147) (lf 8523735147)) (node (lf 3375457) (lf 972868788506902542) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630585349) (lf 900827139401121836) (lf 9003056024455457079316) (lf 4630585349)) (node (lf 11363716799950764785700) (lf 1117010363385823272) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 122609976533143) (lf 9372081002112122585152) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310323383) (lf 138001863278660) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1171471) (lf 1080971125033140276) (lf 118758262046756) (lf 1171471)) (node (lf 1548443) (lf 9150548925446248644652) (lf 1548443) (lf 1548443)) (node (lf 843843) (lf 9298240000213807661152) (lf 843843) (lf 843843)) (node (lf 3482023) (lf 16375832692) (lf 3482023) (lf 3482023))) (node (node (lf 157234323701774) (lf 112155823800387) (lf 108857020432432) (lf 157234323701774)) (node (lf 1630403) (lf 8855446057362144362542) (lf 1630403) (lf 1630403)) (node (lf 108807456308923179341512744) (lf 1107970729880502284) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522875) (lf 5534689831825006821388) (lf 3522875) (lf 3522875))) (node (node (lf 26941055082509) (lf 918828887084204072) (lf 14497136710) (lf 26941055082509)) (node (lf 1679437) (lf 900819986669961270) (lf 1679437) (lf 1679437)) (node (lf 1144045712696983726) (lf 1044925283906158628) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3457387) (lf 972886380693209102) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221798021) (lf 1135014320024813612) (lf 8781397859094644441110) (lf 13221798021)) (node (lf 9002857885867424645268) (lf 7895990184446622285868) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136354476007624) (lf 9298167929425630068808) (lf 136354476007624) (lf 136354476007624)) (node (lf 136905775554777) (lf 118760544624710) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10134659219) (lf 1008906378532012067) (lf 1044953871812460580) (lf 10134659219)) (node (lf 532541) (lf 8264952088618760306734) (lf 532541) (lf 532541)) (node (lf 1597603) (lf 1130493675550572552) (lf 1597603) (lf 1597603)) (node (lf 3522841) (lf 6124994647185017716744) (lf 3522841) (lf 3522841))) (node (node (lf 1351717) (lf 117660831105108) (lf 107764488208452) (lf 1351717)) (node (lf 1026932878448541828) (lf 9371765743541136310324) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1117024664621449416) (lf 1130534357884059662) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3293511) (lf 118756651696140) (lf 3293511) (lf 3293511))) (node (node (lf 61026184060967) (lf 1135002771930857512) (lf 1108013066178445416) (lf 61026184060967)) (node (lf 7449747471) (lf 8265105215404137693238) (lf 7449747471) (lf 7449747471)) (node (lf 16577896691) (lf 118758397141030) (lf 16577896691) (lf 16577896691)) (node (lf 3391869) (lf 972859992816402452) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13355786375) (lf 95663149309998) (lf 1107986673470193686) (lf 13355786375)) (node (lf 100617327796375) (lf 7527091331768779194412) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728667) (lf 9150593979034708475980) (lf 1728667) (lf 1728667)) (node (lf 1040507) (lf 138004279394384) (lf 1040507) (lf 1040507))) (node (node (lf 98966046916740) (lf 105558753960000) (lf 1044936279760633894) (lf 98966046916740)) (node (lf 4362592311) (lf 864786791604420654) (lf 4362592311) (lf 4362592311)) (node (lf 16443547845) (lf 1130531058946473992) (lf 16443547845) (lf 16443547845)) (node (lf 3309861) (lf 74772159791112) (lf 3309861) (lf 3309861))) (node (node (lf 88859811084653856798556166) (lf 1080981571400237142) (lf 134154915610740) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 7896125296833490157620) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980517037) (lf 118757658886164) (lf 16980517037) (lf 16980517037)) (node (lf 3375445) (lf 972859992413749262) (lf 3375445) (lf 3375445))) (node (node (lf 1071961176664260750) (lf 1144014369366392872) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12396716473473078755400) (lf 7896107289032050409536) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 136905641320629) (lf 108862053597232) (lf 136905641320629) (lf 136905641320629)) (node (lf 98966985670696) (lf 891794094777827348) (lf 98966985670696) (lf 98966985670696))))) (node (node (node (node (lf 1335431) (lf 136350381572136) (lf 972886381095862292) (lf 1335431)) (node (lf 92487031301390908245950482) (lf 1008918473160097832) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426780905495) (lf 8855401031261475225664) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204444672243) (lf 16846094520) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 3020005387) (lf 918833290969448500) (lf 127553416003606) (lf 3020005387)) (node (lf 516157) (lf 8855337969871575646252) (lf 516157) (lf 516157)) (node (lf 17114587351) (lf 1144052852273938516) (lf 17114587351) (lf 17114587351)) (node (lf 1148555359906676926) (lf 1130534363923857512) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 153933104447496) (lf 109956800512067) (lf 108863999754288) (lf 153933104447496)) (node (lf 1441187619047702576) (lf 9371864819434403758126) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040911015) (lf 882790748511567884) (lf 16040911015) (lf 16040911015)) (node (lf 3391797) (lf 108860778528776) (lf 3391797) (lf 3391797))) (node (node (lf 57727649128457) (lf 1117024662070427760) (lf 14497120324) (lf 57727649128457)) (node (lf 1044953874296258756) (lf 9372026952319524274228) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 140203907735787) (lf 10067337238) (lf 140203907735787) (lf 140203907735787)) (node (lf 3490145) (lf 78070694674446) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483200005) (lf 94563637682220) (lf 6125057705276382412822) (lf 2483200005)) (node (lf 134702591025331) (lf 1117015860944044072) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798002144061571222) (lf 8855355999663247949896) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9372063017957968232630) (lf 1130531062973005892) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 385039) (lf 1135014320561684532) (lf 891813892295540772) (lf 385039)) (node (lf 1564827) (lf 9150593961442522431532) (lf 1564827) (lf 1564827)) (node (lf 1990885) (lf 9372081019704308629600) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 6124958618387998687240) (lf 3178761) (lf 3178761))) (node (node (lf 157234323701774) (lf 1008918479804039244) (lf 14496170032) (lf 157234323701774)) (node (lf 46734412161093) (lf 9150666020136072118318) (lf 46734412161093) (lf 46734412161093)) (node (lf 136905372803303) (lf 738675560569667598) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440961) (lf 7231790286609372577804) (lf 3440961) (lf 3440961))) (node (node (lf 95119232770189) (lf 1135001672419213352) (lf 130856380121168) (lf 95119232770189)) (node (lf 100344237589254090412032012) (lf 9371846809433940754486) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856716849) (lf 11007123492) (lf 62129856716849) (lf 62129856716849)) (node (lf 3195253) (lf 1071975468100337678) (lf 3195253) (lf 3195253)))) (node (node (node (lf 1543577607) (lf 810743601377476654) (lf 891795194289455126) (lf 1543577607)) (node (lf 11437512784544503578646) (lf 9297942734051098345516) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558312547454173258) (lf 9372062992111659581512) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 136905775325369) (lf 1071965573368102982) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7748434236364146507923) (lf 1116992774085738550) (lf 14496858148) (lf 7748434236364146507923)) (node (lf 8389107765) (lf 9371756733043346669614) (lf 8389107765) (lf 8389107765)) (node (lf 7047258181) (lf 137997836484616) (lf 7047258181) (lf 7047258181)) (node (lf 3473693) (lf 7305649318299359805448) (lf 3473693) (lf 3473693))) (node (node (lf 88255274414891845003001860) (lf 131948912214083) (lf 1107993272821661764) (lf 88255274414891845003001860)) (node (lf 127008023060679) (lf 8265006135112823734324) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925291) (lf 698140415546802196) (lf 1925291) (lf 1925291)) (node (lf 3457353) (lf 130851279847436) (lf 3457353) (lf 3457353))) (node (node (lf 34637770711055) (lf 98961684070440) (lf 16510550134) (lf 34637770711055)) (node (lf 1504262754050588742) (lf 9371909859828724056118) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 16577880243) (lf 1071947981182058534) (lf 16577880243) (lf 16577880243)) (node (lf 3539325) (lf 738671705970737172) (lf 3539325) (lf 3539325)))) (node (node (node (lf 11208417415) (lf 1008901984982138926) (lf 972885281718435862) (lf 11208417415)) (node (lf 135801968320663) (lf 8855256905078282829868) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 9298239989218691383372) (lf 1810525) (lf 1810525)) (node (lf 2089211) (lf 138005084799056) (lf 2089211) (lf 2089211))) (node (node (lf 188435) (lf 1008911880586788928) (lf 8560172046994641551398) (lf 188435)) (node (lf 4228309039) (lf 9150449847353957941294) (lf 4228309039) (lf 4228309039)) (node (lf 7449944167) (lf 1130538755527983112) (lf 7449944167) (lf 7449944167)) (node (lf 3227943) (lf 882806691161735176) (lf 3227943) (lf 3227943))) (node (node (lf 127005875364007) (lf 1135024762163740739) (lf 15570763880) (lf 127005875364007)) (node (lf 57729796874309) (lf 963869282075836468) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369609389) (lf 1098963531162615828) (lf 15369609389) (lf 15369609389)) (node (lf 3359063) (lf 738668407435853838) (lf 3359063) (lf 3359063))) (node (node (lf 35737416622125) (lf 963875879145439272) (lf 35737416622125) (lf 35737416622125)) (node (lf 16309215443) (lf 9298059838636526469184) (lf 16309215443) (lf 16309215443)) (node (lf 136905641205941) (lf 16846094384) (lf 136905641205941) (lf 136905641205941)) (node (lf 105564055535656) (lf 1071938082557001748) (lf 105564055535656) (lf 105564055535656))))) (node (node (node (node (lf 1597579) (lf 139648916504616) (lf 118757188567060) (lf 1597579)) (node (lf 12282388627) (lf 117653516222504) (lf 12282388627) (lf 12282388627)) (node (lf 1540295949585793046) (lf 8855446067257749012544) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 140204444672215) (lf 138004682702958) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 9887797121270128132100) (lf 963869287243235380) (lf 747687701318516772) (lf 9887797121270128132100)) (node (lf 516147) (lf 8265060173910305767468) (lf 516147) (lf 516147)) (node (lf 193520556802128) (lf 9371954913417183887446) (lf 193520556802128) (lf 193520556802128)) (node (lf 3195139) (lf 15570526312) (lf 3195139) (lf 3195139))) (node (node (lf 1269907) (lf 1008916274136809507) (lf 130854232637488) (lf 1269907)) (node (lf 12953559225) (lf 1116988373153251374) (lf 12953559225) (lf 12953559225)) (node (lf 9076870068535266164902) (lf 118757658820620) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522869) (lf 1044953869933412360) (lf 3522869) (lf 3522869))) (node (node (lf 11611234443) (lf 1135043458626453624) (lf 118760544010310) (lf 11611234443)) (node (lf 1044953874296258696) (lf 7527136373262611120182) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 140203907735727) (lf 90170355744804) (lf 140203907735727) (lf 140203907735727)) (node (lf 3195235) (lf 9529851918) (lf 3195235) (lf 3195235)))) (node (node (node (lf 10000343173) (lf 1008900880973791267) (lf 8560027923010472411158) (lf 10000343173)) (node (lf 134702591025317) (lf 1135039055815114792) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709622509769) (lf 1080973869248577608) (lf 123709622509769) (lf 123709622509769)) (node (lf 2039929) (lf 1130537660042870852) (lf 2039929) (lf 2039929))) (node (node (lf 9597722761) (lf 864791188510081078) (lf 12349374500) (lf 9597722761)) (node (lf 2056371) (lf 9372062976718496792620) (lf 2056371) (lf 2056371)) (node (lf 1990887) (lf 90170356359204) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 6051198663690790535176) (lf 3326217) (lf 3326217))) (node (node (lf 303139) (lf 1117004870861127756) (lf 127557845188656) (lf 303139)) (node (lf 97926681115943859833552900) (lf 9372080992216517935150) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 132506789388489) (lf 882790748645785614) (lf 132506789388489) (lf 132506789388489)) (node (lf 3547567) (lf 82472767504396) (lf 3547567) (lf 3547567))) (node (node (lf 11611185293) (lf 864786790262095912) (lf 1071984262045827152) (lf 11611185293)) (node (lf 112713566560397) (lf 8855355989767643299894) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312605488242360368) (lf 101166211096614) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 3342711) (lf 130851414065166) (lf 3342711) (lf 3342711)))) (node (node (node (lf 2617368583) (lf 864786796906020910) (lf 1071939182068629526) (lf 2617368583)) (node (lf 101717107957911) (lf 7527082324569524437036) (lf 101717107957911) (lf 101717107957911)) (node (lf 2056413) (lf 1080976068271833164) (lf 2056413) (lf 2056413)) (node (lf 136904835801273) (lf 1107994370387132486) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 172037) (lf 1144014371850010678) (lf 891803990382477350) (lf 172037)) (node (lf 12953559221) (lf 819750795330633774) (lf 12953559221) (lf 12953559221)) (node (lf 6778560549) (lf 1130511267736879112) (lf 6778560549) (lf 6778560549)) (node (lf 3408159) (lf 747672308155727880) (lf 3408159) (lf 3408159))) (node (node (lf 810742502000967812) (lf 138549404860500) (lf 1044943977549987910) (lf 810742502000967812)) (node (lf 1035945575462789314) (lf 9371810779537410097204) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16175161517) (lf 1130494775867523092) (lf 16175161517) (lf 16175161517)) (node (lf 3539277) (lf 828743704826249230) (lf 3539277) (lf 3539277))) (node (node (lf 91277957943849737030778894) (lf 1135006070465789992) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6510223437) (lf 9371954895824997842998) (lf 6510223437) (lf 6510223437)) (node (lf 68727597867093) (lf 1107976778201088038) (lf 68727597867093) (lf 68727597867093)) (node (lf 3441023) (lf 9002749779680795328532) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1122313) (lf 1116988376039227438) (lf 972886381230080022) (lf 1122313)) (node (lf 9076626847213796245654) (lf 7379562415175108132908) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794717) (lf 1080981565829988436) (lf 794717) (lf 794717)) (node (lf 14020088513050675216444) (lf 1007696) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 5838921751) (lf 1116998271643877440) (lf 118758396526630) (lf 5838921751)) (node (lf 8523341871) (lf 900815588623450158) (lf 8523341871) (lf 8523341871)) (node (lf 7986864231) (lf 1130481581190922252) (lf 7986864231) (lf 7986864231)) (node (lf 3391789) (lf 1044936277747367944) (lf 3391789) (lf 3391789))) (node (node (lf 1035923583015338118) (lf 1080987066810892384) (lf 891820483728162884) (lf 1035923583015338118)) (node (lf 12101532530700077023300) (lf 1135006070466052148) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1080992568731861164) (lf 747682760361295894) (lf 1080992568731861164) (lf 1080992568731861164)) (node (lf 3539287) (lf 972867688995258382) (lf 3539287) (lf 3539287))) (node (node (lf 62126769446959) (lf 1135012667535654952) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327135158341) (lf 8265060184905422045248) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982863540) (lf 138004682096688) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 109964249595944) (lf 891813891221798932) (lf 109964249595944) (lf 109964249595944)))))) (node (node (node (node (node (lf 1106053) (lf 117658683621416) (lf 12349243412) (lf 1106053)) (node (lf 11215908654132681343016) (lf 1008916274136809512) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12544308438262509879316) (lf 963875879145603136) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 69827109511283) (lf 107764488822852) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 13490004101) (lf 1144021519413788718) (lf 1071939182068891670) (lf 13490004101)) (node (lf 136902151184567) (lf 9150449846254446313516) (lf 136902151184567) (lf 136902151184567)) (node (lf 761933) (lf 1117015860944044116) (lf 761933) (lf 761933)) (node (lf 1720444884832141374) (lf 138004682965102) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 100065692762246) (lf 1135014321366990912) (lf 1044953871946678310) (lf 100065692762246)) (node (lf 12819292335) (lf 9371846805035894243374) (lf 12819292335) (lf 12819292335)) (node (lf 6912794663) (lf 738675560435449868) (lf 6912794663) (lf 6912794663)) (node (lf 3178801) (lf 972885280778911752) (lf 3178801) (lf 3178801))) (node (node (lf 57727112241189) (lf 1135030262339436640) (lf 118760409792580) (lf 57727112241189)) (node (lf 128107668906183) (lf 9298122882434240004148) (lf 128107668906183) (lf 128107668906183)) (node (lf 8523751535) (lf 891797948437413910) (lf 8523751535) (lf 8523751535)) (node (lf 3490139) (lf 90169483231246) (lf 3490139) (lf 3490139)))) (node (node (node (lf 872488965) (lf 864785697394393132) (lf 1044953870738718740) (lf 872488965)) (node (lf 64324987412517) (lf 139646433132584) (lf 64324987412517) (lf 64324987412517)) (node (lf 122610110881943) (lf 9372026958916594040896) (lf 122610110881943) (lf 122610110881943)) (node (lf 140204310421719) (lf 891820488761327684) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 13758734477) (lf 1008905279020490804) (lf 91270471270436) (lf 13758734477)) (node (lf 1564861) (lf 1135001672419541036) (lf 1564861) (lf 1564861)) (node (lf 15101305049) (lf 9372062999808240975958) (lf 15101305049) (lf 15101305049)) (node (lf 3326211) (lf 16846274670) (lf 3326211) (lf 3326211))) (node (node (lf 156136825651212) (lf 1144024269602144328) (lf 118760409694256) (lf 156136825651212)) (node (lf 614467) (lf 9150548926545760272430) (lf 614467) (lf 614467)) (node (lf 66527500509225) (lf 1130534357749841932) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391803) (lf 135249057988616) (lf 3391803) (lf 3391803))) (node (node (lf 1417261) (lf 783720896249823272) (lf 1044953874094161990) (lf 1417261)) (node (lf 13758980235) (lf 9150449851752004452406) (lf 13758980235) (lf 13758980235)) (node (lf 1080995317913796782) (lf 891802896575283236) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3228009) (lf 1071957875914293262) (lf 3228009) (lf 3228009)))) (node (node (node (lf 13221601413) (lf 1080971124496269356) (lf 7305658333195195957270) (lf 13221601413)) (node (lf 9002857885867424759956) (lf 6715398563727063498796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136354476007638) (lf 8855401035659521736776) (lf 136354476007638) (lf 136354476007638)) (node (lf 206716307161192) (lf 16845930564) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1204243) (lf 107214598209590) (lf 8560181053094384680996) (lf 1204243)) (node (lf 1548349) (lf 7527082325669036064814) (lf 1548349) (lf 1548349)) (node (lf 1925283) (lf 1130484879457419272) (lf 1925283) (lf 1925283)) (node (lf 3408153) (lf 666607517010395144) (lf 3408153) (lf 3408153))) (node (node (lf 1368227) (lf 1144026468625399884) (lf 15972810800) (lf 1368227)) (node (lf 918844288368394372) (lf 8264961099116549947444) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1080992019110461640) (lf 118757658837006) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3342661) (lf 1044936278015803404) (lf 3342661) (lf 3342661))) (node (node (lf 26941189349391) (lf 1008901980485435432) (lf 16375513168) (lf 26941189349391)) (node (lf 5436432455) (lf 1080963973643927606) (lf 5436432455) (lf 5436432455)) (node (lf 7986896979) (lf 1130512369261789222) (lf 7986896979) (lf 7986896979)) (node (lf 3187075) (lf 7231799298206673846292) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9597689991) (lf 918829992434565166) (lf 101165136740374) (lf 9597689991)) (node (lf 101717107859607) (lf 9297969755648862617644) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826971) (lf 8855401037858544992332) (lf 1826971) (lf 1826971)) (node (lf 1121530463204868280) (lf 14496784464) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 98966046916740) (lf 918839882200670272) (lf 882806693175001126) (lf 98966046916740)) (node (lf 16980091053) (lf 9297978763947629002798) (lf 16980091053) (lf 16980091053)) (node (lf 2007269) (lf 118757658787848) (lf 2007269) (lf 2007269)) (node (lf 3178789) (lf 8560036922513145774088) (lf 3178789) (lf 3178789))) (node (node (lf 1368103) (lf 139651063988308) (lf 130854232637520) (lf 1368103)) (node (lf 1646665) (lf 9298059832039456702516) (lf 1646665) (lf 1646665)) (node (lf 16175112397) (lf 891797948303196180) (lf 16175112397) (lf 16175112397)) (node (lf 3244369) (lf 6124994650483552600078) (lf 3244369) (lf 3244369))) (node (node (lf 855780147877691534) (lf 1008906378532012072) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750395977) (lf 9372080996614564446262) (lf 53331750395977) (lf 53331750395977)) (node (lf 112434676557187077582389300) (lf 16845832240) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 94568939094056) (lf 8560036929110215540756) (lf 94568939094056) (lf 94568939094056))))) (node (node (node (node (lf 1597573) (lf 123158389325864) (lf 8560172037099036901396) (lf 1597573)) (node (lf 11216124835161333678120) (lf 1144024264971190312) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1761367) (lf 1135012667535818816) (lf 1761367) (lf 1761367)) (node (lf 69826975260759) (lf 12349300816) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 13624270987) (lf 878307492533633076) (lf 1108004265656238102) (lf 13624270987)) (node (lf 136351858475188) (lf 900814489111822380) (lf 136351858475188) (lf 136351858475188)) (node (lf 16980353229) (lf 1135039055815114836) (lf 16980353229) (lf 16980353229)) (node (lf 1148555360443678942) (lf 1769595) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 117659959222406) (lf 918844280247222307) (lf 127554489745446) (lf 117659959222406)) (node (lf 1441187619047702576) (lf 8855355985369596788782) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638257831) (lf 137998104920076) (lf 15638257831) (lf 15638257831)) (node (lf 3277107) (lf 891787498379329544) (lf 3277107) (lf 3277107))) (node (node (lf 26940786647049) (lf 1144037459110920259) (lf 1107993268392165444) (lf 26940786647049)) (node (lf 119310502109321) (lf 9298167918430513791028) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826438324271) (lf 1071941933532561430) (lf 69826438324271) (lf 69826438324271)) (node (lf 3408225) (lf 8560036925811680657422) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1409392645) (lf 918828892922937388) (lf 127553281785876) (lf 1409392645)) (node (lf 11363716799950764785684) (lf 1135024762163740712) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 135804116066455) (lf 918844280784126024) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310192311) (lf 118760410406980) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3154239499) (lf 1116991674574110772) (lf 1044925280483147812) (lf 3154239499)) (node (lf 2056381) (lf 9298122878036193493036) (lf 2056381) (lf 2056381)) (node (lf 106994141370981130044981282) (lf 9372026976508780085344) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3514795) (lf 16846323828) (lf 3514795) (lf 3514795))) (node (node (lf 19193315342) (lf 112163272949836) (lf 118760543928368) (lf 19193315342)) (node (lf 1663171) (lf 9150593962542034059310) (lf 1663171) (lf 1663171)) (node (lf 108807751456828358694338600) (lf 16845471756) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3350935) (lf 6051198665889813790732) (lf 3350935) (lf 3350935))) (node (node (lf 11068316686594672508964) (lf 94563637493800) (lf 9076843028238220197958) (lf 11068316686594672508964)) (node (lf 42336231399437) (lf 7896107283534492270646) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974385) (lf 1071946881670430756) (lf 1974385) (lf 1974385)) (node (lf 3285391) (lf 108861181181966) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7231862348606289805445) (lf 1144008874291871788) (lf 9076545764274534137878) (lf 7231862348606289805445)) (node (lf 1499191) (lf 8264925065921484406828) (lf 1499191) (lf 1499191)) (node (lf 761939) (lf 9371954905720602493000) (lf 761939) (lf 761939)) (node (lf 136905775554745) (lf 138003206422598) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161191059) (lf 1008906383028650038) (lf 1071975469576732708) (lf 14161191059)) (node (lf 8389140541) (lf 8855247898978539700270) (lf 8389140541) (lf 8389140541)) (node (lf 8929278100447367282850) (lf 747682759421771784) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375389) (lf 82472499068936) (lf 3375389) (lf 3375389))) (node (node (lf 29140078370853) (lf 123156241842260) (lf 118760410644548) (lf 29140078370853)) (node (lf 1630279) (lf 7379562419573154644020) (lf 1630279) (lf 1630279)) (node (lf 13355992209000575352874) (lf 1107970730014720014) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3342663) (lf 9395896332) (lf 3342663) (lf 3342663))) (node (node (lf 61026184060943) (lf 1144009971319816232) (lf 15571026024) (lf 61026184060943)) (node (lf 5033746447) (lf 8855401025763917086774) (lf 5033746447) (lf 5033746447)) (node (lf 16443662547) (lf 138003206160422) (lf 16443662547) (lf 16443662547)) (node (lf 3416479) (lf 8559964871516177481748) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10134610055) (lf 107214061338670) (lf 12349259798) (lf 10134610055)) (node (lf 135801968418983) (lf 819749695819005996) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056395) (lf 9298167931624653324364) (lf 2056395) (lf 2056395)) (node (lf 1007731) (lf 130852286480464) (lf 1007731) (lf 1007731))) (node (node (lf 98966046916740) (lf 107215269298240) (lf 1071957877524906022) (lf 98966046916740)) (node (lf 4362592303) (lf 7896071250339426730030) (lf 4362592303) (lf 4362592303)) (node (lf 16443547813) (lf 1071941932593037320) (lf 16443547813) (lf 16443547813)) (node (lf 3326245) (lf 118756382998536) (lf 3326245) (lf 3326245))) (node (node (lf 88859811120682653817520134) (lf 1117010363385823267) (lf 135254427238518) (lf 88859811120682653817520134)) (node (lf 57729796874311) (lf 8265060178308352278580) (lf 57729796874311) (lf 57729796874311)) (node (lf 16174915757) (lf 1044920335634071572) (lf 16174915757) (lf 16174915757)) (node (lf 3391829) (lf 8781325797102559870990) (lf 3391829) (lf 3391829))) (node (node (lf 1071961176664227982) (lf 900825483422728232) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728595) (lf 8265042170506912530496) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 138001997414448) (lf 139104664576181) (lf 139104664576181)) (node (lf 107214463729704) (lf 81369229557780) (lf 107214463729704) (lf 107214463729704))))) (node (node (node (node (lf 1597575) (lf 136352529055784) (lf 8560181044298291658772) (lf 1597575)) (node (lf 12282405043) (lf 1117004865827602472) (lf 12282405043) (lf 12282405043)) (node (lf 1540278906820018198) (lf 9150548936441364922432) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 136905775538391) (lf 127555698122856) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 5167489035) (lf 918841538447507508) (lf 130851950936086) (lf 5167489035)) (node (lf 499763) (lf 9298059827641410191404) (lf 499763) (lf 499763)) (node (lf 139653010940118) (lf 8855446079352376918102) (lf 139653010940118) (lf 139653010940118)) (node (lf 9408965512754617893054) (lf 1130537662458789992) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 18790662164) (lf 109964249694280) (lf 12348686384) (lf 18790662164)) (node (lf 175926223028272) (lf 963865983540953134) (lf 175926223028272) (lf 175926223028272)) (node (lf 16577781959) (lf 891797947766325260) (lf 16577781959) (lf 16577781959)) (node (lf 3424565) (lf 118756383260680) (lf 3424565) (lf 3424565))) (node (node (lf 1400875) (lf 1135039060579942512) (lf 9076843027138708570180) (lf 1400875)) (node (lf 972888033719779464) (lf 9298276004821570879540) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507192090799) (lf 16845553686) (lf 132507192090799) (lf 132507192090799)) (node (lf 3514795) (lf 118756785651726) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 963864889196724268) (lf 738672805482364950) (lf 4630683653)) (node (lf 134702322573477) (lf 1135030259721961512) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076770979996205891734) (lf 9371864833728054919240) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9150697582724241866934) (lf 1071964473856475204) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745222795) (lf 1144013272338382900) (lf 118759605174308) (lf 11745222795)) (node (lf 2056383) (lf 9298167914032467279916) (lf 2056383) (lf 2056383)) (node (lf 1876163) (lf 9298276037806919712880) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 8559928836122088685576) (lf 3211529) (lf 3211529))) (node (node (lf 1843393) (lf 1080976071694614604) (lf 127550328799280) (lf 1843393)) (node (lf 97926090784102505085681668) (lf 9372026949020989390894) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 132506789404873) (lf 747682759824424974) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473729) (lf 972858892767887372) (lf 3473729) (lf 3473729))) (node (node (lf 11611234469) (lf 1144008871808172072) (lf 134154915053648) (lf 11611234469)) (node (lf 12249052440094493458444) (lf 918834385179476022) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 62129454063665) (lf 16845668388) (lf 62129454063665) (lf 62129454063665)) (node (lf 3309941) (lf 1108004265119367182) (lf 3309941) (lf 3309941)))) (node (node (node (lf 2617319431) (lf 878300895061114926) (lf 82468741185558) (lf 2617319431)) (node (lf 11437512780695877238806) (lf 9371729710346070769708) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1827037) (lf 9372081006510169096264) (lf 1827037) (lf 1827037)) (node (lf 136905641238745) (lf 1130534361642156102) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1220629) (lf 1135007172595253302) (lf 127554355527716) (lf 1220629)) (node (lf 499757) (lf 7084369475098456277038) (lf 499757) (lf 499757)) (node (lf 7047258149) (lf 101165472743432) (lf 7047258149) (lf 7047258149)) (node (lf 3490077) (lf 972867688592605192) (lf 3490077) (lf 3490077))) (node (node (lf 88255274414894044026257412) (lf 131954482479188) (lf 13154844740) (lf 88255274414894044026257412)) (node (lf 118210990497927) (lf 8855301945472603127860) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943819) (lf 675621316220600340) (lf 16040943819) (lf 16040943819)) (node (lf 3391821) (lf 5534689832924518449166) (lf 3391821) (lf 3391821))) (node (node (lf 61026049777679) (lf 963869282075574312) (lf 130857453863016) (lf 61026049777679)) (node (lf 1504246260973486094) (lf 8855446061760190873654) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 9224480056519836713138) (lf 1130534359494672422) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3359103) (lf 828752501322055700) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13355901063) (lf 1008901980485607470) (lf 8560172038198548529174) (lf 13355901063)) (node (lf 7010591510958326464662) (lf 9150404810258172526636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321749) (lf 9372026965513663807564) (lf 6510321749) (lf 6510321749)) (node (lf 2056435) (lf 135250333057104) (lf 2056435) (lf 2056435))) (node (node (lf 188423) (lf 1008911876090257472) (lf 972886382303821862) (lf 188423)) (node (lf 516151) (lf 9298023799943902789678) (lf 516151) (lf 516151)) (node (lf 7986815079) (lf 10402988040) (lf 7986815079) (lf 7986815079)) (node (lf 3309863) (lf 891813890416492552) (lf 3309863) (lf 3309863))) (node (node (lf 127005338427527) (lf 1135024766928781398) (lf 15973417070) (lf 127005338427527)) (node (lf 44535120437257) (lf 1008905279020630068) (lf 44535120437257) (lf 44535120437257)) (node (lf 16980222125) (lf 1107970730417373204) (lf 16980222125) (lf 16980222125)) (node (lf 3408215) (lf 828752500919402510) (lf 3408215) (lf 3408215))) (node (node (lf 62125695688749) (lf 1008911876090232872) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134419) (lf 9371846814931498893376) (lf 14430134419) (lf 14430134419)) (node (lf 139104664461493) (lf 127553751547952) (lf 139104664461493) (lf 139104664461493)) (node (lf 105557613084712) (lf 1098959680723877908) (lf 105557613084712) (lf 105557613084712))))) (node (node (node (node (lf 1335443) (lf 139651063988264) (lf 1044916484390387732) (lf 1335443)) (node (lf 16308953267) (lf 123151745450024) (lf 16308953267) (lf 16308953267)) (node (lf 119311441748167) (lf 9150593972437638709312) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204444672183) (lf 138005085356148) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 11610988683) (lf 963869282075697204) (lf 828753601907441700) (lf 11610988683)) (node (lf 516139) (lf 9150503889449974857772) (lf 516139) (lf 516139)) (node (lf 23623114844) (lf 9150666042126304673878) (lf 23623114844) (lf 23623114844)) (node (lf 3219847) (lf 16846225512) (lf 3219847) (lf 3219847))) (node (node (lf 1269899) (lf 1008916280780783688) (lf 135252279214128) (lf 1269899)) (node (lf 106115624304824) (lf 1135002771931168814) (lf 106115624304824) (lf 106115624304824)) (node (lf 1908841) (lf 138003205947404) (lf 1908841) (lf 1908841)) (node (lf 3359031) (lf 14496628744) (lf 3359031) (lf 3359031))) (node (node (lf 15772000427) (lf 1144050655733727352) (lf 1044943972181082182) (lf 15772000427)) (node (lf 1044953874296242312) (lf 864791189650931766) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 140203773485231) (lf 137999715532836) (lf 140203773485231) (lf 140203773485231)) (node (lf 3260771) (lf 891813890819145742) (lf 3260771) (lf 3260771)))) (node (node (node (lf 11074084997) (lf 1008900885470511148) (lf 9076536757075279380502) (lf 11074084997)) (node (lf 134702591025301) (lf 1144046255204073512) (lf 134702591025301) (lf 134702591025301)) (node (lf 136904298930391) (lf 1117002666804412488) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528440393833) (lf 1107993270875504708) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1171597) (lf 918834390481076278) (lf 7305793448880598712356) (lf 1171597)) (node (lf 1400987) (lf 9372080991117006307372) (lf 1400987) (lf 1400987)) (node (lf 1892547) (lf 10402881584) (lf 1892547) (lf 1892547)) (node (lf 3178765) (lf 6124985639985762959368) (lf 3178765) (lf 3178765))) (node (node (lf 319523) (lf 1135019267223158860) (lf 130856380121136) (lf 319523)) (node (lf 125907840344261) (lf 7084369478396991160372) (lf 125907840344261) (lf 125907840344261)) (node (lf 136904835899593) (lf 891797947900542990) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178821) (lf 101164465389580) (lf 3178821) (lf 3178821))) (node (node (lf 12684992653) (lf 900815587817930792) (lf 1099005860212703312) (lf 12684992653)) (node (lf 13758980237) (lf 9298077847537477845046) (lf 13758980237) (lf 13758980237)) (node (lf 1657386792661942320) (lf 138001058676774) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 3375481) (lf 6051207677487115059220) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4764852231) (lf 864786790463569966) (lf 1107967979624464406) (lf 4764852231)) (node (lf 135802102669491) (lf 810742496564248620) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810587) (lf 1117004865827668044) (lf 1810587) (lf 1810587)) (node (lf 1121531563521933528) (lf 1130538759688732742) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 434197) (lf 1144021519950659638) (lf 91264834207782) (lf 434197)) (node (lf 12953559213) (lf 7896026214343152943150) (lf 12953559213) (lf 12953559213)) (node (lf 1908965) (lf 891797947497889800) (lf 1908965) (lf 1908965)) (node (lf 3440927) (lf 828753600028393480) (lf 3440927) (lf 3440927))) (node (node (lf 1026919682631049378) (lf 138546787287107) (lf 1071965575314260038) (lf 1026919682631049378)) (node (lf 963880284776317062) (lf 7527172400960118521908) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16980467917) (lf 85222083657748) (lf 16980467917) (lf 16980467917)) (node (lf 3359055) (lf 666610815545278478) (lf 3359055) (lf 3359055))) (node (node (lf 96218744414351) (lf 900819985864507432) (lf 96218744414351) (lf 96218744414351)) (node (lf 7583965261) (lf 9150666024534118629430) (lf 7583965261) (lf 7583965261)) (node (lf 68727597867061) (lf 1130538757541249062) (lf 68727597867061) (lf 68727597867061)) (node (lf 3473791) (lf 747678905225494548) (lf 3473791) (lf 3473791)))) (node (node (node (lf 2751537157) (lf 1116999921649516590) (lf 8560181045397803286550) (lf 2751537157)) (node (lf 9076653869361651826838) (lf 864785692092792876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820749) (lf 1117010363385823316) (lf 6241820749) (lf 6241820749)) (node (lf 1711436586065559612) (lf 2056272) (lf 1711436586065559612) (lf 1711436586065559612))) (node (node (lf 3691175955) (lf 1116998268757762112) (lf 1044926379995037734) (lf 3691175955)) (node (lf 1040447) (lf 7896107279136445759534) (lf 1040447) (lf 1040447)) (node (lf 7449927751) (lf 698139315498287116) (lf 7449927751) (lf 7449927751)) (node (lf 3457325) (lf 1071957875511640072) (lf 3457325) (lf 3457325))) (node (node (lf 1035927981061849222) (lf 1080987063388209219) (lf 972886384317087812) (lf 1035927981061849222)) (node (lf 12101424440460528091144) (lf 1144013269855010868) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1135039063197843628) (lf 1130494776001740822) (lf 1135039063197843628) (lf 1135039063197843628)) (node (lf 3359067) (lf 8560027918612425900046) (lf 3359067) (lf 3359067))) (node (node (lf 35737416605737) (lf 1144019866924613672) (lf 35737416605737) (lf 35737416605737)) (node (lf 64327135158293) (lf 8855355995265201438784) (lf 64327135158293) (lf 64327135158293)) (node (lf 1117027414004498612) (lf 138005084799024) (lf 1117027414004498612) (lf 1117027414004498612)) (node (lf 112161125400616) (lf 101165002522644) (lf 112161125400616) (lf 112161125400616)))))) (node (node (node (node (node (lf 1138821) (lf 117660831105064) (lf 7305793440084505690132) (lf 1138821)) (node (lf 91882494649641645491191848) (lf 1080973869248479272) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 12544308434414017740820) (lf 1008911876090396736) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 69827109511255) (lf 138001864130628) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 109960357789828) (lf 819754099167117364) (lf 10066984982) (lf 109960357789828)) (node (lf 136902151184565) (lf 9298023798844391161900) (lf 136902151184565) (lf 136902151184565)) (node (lf 1024093) (lf 1135030259721961556) (lf 1024093) (lf 1024093)) (node (lf 1720444884832075838) (lf 138005085618292) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 117657878806662) (lf 1144019869408149568) (lf 1071975469710950438) (lf 117657878806662)) (node (lf 17114325175) (lf 918829987132964910) (lf 17114325175) (lf 17114325175)) (node (lf 16040927463) (lf 747682759690207244) (lf 16040927463) (lf 16040927463)) (node (lf 3211569) (lf 8560172030501967134728) (lf 3211569) (lf 3211569))) (node (node (lf 26940786663433) (lf 1135030259721961539) (lf 1044942872669454404) (lf 26940786663433)) (node (lf 119310502125705) (lf 9371909858729212428340) (lf 119310502125705) (lf 119310502125705)) (node (lf 69826572574767) (lf 1130512368188047382) (lf 69826572574767) (lf 69826572574767)) (node (lf 3539291) (lf 747675606690611214) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1409359877) (lf 864785690951942188) (lf 1098997066267262996) (lf 1409359877)) (node (lf 64324987297813) (lf 1008923970718318632) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415303) (lf 9298276011418640646208) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310421687) (lf 1130512371275055172) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 112711552835717) (lf 1008913530995081268) (lf 101166076002340) (lf 112711552835717)) (node (lf 1548467) (lf 1144008871808499756) (lf 1548467) (lf 1548467)) (node (lf 123709958095064) (lf 9372081014206750490710) (lf 123709958095064) (lf 123709958095064)) (node (lf 3350935) (lf 1108019659154571380) (lf 3350935) (lf 3350935))) (node (node (lf 1279072875734794252) (lf 112155823800355) (lf 1044942872669356080) (lf 1279072875734794252)) (node (lf 680003) (lf 9298122879135705120814) (lf 680003) (lf 680003)) (node (lf 108807751488355205487820872) (lf 1098963530625744908) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3473723) (lf 6051171644292049518604) (lf 3473723) (lf 3473723))) (node (node (lf 26941055131685) (lf 819749693805658152) (lf 1071975471858434118) (lf 26941055131685)) (node (lf 15772246155) (lf 9298023804341949300790) (lf 15772246155) (lf 15772246155)) (node (lf 1144046262788374702) (lf 1130512369127571492) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3309929) (lf 8781532962685419290638) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11074183301) (lf 1116987276527599660) (lf 747680006884605974) (lf 11074183301)) (node (lf 9002839869819446395028) (lf 7084333445201925619756) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136354006221000) (lf 8855446071655795523656) (lf 136354006221000) (lf 136354006221000)) (node (lf 206716307144808) (lf 108862053679174) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1543675923) (lf 963870386754863158) (lf 108862657576996) (lf 1543675923)) (node (lf 4362575925) (lf 810743596075876398) (lf 4362575925) (lf 4362575925)) (node (lf 1990851) (lf 1130485978969063432) (lf 1990851) (lf 1990851)) (node (lf 3424537) (lf 972858892499451912) (lf 3424537) (lf 3424537))) (node (node (lf 1400995) (lf 117658683621460) (lf 16509747248) (lf 1400995)) (node (lf 8412634141899923931268) (lf 8855256909476329340980) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1117020816129425608) (lf 1044920335231418382) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3162439) (lf 12349177868) (lf 3162439) (lf 3162439))) (node (node (lf 34637904994343) (lf 1080959575597105192) (lf 16509747280) (lf 34637904994343)) (node (lf 7449747527) (lf 1135007169977679926) (lf 7449747527) (lf 7449747527)) (node (lf 7986896947) (lf 91269867634726) (lf 7986896947) (lf 7986896947)) (node (lf 3219847) (lf 7305586274501646270484) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 918841538044854318) (lf 118759605059606) (lf 10134560903)) (node (lf 135802102669479) (lf 9371756731943835041836) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728715) (lf 9371909871923351961676) (lf 1728715) (lf 1728715)) (node (lf 2056315) (lf 16846094416) (lf 2056315) (lf 2056315))) (node (node (lf 10000416900) (lf 918841539252813888) (lf 891813892429758502) (lf 10000416900)) (node (lf 1135012671898681516) (lf 9371765740242601426990) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1876165) (lf 138003205914632) (lf 1876165) (lf 1876165)) (node (lf 3195173) (lf 91268592222216) (lf 3195173) (lf 3195173))) (node (node (lf 30239724216359) (lf 1008923970718318659) (lf 1507408) (lf 30239724216359)) (node (lf 44535120453701) (lf 9371846808334429126708) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175112365) (lf 1130512368053829652) (lf 16175112365) (lf 16175112365)) (node (lf 3293521) (lf 675618012652552206) (lf 3293521) (lf 3293521))) (node (node (lf 1071961176664260774) (lf 1080963973643681832) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62127843418185) (lf 7527172407557188288576) (lf 62127843418185) (lf 62127843418185)) (node (lf 112434528969722038816768052) (lf 107762541953072) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 107213926793256) (lf 9002758786880050085908) (lf 107213926793256) (lf 107213926793256))))) (node (node (node (node (lf 1138823) (lf 131952334995496) (lf 107762072190996) (lf 1138823)) (node (lf 1466419) (lf 112155823800360) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 1144019866924777536) (lf 47834326425623) (lf 47834326425623)) (node (lf 69826975031351) (lf 16845832272) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7453250302387237781643) (lf 900818892459933748) (lf 14496743446) (lf 7453250302387237781643)) (node (lf 136352328261814) (lf 7896107278036934131756) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321431) (lf 1144046255204073556) (lf 15101321431) (lf 15101321431)) (node (lf 1148555360443678910) (lf 2056408) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1543675913) (lf 918844288233209928) (lf 130853024677926) (lf 1543675913)) (node (lf 1441187619047702576) (lf 9150503890549486485550) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16577847527) (lf 101165472776204) (lf 16577847527) (lf 16577847527)) (node (lf 3309875) (lf 972886380290555912) (lf 3309875) (lf 3309875))) (node (node (lf 57727649128485) (lf 1144037463741677664) (lf 13153992772) (lf 57727649128485)) (node (lf 128106595131529) (lf 9371954894725486215220) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960495) (lf 1107970730551590934) (lf 7449960495) (lf 7449960495)) (node (lf 3440993) (lf 91268994875406) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483134469) (lf 918841537910636588) (lf 130851816718356) (lf 2483134469)) (node (lf 11363716799950764670996) (lf 1144031961552699432) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 9076798002144061571270) (lf 7896125307828606435400) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372063017957968363734) (lf 138003206406212) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 122891) (lf 1135006073083625524) (lf 11006246948) (lf 122891)) (node (lf 1564851) (lf 9371909854331165917228) (lf 1564851) (lf 1564851)) (node (lf 1892581) (lf 9298276029010826690656) (lf 1892581) (lf 1892581)) (node (lf 3547567) (lf 16846340214) (lf 3547567) (lf 3547567))) (node (node (lf 19193643030) (lf 963882483530252364) (lf 1044943972181000240) (lf 19193643030)) (node (lf 1728707) (lf 9298167915131978907694) (lf 1728707) (lf 1728707)) (node (lf 108807751488355205487591464) (lf 698139315632504846) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3375425) (lf 666609713886167052) (lf 3375425) (lf 3375425))) (node (node (lf 11068316686594672508940) (lf 1008900880973791272) (lf 127556637229126) (lf 11068316686594672508940)) (node (lf 44535388872717) (lf 8265042165009354391606) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856913489) (lf 1098968479434702884) (lf 62129856913489) (lf 62129856913489)) (node (lf 3457393) (lf 1071934784022380558) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1105927) (lf 1144021519279570988) (lf 91269531746326) (lf 1105927)) (node (lf 65424633159703) (lf 8855220876281263800364) (lf 65424633159703) (lf 65424633159703)) (node (lf 1007709) (lf 9298239987019668127816) (lf 1007709) (lf 1007709)) (node (lf 136905775456473) (lf 1044943975603830854) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12013723795) (lf 1008906378532118582) (lf 1098997067341004836) (lf 12013723795)) (node (lf 4094074925) (lf 9150395804158429397038) (lf 4094074925) (lf 4094074925)) (node (lf 1876069) (lf 1130494775062216712) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 738665108900970504) (lf 3391773) (lf 3391773))) (node (node (lf 88253503491431971867082756) (lf 123151745450051) (lf 1044942878038360132) (lf 88253503491431971867082756)) (node (lf 5839069255) (lf 864790090139303988) (lf 5839069255) (lf 5839069255)) (node (lf 1958123) (lf 10403037198) (lf 1958123) (lf 1958123)) (node (lf 3375433) (lf 1044953870201847820) (lf 3375433) (lf 3375433))) (node (node (lf 25841409253391) (lf 900818886352863272) (lf 15973679214) (lf 25841409253391)) (node (lf 7449698319) (lf 9150548930943806783542) (lf 7449698319) (lf 7449698319)) (node (lf 16443662515) (lf 1044926383417786406) (lf 16443662515) (lf 16443662515)) (node (lf 3441021) (lf 82473304375316) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11208351879) (lf 963865983540813870) (lf 7305793441184017317910) (lf 11208351879)) (node (lf 105015642742935) (lf 7896026213243641315372) (lf 105015642742935) (lf 105015642742935)) (node (lf 1663131) (lf 9371954907919625748556) (lf 1663131) (lf 1663131)) (node (lf 1007723) (lf 138004682096720) (lf 1007723) (lf 1007723))) (node (node (lf 12080816260) (lf 963875879145463872) (lf 12349390886) (lf 12080816260)) (node (lf 532543) (lf 8265006131814288850990) (lf 532543) (lf 532543)) (node (lf 15369543845) (lf 1130534357481406472) (lf 15369543845) (lf 15369543845)) (node (lf 3162407) (lf 1044909887320358920) (lf 3162407) (lf 3162407))) (node (node (lf 88859811120685952352403462) (lf 1117010363385823299) (lf 1769656) (lf 88859811120685952352403462)) (node (lf 44535120453641) (lf 8855355988668131672116) (lf 44535120453641) (lf 44535120453641)) (node (lf 16980418765) (lf 1130531059751780372) (lf 16980418765) (lf 16980418765)) (node (lf 3424597) (lf 82472901722126) (lf 3424597) (lf 3424597))) (node (node (lf 8781505959233624260750) (lf 918839882200645672) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839167571) (lf 8855337980866691924032) (lf 5839167571) (lf 5839167571)) (node (lf 139104933028069) (lf 10402529328) (lf 139104933028069) (lf 139104933028069)) (node (lf 100066497314856) (lf 118757188304916) (lf 100066497314856) (lf 100066497314856))))) (node (node (node (node (lf 1204363) (lf 138549404860456) (lf 9002902902068126203924) (lf 1204363)) (node (lf 12148170899) (lf 1135019264605519912) (lf 12148170899) (lf 12148170899)) (node (lf 1540295949585891350) (lf 9298122889031309770816) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 136905775538359) (lf 138004280049768) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 3020005381) (lf 98966985932852) (lf 134150485868566) (lf 3020005381)) (node (lf 499755) (lf 9371846803936382615596) (lf 499755) (lf 499755)) (node (lf 1843297) (lf 9150593984532266614870) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 1108013062084804712) (lf 3162371) (lf 3162371))) (node (node (lf 18790662152) (lf 963880282359513160) (lf 14497022000) (lf 18790662152)) (node (lf 175926223011888) (lf 1008901980485746734) (lf 175926223011888) (lf 175926223011888)) (node (lf 16577781927) (lf 1130512367516958732) (lf 16577781927) (lf 16577781927)) (node (lf 3473717) (lf 1044909887320621064) (lf 3473717) (lf 3473717))) (node (node (lf 3154485291) (lf 1144046259834699888) (lf 127556503011396) (lf 3154485291)) (node (lf 1044945627757707400) (lf 9372080995515052818484) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 140203907735783) (lf 747687708499165220) (lf 140203907735783) (lf 140203907735783)) (node (lf 3539297) (lf 1044913185855242254) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4630814725) (lf 963864884029186092) (lf 828752501456273430) (lf 4630814725)) (node (lf 103916265447589) (lf 1144037459110920232) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061472918) (lf 963880277192114248) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9372063017957162926262) (lf 1130534361507938372) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 11745222791) (lf 1144021519816441908) (lf 1044936279626416164) (lf 11745222791)) (node (lf 1466539) (lf 9371954890327439704108) (lf 1466539) (lf 1466539)) (node (lf 1876131) (lf 9372063014101892137072) (lf 1876131) (lf 1876131)) (node (lf 3227913) (lf 78074452492296) (lf 3227913) (lf 3227913))) (node (node (lf 1835200) (lf 1080976073842098252) (lf 130849266335792) (lf 1835200)) (node (lf 97926681079912863791333380) (lf 9298276001523035996206) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835915977) (lf 85221681004558) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506497) (lf 81373255860236) (lf 3506497) (lf 3506497))) (node (node (lf 11611234445) (lf 810743593928343592) (lf 135254426697808) (lf 11611234445)) (node (lf 12249052438445024641036) (lf 7896125297933001785398) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1657386792662138960) (lf 91269867372582) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 3252619) (lf 14496677902) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4764803079) (lf 819750800632234030) (lf 118757322522646) (lf 4764803079)) (node (lf 11437512784544503480342) (lf 6715425585324827770924) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1810643) (lf 963882476215369804) (lf 1810643) (lf 1810643)) (node (lf 136905641238713) (lf 1098987171132375110) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 172051) (lf 1135007169977540662) (lf 101166210220070) (lf 172051)) (node (lf 8389107757) (lf 7379517380278345973806) (lf 8389107757) (lf 8389107757)) (node (lf 7852564549) (lf 138001058430984) (lf 7852564549) (lf 7852564549)) (node (lf 3522845) (lf 8560027915313891016712) (lf 3522845) (lf 3522845))) (node (node (lf 99517413499013) (lf 136350381572180) (lf 108863999836230) (lf 99517413499013)) (node (lf 127007083520135) (lf 9150449850652492824628) (lf 127007083520135) (lf 127007083520135)) (node (lf 16980517099) (lf 738675560972320788) (lf 16980517099) (lf 16980517099)) (node (lf 3440973) (lf 6051198666989325418510) (lf 3440973) (lf 3440973))) (node (node (lf 91277957943850287122169894) (lf 1008905279020367912) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1504262754050588686) (lf 9150593966940080570422) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 2007157) (lf 1098969578946330662) (lf 2007157) (lf 2007157)) (node (lf 3383707) (lf 972867689397911572) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13356032135) (lf 1008913530592428078) (lf 107762206408726) (lf 13356032135)) (node (lf 9076653869361651925158) (lf 9297978762848117375020) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321741) (lf 9372081008709192351820) (lf 6510321741) (lf 6510321741)) (node (lf 2056427) (lf 138005219033168) (lf 2056427) (lf 2056427))) (node (node (lf 450583) (lf 1080969474624847936) (lf 8560181054193896308774) (lf 450583)) (node (lf 8523341879) (lf 9371810776238875213870) (lf 8523341879) (lf 8523341879)) (node (lf 7047274567) (lf 16845438984) (lf 7047274567) (lf 7047274567)) (node (lf 3326247) (lf 101164197216264) (lf 3326247) (lf 3326247))) (node (node (lf 819750800901554310) (lf 1144031961552699459) (lf 16376070260) (lf 819750800901554310)) (node (lf 57729259970569) (lf 1080962874132299828) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135039063198040268) (lf 16845537300) (lf 1135039063198040268) (lf 1135039063198040268)) (node (lf 3424599) (lf 7231862345302922264590) (lf 3424599) (lf 3424599))) (node (node (lf 35737416622121) (lf 1080969471201902632) (lf 35737416622121) (lf 35737416622121)) (node (lf 16309182611) (lf 918839882737614912) (lf 16309182611) (lf 16309182611)) (node (lf 1135043461982863588) (lf 138004279394352) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 107215269134376) (lf 9932505108) (lf 107215269134376) (lf 107215269134376))))) (node (node (node (node (lf 1597587) (lf 783720904101576748) (lf 1071938082557263892) (lf 1597587)) (node (lf 16308920467) (lf 131948912214056) (lf 16308920467) (lf 16308920467)) (node (lf 135804250415315) (lf 9298167925027583557696) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775440087) (lf 135252279517302) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 13758472331) (lf 963877534721294388) (lf 7305658340891777351716) (lf 13758472331)) (node (lf 1007679) (lf 963864884029325356) (lf 1007679) (lf 1007679)) (node (lf 193520556802128) (lf 9298239994716249522262) (lf 193520556802128) (lf 193520556802128)) (node (lf 3260675) (lf 1099009161364930670) (lf 3260675) (lf 3260675))) (node (node (lf 156134677839884) (lf 1080973874818842696) (lf 1507376) (lf 156134677839884)) (node (lf 1597507) (lf 1144009971320127534) (lf 1597507) (lf 1597507)) (node (lf 66528037642313) (lf 1044920335097200652) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408183) (lf 127552476479496) (lf 3408183) (lf 3408183))) (node (node (lf 11745452171) (lf 1144052854756982908) (lf 1071965570347958342) (lf 11745452171)) (node (lf 1663051) (lf 7896071254737473241142) (lf 1663051) (lf 1663051)) (node (lf 140203773452463) (lf 101166076878884) (lf 140203773452463) (lf 140203773452463)) (node (lf 3342691) (lf 101164599869454) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13221568645) (lf 1008900880973979692) (lf 90170020102166) (lf 13221568645)) (node (lf 134702322458773) (lf 1135043453861691432) (lf 134702322458773) (lf 134702322458773)) (node (lf 136903762043081) (lf 1135017065582329928) (lf 136903762043081) (lf 136903762043081)) (node (lf 1693419988264583272) (lf 1130538759554515012) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1171593) (lf 918841538581725238) (lf 972885282657959972) (lf 1171593)) (node (lf 2056363) (lf 6715425586424339398702) (lf 2056363) (lf 2056363)) (node (lf 1892515) (lf 130852286586990) (lf 1892515) (lf 1892515)) (node (lf 3195149) (lf 666607514862911496) (lf 3195149) (lf 3195149))) (node (node (lf 352291) (lf 1135019264605519939) (lf 135254426697776) (lf 352291)) (node (lf 112713432342661) (lf 7527091336166825705524) (lf 112713432342661) (lf 112713432342661)) (node (lf 136905372803273) (lf 1130512367651176462) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195205) (lf 76971183046668) (lf 3195205) (lf 3195205))) (node (node (lf 846771849111306380) (lf 918829986595848232) (lf 1108013059601662032) (lf 846771849111306380)) (node (lf 14832738501) (lf 9371864823832450269238) (lf 14832738501) (lf 14832738501)) (node (lf 16175194345) (lf 882796796832153638) (lf 16175194345) (lf 16175194345)) (node (lf 3424633) (lf 6124994653782087483412) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2617434119) (lf 878307492130979886) (lf 10066722838) (lf 2617434119)) (node (lf 105015777091751) (lf 7896017206044386557996) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827027) (lf 1135019264605585484) (lf 1827027) (lf 1827027)) (node (lf 1121531563521933496) (lf 13288824902) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 696341) (lf 900825489529700416) (lf 118758396264486) (lf 696341)) (node (lf 16980123837) (lf 8264961095818015064110) (lf 16980123837) (lf 16980123837)) (node (lf 16443580645) (lf 1130512367248523272) (lf 16443580645) (lf 16443580645)) (node (lf 3473695) (lf 7305658325498614562824) (lf 3473695) (lf 3473695))) (node (node (lf 1026915284114751620) (lf 138551552344148) (lf 13289062470) (lf 1026915284114751620)) (node (lf 1035937878814244998) (lf 900818887158333492) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16980467885) (lf 101165472841748) (lf 16980467885) (lf 16980467885)) (node (lf 3457359) (lf 9002677718788222386190) (lf 3457359) (lf 3457359))) (node (node (lf 131403384971431) (lf 918834384642424872) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510223433) (lf 9298239977124063477814) (lf 6510223433) (lf 6510223433)) (node (lf 66528305913909) (lf 11141341222) (lf 66528305913909) (lf 66528305913909)) (node (lf 3506559) (lf 828753600833699860) (lf 3506559) (lf 3506559)))) (node (node (node (lf 4899282953) (lf 1135002774548742190) (lf 108861718052886) (lf 4899282953)) (node (lf 9076653868811560468630) (lf 7896071249239915102252) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369941) (lf 1135024762163740756) (lf 8389369941) (lf 8389369941)) (node (lf 16980549821) (lf 127557845606504) (lf 16980549821) (lf 16980549821))) (node (node (lf 5838921751) (lf 1116999922857476160) (lf 1071947978161913894) (lf 5838921751)) (node (lf 12953575607) (lf 8265042160611307880494) (lf 12953575607) (lf 12953575607)) (node (lf 7449927719) (lf 666609718919331852) (lf 7449927719) (lf 7449927719)) (node (lf 3408175) (lf 12349145096) (lf 3408175) (lf 3408175))) (node (node (lf 8486322024707295297670) (lf 1080987068958376032) (lf 8560181070686570725444) (lf 8486322024707295297670)) (node (lf 119310502125765) (lf 8265105214304626065460) (lf 119310502125765) (lf 119310502125765)) (node (lf 1135035764260307116) (lf 85222217875478) (lf 1135035764260307116) (lf 1135035764260307116)) (node (lf 3391835) (lf 8781388847497343172622) (lf 3391835) (lf 3391835))) (node (node (lf 62125695672361) (lf 918844280247222312) (lf 62125695672361) (lf 62125695672361)) (node (lf 64327135043605) (lf 9150503900445091135552) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513980596) (lf 135250333057072) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 112163272884264) (lf 118759605043220) (lf 112163272884264) (lf 112163272884264)))))) (node (node (node (node (node (lf 1204357) (lf 123151745089571) (lf 882786896194338836) (lf 1204357)) (node (lf 11216124826914795126824) (lf 1117002666804314152) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 102762974726246480931749908) (lf 1080969471202066496) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 69827109511223) (lf 108864000450630) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1006739467) (lf 878301994975412276) (lf 1044953870872936470) (lf 1006739467)) (node (lf 105565532897460) (lf 9371810775139363586092) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101305037) (lf 1144037459110920276) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544902529086) (lf 135254427000950) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 117659959222418) (lf 1144019866924638272) (lf 1108004266729979942) (lf 117659959222418)) (node (lf 17114325167) (lf 7896125293534955274286) (lf 17114325167) (lf 17114325167)) (node (lf 16577798375) (lf 1130494775330652172) (lf 16577798375) (lf 16577798375)) (node (lf 3244337) (lf 8781532959386884407304) (lf 3244337) (lf 3244337))) (node (node (lf 57727649128487) (lf 1135030264486920288) (lf 1071964470836330564) (lf 57727649128487)) (node (lf 128106595147913) (lf 8855446060660679245876) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584210991) (lf 85222218137622) (lf 7584210991) (lf 7584210991)) (node (lf 3318163) (lf 747675608838094862) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 878307491996762156) (lf 14496727060) (lf 2483101701)) (node (lf 11363464594523139899412) (lf 1080981565829988392) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 119311441649815) (lf 9372062987713613070400) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310323415) (lf 107762542051396) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 918828891447050372) (lf 1080962877555081268) (lf 891802890870849572) (lf 918828891447050372)) (node (lf 1548459) (lf 8265105209906579554348) (lf 1548459) (lf 1548459)) (node (lf 843877) (lf 9150666047623862812768) (lf 843877) (lf 843877)) (node (lf 3449251) (lf 1130538762775740532) (lf 3449251) (lf 3449251))) (node (node (lf 4228046863) (lf 112161125466188) (lf 13153894448) (lf 4228046863)) (node (lf 1614019) (lf 9371909855430677545006) (lf 1614019) (lf 1614019)) (node (lf 108807751488355205487820840) (lf 1130537656284774412) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3506491) (lf 78074720927756) (lf 3506491) (lf 3506491))) (node (node (lf 24741897609229) (lf 900814488306286632) (lf 1108004268877463622) (lf 24741897609229)) (node (lf 1053954476615417994) (lf 9371810780636921724982) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1144046262788341934) (lf 118758262923300) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3342697) (lf 107761669537806) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13221666949) (lf 1135001675037114412) (lf 972868789043773462) (lf 13221666949)) (node (lf 9002857884217955877012) (lf 7379481350381815316524) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1117015867454570696) (lf 9150593976835685220424) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905775554793) (lf 138001997496390) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3422740499) (lf 963877534855512118) (lf 11006509092) (lf 3422740499)) (node (lf 4362575917) (lf 7896017207143898185774) (lf 4362575917) (lf 4362575917)) (node (lf 1990819) (lf 738675560167014408) (lf 1990819) (lf 1990819)) (node (lf 3473689) (lf 8559955857719852957704) (lf 3473689) (lf 3473689))) (node (node (lf 1466531) (lf 117653516222531) (lf 891820490707484740) (lf 1466531)) (node (lf 1026930679425286276) (lf 9297978767246163886132) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1117024664621465800) (lf 1071941932995690510) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3211591) (lf 108861046964236) (lf 3211591) (lf 3211591))) (node (node (lf 26941189316623) (lf 1116988373152940072) (lf 1071984269159415912) (lf 26941189316623)) (node (lf 5436399631) (lf 1144014369366638646) (lf 5436399631) (lf 5436399631)) (node (lf 7718199347) (lf 137999850012710) (lf 7718199347) (lf 7718199347)) (node (lf 3375485) (lf 675621313334919188) (lf 3375485) (lf 3375485)))) (node (node (node (lf 11208302727) (lf 95668451049518) (lf 1071957876451164182) (lf 11208302727)) (node (lf 135802102669463) (lf 7084369473998944649260) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056403) (lf 8855446073854818779212) (lf 2056403) (lf 2056403)) (node (lf 1024123) (lf 127553751547984) (lf 1024123) (lf 1024123))) (node (node (lf 12080816274) (lf 105564055699520) (lf 101166210482214) (lf 12080816274)) (node (lf 1564735) (lf 7379562416274619760686) (lf 1564735) (lf 1564735)) (node (lf 1876133) (lf 1044920334828765192) (lf 1876133) (lf 1876133)) (node (lf 3227941) (lf 101164196954120) (lf 3227941) (lf 3227941))) (node (node (lf 88858040197222780681601030) (lf 1008923977362178134) (lf 127557845844072) (lf 88858040197222780681601030)) (node (lf 57729259987013) (lf 918833285667848244) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980517069) (lf 85222083919892) (lf 16980517069) (lf 16980517069)) (node (lf 3342675) (lf 828744804337893390) (lf 3342675) (lf 3342675))) (node (node (lf 1071952929991475342) (lf 1135007169977434152) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62128917192781) (lf 900825484228100160) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104933028083) (lf 138001863180336) (lf 139104933028083) (lf 139104933028083)) (node (lf 95668450738216) (lf 101165002260500) (lf 95668450738216) (lf 95668450738216))))) (node (node (node (node (lf 1204359) (lf 131954482479144) (lf 891794095449096212) (lf 1204359)) (node (lf 3691421747) (lf 963882476215304232) (lf 3691421747) (lf 3691421747)) (node (lf 65426781003799) (lf 8265105220901695832128) (lf 65426781003799) (lf 65426781003799)) (node (lf 113038991888536552793096246) (lf 14497022107) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1155085) (lf 900827139937992756) (lf 8781695096670051434518) (lf 1155085)) (node (lf 136352328261812) (lf 8265042159511796252716) (lf 136352328261812) (lf 136352328261812)) (node (lf 17114603743) (lf 1144050653250650196) (lf 17114603743) (lf 17114603743)) (node (lf 1148555360443547838) (lf 1071984265065775208) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 153933104447496) (lf 109962102210632) (lf 107764488110128) (lf 153933104447496)) (node (lf 175926223028284) (lf 9298077843139431333934) (lf 175926223028284) (lf 175926223028284)) (node (lf 16040911047) (lf 138001058463756) (lf 16040911047) (lf 16040911047)) (node (lf 3375413) (lf 8560181037701221892104) (lf 3375413) (lf 3375413))) (node (node (lf 57727112224777) (lf 1117024659922944112) (lf 1044953873959944260) (lf 57727112224777)) (node (lf 128107668906121) (lf 9298239976024551850036) (lf 128107668906121) (lf 128107668906121)) (node (lf 8523735087) (lf 10403102742) (lf 8523735087) (lf 8523735087)) (node (lf 3473761) (lf 101164599607310) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4630618117) (lf 94568939421740) (lf 134150351650836) (lf 4630618117)) (node (lf 101716973740197) (lf 1080987063388209192) (lf 101716973740197) (lf 101716973740197)) (node (lf 8191327264458147414166) (lf 8265060189303468556360) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9372063017957968363702) (lf 1044942876092203076) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 122887) (lf 1135006070465912884) (lf 882806693040783396) (lf 122887)) (node (lf 1564843) (lf 8855446056262632734764) (lf 1564843) (lf 1564843)) (node (lf 1925349) (lf 9372063005305799114848) (lf 1925349) (lf 1925349)) (node (lf 3383707) (lf 6051171642093026263048) (lf 3383707) (lf 3383707))) (node (node (lf 19193643022) (lf 1008918473160097859) (lf 13288128560) (lf 19193643022)) (node (lf 1613893) (lf 9371954891426951331886) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205353373736) (lf 698140415144149006) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3408193) (lf 828743704692031500) (lf 3408193) (lf 3408193))) (node (node (lf 11068316684945203691532) (lf 1116987273641295912) (lf 127557845188688) (lf 11068316684945203691532)) (node (lf 12249052440094493458500) (lf 8855337975369133785142) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 62129856913457) (lf 1107975678689460260) (lf 62129856913457) (lf 62129856913457)) (node (lf 3482023) (lf 9530114062) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1006706695) (lf 810743593928343587) (lf 101165136478230) (lf 1006706695)) (node (lf 11437260579116744491030) (lf 9150368781461153497132) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 680011) (lf 9372026963314640552008) (lf 680011) (lf 680011)) (node (lf 136905775456441) (lf 1130531063107223622) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161207443) (lf 1008913531129298998) (lf 1108004266595762212) (lf 14161207443)) (node (lf 499765) (lf 9297969756748374245422) (lf 499765) (lf 499765)) (node (lf 7852597349) (lf 85221278351368) (lf 7852597349) (lf 7852597349)) (node (lf 3440925) (lf 828752500516749320) (lf 3440925) (lf 3440925))) (node (node (lf 88255274378863047984037892) (lf 123158389325908) (lf 1098986073566904388) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 7896071253637961613364) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925323) (lf 16845488142) (lf 1925323) (lf 1925323)) (node (lf 3408201) (lf 14496661516) (lf 3408201) (lf 3408201))) (node (node (lf 61026049810471) (lf 918833285130780712) (lf 16376332404) (lf 61026049810471)) (node (lf 7449665551) (lf 9298122883533751631926) (lf 7449665551) (lf 7449665551)) (node (lf 16577880275) (lf 1130531060959739942) (lf 16577880275) (lf 16577880275)) (node (lf 3506557) (lf 6125057704176870785044) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13355835527) (lf 963877534318641198) (lf 882787995705966614) (lf 13355835527)) (node (lf 135802505322663) (lf 8264961094718503436332) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956932425629850) (lf 9150666036628746534988) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072827) (lf 134150821412944) (lf 2072827) (lf 2072827))) (node (node (lf 1237015) (lf 963877535526600768) (lf 7305793449980110340134) (lf 1237015)) (node (lf 8523358271) (lf 8855301942174068244526) (lf 8523358271) (lf 8523358271)) (node (lf 1892455) (lf 1130537656016338952) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 9127198728) (lf 3211559) (lf 3211559))) (node (node (lf 100617059360903) (lf 1117010368419266646) (lf 1071984267011932264) (lf 100617059360903)) (node (lf 57729259986953) (lf 9371864822732938641460) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980418733) (lf 1071941933398343700) (lf 16980418733) (lf 16980418733)) (node (lf 3539285) (lf 6125057700878335901710) (lf 3539285) (lf 3539285))) (node (node (lf 26941189365801) (lf 105558753935400) (lf 26941189365801) (lf 26941189365801)) (node (lf 102158438002440724053245970) (lf 9150485886046581620800) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104933028021) (lf 16844980272) (lf 139104933028021) (lf 139104933028021)) (node (lf 107214597963816) (lf 1044916484390125588) (lf 107214597963816) (lf 107214597963816))))) (node (node (node (node (lf 1335435) (lf 138551552344104) (lf 108861583835156) (lf 1335435)) (node (lf 16308936883) (lf 1144026463994478632) (lf 16308936883) (lf 16308936883)) (node (lf 12618104419007622332438) (lf 9371909865326282195008) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140204444672231) (lf 130854233006190) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 5167751181) (lf 107214463991860) (lf 135249997512726) (lf 5167751181)) (node (lf 1007677) (lf 918828887621337132) (lf 1007677) (lf 1007677)) (node (lf 193520556802128) (lf 9298167937122211463254) (lf 193520556802128) (lf 193520556802128)) (node (lf 3187075) (lf 1130538761970434152) (lf 3187075) (lf 3187075))) (node (node (lf 18790645768) (lf 963880284506996808) (lf 127555697705008) (lf 18790645768)) (node (lf 12953575609) (lf 1080959575597416494) (lf 12953575609) (lf 12953575609)) (node (lf 15503777959) (lf 85221547048972) (lf 15503777959) (lf 15503777959)) (node (lf 3506485) (lf 9127460872) (lf 3506485) (lf 3506485))) (node (node (lf 11745468587) (lf 1135043456478969976) (lf 130855037943876) (lf 11745468587)) (node (lf 8560262138234951729288) (lf 7379562420672666271798) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507192058031) (lf 1130494776941264932) (lf 132507192058031) (lf 132507192058031)) (node (lf 3162467) (lf 1107963581577953294) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9463472261) (lf 963877534184423468) (lf 7305649325995941199894) (lf 9463472261)) (node (lf 101716973625493) (lf 1117024657037197352) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 1008916274136907848) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372058511608756486326) (lf 1098986071620747332) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 95667109314694) (lf 864791194952532022) (lf 1071957877390688292) (lf 95667109314694)) (node (lf 1466523) (lf 9372026947921477763116) (lf 1466523) (lf 1466523)) (node (lf 1925351) (lf 9372081028500401651824) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 5534689829625983565832) (lf 3293449) (lf 3293449))) (node (node (lf 1335331) (lf 1117004868713644108) (lf 655408) (lf 1335331)) (node (lf 97926681115941660810297348) (lf 9372062977818008420398) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136905372803301) (lf 101165472792590) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522881) (lf 828744804203675660) (lf 3522881) (lf 3522881))) (node (node (lf 12684992677) (lf 819750793317302312) (lf 1769552) (lf 12684992677)) (node (lf 13758980293) (lf 8265060179407863906358) (lf 13758980293) (lf 13758980293)) (node (lf 1657386792662138928) (lf 137999849750566) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 3277175) (lf 127552879132686) (lf 3277175) (lf 3277175)))) (node (node (node (lf 1543626759) (lf 878301994572759086) (lf 1044917583901753366) (lf 1543626759)) (node (lf 101717107957927) (lf 7379508371979579588652) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810635) (lf 1008918473160163404) (lf 1810635) (lf 1810635)) (node (lf 136905641107641) (lf 1130537660177088582) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5704425491) (lf 1135014320695902262) (lf 882796790993518630) (lf 5704425491)) (node (lf 1024061) (lf 7527091332868290822190) (lf 1024061) (lf 1024061)) (node (lf 7852564517) (lf 882790748243132424) (lf 7852564517) (lf 7852564517)) (node (lf 3359007) (lf 90169080578056) (lf 3359007) (lf 3359007))) (node (node (lf 125906229502117) (lf 136347495596099) (lf 118760544862278) (lf 125906229502117)) (node (lf 127008023044231) (lf 9298023803242437673012) (lf 127008023044231) (lf 127008023044231)) (node (lf 16175161549) (lf 747682760227078164) (lf 16175161549) (lf 16175161549)) (node (lf 3457357) (lf 666610813397794830) (lf 3457357) (lf 3457357))) (node (node (lf 91277957943850287122169870) (lf 1116991671687872552) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436448841) (lf 9298167919530025418806) (lf 5436448841) (lf 5436448841)) (node (lf 68727597867123) (lf 1130537658029604902) (lf 68727597867123) (lf 68727597867123)) (node (lf 3408255) (lf 8560027921910960783380) (lf 3408255) (lf 3408255)))) (node (node (node (lf 7305658333200028598407) (lf 1080971124630487086) (lf 891795194960723990) (lf 7305658333200028598407)) (node (lf 9076653869361651925142) (lf 9371765739143089799212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389402717) (lf 1008923970718318676) (lf 8389402717) (lf 8389402717)) (node (lf 2072701) (lf 1269840) (lf 2072701) (lf 2072701))) (node (node (lf 712727) (lf 1080969471201927232) (lf 108862791794726) (lf 712727)) (node (lf 516143) (lf 7527172397661583638574) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 698136016963354636) (lf 7047274535) (lf 7047274535)) (node (lf 3375405) (lf 118759604944904) (lf 3375405) (lf 3375405))) (node (node (lf 1035927981531652258) (lf 1144031966183538774) (lf 16510287990) (lf 1035927981531652258)) (node (lf 57729796874249) (lf 1116991671688134708) (lf 57729796874249) (lf 57729796874249)) (node (lf 1135039063198040236) (lf 738675561106538518) (lf 1135039063198040236) (lf 1135039063198040236)) (node (lf 3490135) (lf 7305649321597894688782) (lf 3490135) (lf 3490135))) (node (node (lf 62125695688745) (lf 1116998268757737512) (lf 62125695688745) (lf 62125695688745)) (node (lf 1089988771729391762) (lf 7896125303430559924288) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9298276040563618513076) (lf 130852286480432) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 109962102112296) (lf 882806691967041556) (lf 109962102112296) (lf 109962102112296))))) (node (node (node (node (lf 7158066364012550996100) (lf 810742501865848876) (lf 1098959680724140052) (lf 7158066364012550996100)) (node (lf 8929043885775664726162) (lf 136347495596072) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441748119) (lf 9150666030031676768320) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775440055) (lf 138005219573878) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 11610988677) (lf 1008905279020367907) (lf 972868789983297572) (lf 11610988677)) (node (lf 417835) (lf 1008900880974118956) (lf 417835) (lf 417835)) (node (lf 23623114832) (lf 9372026971011221946454) (lf 23623114832) (lf 23623114832)) (node (lf 3293443) (lf 1108016360619688046) (lf 3293443) (lf 3293443))) (node (node (lf 156136825323532) (lf 1117002671837872200) (lf 891820483057057840) (lf 156136825323532)) (node (lf 565315) (lf 8265105211006091182126) (lf 565315) (lf 565315)) (node (lf 66528037642281) (lf 1130531059214909452) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424567) (lf 130851011411976) (lf 3424567) (lf 3424567))) (node (node (lf 15772016811) (lf 1144052852273938499) (lf 1107994367903793222) (lf 15772016811)) (node (lf 630859) (lf 8265006136212335362102) (lf 630859) (lf 630859)) (node (lf 1144046262788374758) (lf 138001058660388) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3178857) (lf 118759604994062) (lf 3178857) (lf 3178857)))) (node (node (node (lf 10000375941) (lf 1008913530458210348) (lf 747680004737122326) (lf 10000375941)) (node (lf 6936804533563976614036) (lf 1144052852273938472) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 136904298930377) (lf 1144024264971288648) (lf 136904298930377) (lf 136904298930377)) (node (lf 206716307161204) (lf 13154607172) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1155209) (lf 100066497560630) (lf 8560172045895129923620) (lf 1155209)) (node (lf 2056347) (lf 7084360467899201519662) (lf 2056347) (lf 2056347)) (node (lf 1990891) (lf 1130480481410842632) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 7231790284410349322248) (lf 3244301) (lf 3244301))) (node (node (lf 417827) (lf 1135019269370642508) (lf 1769520) (lf 417827)) (node (lf 125907571875973) (lf 819754093865517108) (lf 125907571875973) (lf 125907571875973)) (node (lf 9150666052579048063176) (lf 85221681266702) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3227973) (lf 9395634188) (lf 3227973) (lf 3227973))) (node (node (lf 1433647) (lf 95663149137960) (lf 15570108496) (lf 1433647)) (node (lf 13758931085) (lf 963870381587464246) (lf 13758931085) (lf 13758931085)) (node (lf 16175186152) (lf 1130511269750145062) (lf 16175186152) (lf 16175186152)) (node (lf 3449251) (lf 675621311187435540) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764917767) (lf 900815587817930787) (lf 882806692101259286) (lf 4764917767)) (node (lf 105015777091735) (lf 8264952087519248678956) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827019) (lf 1144026463994544204) (lf 1827019) (lf 1827019)) (node (lf 1121531563521802424) (lf 13288562758) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5704687637) (lf 900825483422752832) (lf 1044926379994775590) (lf 5704687637)) (node (lf 12685058221) (lf 8855256906177794457646) (lf 12685058221) (lf 12685058221)) (node (lf 15638241477) (lf 85221278613512) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 747672310303211528) (lf 3490079) (lf 3490079))) (node (node (lf 1026919682161262724) (lf 139648916504660) (lf 14497022032) (lf 1026919682161262724)) (node (lf 8486466154191170060422) (lf 8265042163909842763828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15772262573) (lf 138001058529300) (lf 15772262573) (lf 15772262573)) (node (lf 3539279) (lf 81373390077966) (lf 3539279) (lf 3539279))) (node (node (lf 131404458746023) (lf 100061195714600) (lf 131404458746023) (lf 131404458746023)) (node (lf 7583965257) (lf 9372026953419035902006) (lf 7583965257) (lf 7583965257)) (node (lf 68727329300533) (lf 16845684774) (lf 68727329300533) (lf 68727329300533)) (node (lf 3539327) (lf 747678907372978196) (lf 3539327) (lf 3539327)))) (node (node (node (lf 9740205152082650513412) (lf 1135014320159031342) (lf 118757322784790) (lf 9740205152082650513412)) (node (lf 106115288719541) (lf 8265006130714777223212) (lf 106115288719541) (lf 106115288719541)) (node (lf 761941) (lf 1144031961552699476) (lf 761941) (lf 761941)) (node (lf 1139548161054572732) (lf 138004280311912) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 118209782145171) (lf 1135012670153392192) (lf 1098969576328790054) (lf 118209782145171)) (node (lf 12953575599) (lf 8855337970971087274030) (lf 12953575599) (lf 12953575599)) (node (lf 7986798663) (lf 1130484879725854732) (lf 7986798663) (lf 7986798663)) (node (lf 3457327) (lf 7305793433487435923464) (lf 3457327) (lf 3457327))) (node (node (lf 26940786663461) (lf 1117015860944044099) (lf 9076689904751377694788) (lf 26940786663461)) (node (lf 128106595147973) (lf 8855401024664405458996) (lf 128106595147973) (lf 128106595147973)) (node (lf 1135039062795190444) (lf 101165472858134) (lf 1135039062795190444) (lf 1135039062795190444)) (node (lf 3440987) (lf 9002749776382260445198) (lf 3440987) (lf 3440987))) (node (node (lf 62126769446957) (lf 109956800512040) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544308438262509879364) (lf 9298077853035035983936) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1135043461982748852) (lf 1269808) (lf 1135043461982748852) (lf 1135043461982748852)) (node (lf 5637693480) (lf 1071957876316946452) (lf 5637693480) (lf 5637693480)))))))
set_option maxRecDepth 524288 in
private def p35459 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9ac13782c08f7316f49a047998e561ee23a0c7c50f3212aa0bdc14302f51a863508740a69714241bf934989be15129a3c23b0bf54ca626f9328a68b15342bc534384ca05ea9a0c54d0b454cfe2de85050b454cf6205824b02114cee2de9250a6530c9c99453398b7a168a99bc6cd0db14cd60cf82c0a66704ec280824d02d54cc6284832907060d72994c04726514cbe09d850302d54cb62859276a6571e2c24c532987120d1a993c1c702d14c960df80b6a64700fc94c51ef8006004c8f753218006003c072531f8e7a1d1a98ec7870de5108e211841f08dd4ad60e48168886b0ca41c092b4886710cc22e8434a49b01d4926531b8b9213a4265531989d24ada98bc32723dd4c061269300a62b13fc208834ea6271e1c35b531180ca021213dc51300d20d7a13cc279055a09ea987c4dd0ca61512986c4dd0caa1512985c057010e0002980c13b26014c260df85a4a60f109c1af5305800e000c081530380060412980c4f700ba05aa97fc5c90c9618ca1acc32906b10926037835c848b09241528244a5fb4794096523780ea48da97dc42506b1042e22c8453060a1a3a083c10b001e041a2ffc61b24e117e60a0804102b115fe2ff84b10bf115ee2bf84af0af54be615582a30d211bee3d786faa5ef176c2ee8c0aa5eb13d429552f389d217da130c26125e3096c16052ef860609ca3d3c72b0f4d4bb62729226a5d7032407452e98a9a15f2973c583228518d62e485fa8c6318c425c8634a5cb050c0bec51502f94b8e17f9242a5c30c9c24383488e531f7c15087390e514b7e12892dd8fb21c7e3df871ea5b718bc3168271085d4b66133842e8f631f143d852d7828a066400f52d58022132a969c32100c20d3a968c21305814b3e15482bb03794b3602380e4a597050c28884caa593169c35852c7819e107c1fb52b186da4ac2962c07f0dcb1b943e286b2a5871e8c383c7b50e0d4b0629492bf82d24af62d3879e8ecb1e1c3b252bb8f861c0a958d2b100fe1f0c35847d38fa61f543b452b9832e078a3b6c7bf0ed94ade193838b256b00f41a352b3899619cc2e7846ea5630c8409d86ed0e8a05ac304834ea55f04e401684d302a54ab62828540a557000437187c30d291ef6164830e8d4f1a9c3de4335863e0cd2798c02d006a3cc2954c7c30e894a9e22d846d0781053e09c814ea54b078c2d152a3886e111294dc67325354a8618f84d106e20cd294fc6bf0dcd4a762d1819705814a6e2e5846ea533032407247358e6a126a94bc671092218ac34752958d1a09940f5529385e603d4096529185ee02c4097526b85d649aa947c2d50cf51cd618887910f261cd2946c6710602123c347850d05ba12242a680eca517123c944c67106021a42943c4150eea1b6a942c3e12507160c8e040ed8cde19fc2e484e30995039e073800701d94a060a0803b09d608e40af469b808e0d0a34cc0010d361a621b0c07306c149fe33886110d1e11742e9527d893a1a14362d1e30f1110ae3df86c486c30ca4215851306c149ee1838692a4f313842a152778286098c0bd52758b5e13c4296527389a6053a938c3050d1949be10d82c0a4db084c13a526b85960c42934c0150209499e3e1879e8d2719c43495265864e0504024801ea4c713941de8340a4c30dfc375525f89ca0ef41a447b3832e06f2350c6a10f65351e6a48d4708dd497692b87a0a4b713b40248344a4b31e1c3a052578f8a1b92918c22105111bae28492548d4b1a94375408d8236023236bd2310dad0d6e194835aa4ab0ca41ae439782860e5a926c32924990e5e0bd850b0a2e0e5a922d2450dad494e2c081e887a70f4c8f6c6a90db91abe35786d68ebb47b43ae52518a9a167a927c67102fa144428a8692a49b145c1ae524b8a2a05ea924c14302f903360668102a48f032408152458faa1e22921c19703d149061948360a47f48cc24e523d8652145c1b0523b8286145c0be46bf8f6a1afa3adc7d50eb548e62e485f48e33121c1e046ad8d5a1c6239ec7c50e7948de28b817a8ee31f543b852358d9a1e2a354c6a90eb91be63e586f88d5f1abc3c4849ca4671f243c552318faa1f1a3bbc7930eed1dd63538774a45f1d043c386e8a45b1c4c3df86ce8d1b19c4346522b8e7a1f143d052298bb60b4433c52278a9a15da912c7130f7e1f322a4c19703c9151e2a384ad0a91488e25c84bf0b3d488625684af0b3d487e35587cea43b143431747ad8d521eb28fec2d323f9486e8f187c6a41f0b3c907521984fa0ad40f65217828a051c16052158cd20bbc2c19215061d477e33491dea42b476c34251df8b06477a909c3a308dd484615381e4a3e3199c8f8520f8cce12142ed8678a41b47d4187520b8e5e1b363e586cca41347d4186520785be06f2388c7cb0e214816195832d08dd480e1f68414a40308bc8fc51ff8652143c039835ca3fb121433d51fb842647e60cb82df058147de2428120a3eb1f2439751f385d60ba456a51f1890a19e28f7c4e9068d1e5e37185a78f861bb22d2c5a5096e169a39bc6ad0e6d1a5e34b8797095547b63d787da8dff1ebc37f47c98f961f228f5c72d23d31f5436b51e7825e47963ee86df8f261b7a8f1c7d50fa547861528274a3bf0bbc34291dd8622476e3e987d50e591aae35586d2862b0f8424e4313862a0a4418951d9859204828ebc2ed025947561f083d918dd) (ReplayFast.packedGroup 6 0xe147b050bd892a04d284ed221255940de28284db0b7a15027c0c4db0a813d8686080691ec1191e26e85070c8e15027bfc30505813de691186369eef13941a44f758a1e49027b0c3c92482143c8654f558e4a1b2a792d2b10b664c5219cd0c7214e4a2c7bc80670faa42747b08f7700be0214010803d006e00e47ba8f251eaa0eb485e8f7b0a1640dc9878f731efe1bd426a83fd1f020ce498f8786a17b017c9d484111f024d0c7b9509d9ef2019c3ea9326a06f142c85e90b30dea4c347ea90cf219a10441fe8c349efb00bc9394f79a18e40dc9d1909d1eee3df47b98f790cb216f42a3537186360a94139509da18e0f1c84e535189aa0cda84ed037274643125d5c0f701ea2eaa81bcf832516429c86393a5206e0f1c84e931ca06f0f1c81b531d81ee2802946c1c702d14a2e9dc93b5218e4a2c9d18f77263a4a3432c93510a0a3df2946d3b91ee54a2e946928b00d24dc29dec4db0a894eee151827ca7734e94993d327218d4ed69da8f78a76f019c04253b5a18e4e941e390c0a767141c3278544a7632b5407e8afaa6cf141c3239366a75f086406853ada16a426c0c390a4a757129c19a53a9805e13d4939931f069d477e3b1873e8a5f07fc8ef452d8a5e129c29653a78b6628129d2c06906b54e8e03487ca9b4b368c6d2846ea4330c0c90c5383875a0cd2993c3c721894c767bb83651ee9429e988800700ca041284ed0c3213a061c853531ba4564a5298ad2bd252948a691490c306e242ea96dd29509a200cc3d0873d066d4b068f4812ca56301640e384f702d11d963b287a4a52b1344294528f8a1e0d7a946cf7b06d63dda945cf7b06e23dd293ac133088d1d263a4932ea3c3478418d5273875a4a82927c6630b921982914c36b06ca42fa7bec3c7078a3df28fec51102f11f5628b835e8f9714241af47c58a024ac23e1c47909351efe28a92da8f6f0c1494a47b589ee4b023d7c4f724e91eae0a1924e8f53013c9c1479b80a64c9a3c9c32726351e46030931c8f0f0c8498a4785827249ca3c1c667251d1e06946928a82a704e40a9414d827205320a8c13902a10cce18f833286730c7c19c416d827605b20b3c13b02cd0d3e190834e82d304ec0b446878cd21a1a341c6690d051dfe33391fc8e73199c91446798cce19e233dc6670cf51a1633486848dc31ce437046d58e721b52364c7390d911c8e3c987228e571e4c3c846a38e561a8a35cc72b0d711a7e3c3869e8a971ebc2a547578f5e1d5a3a8c7af0ea11c4e3df87128e1b1f2c386470b8f961c2a3a9c7cb0ea51c963ea87248e371f5438d469d8f561a723bec7ab0f6d1d8e3da87628d7b1f1435e46958f861a522a5c7a90a9512ae3cd84aa88a31e14228477b8efe11423b3c78108a11c963bd84508e471e0c228470d8efa11421f7c76707dd0a8639282a08e171c8c15042118e1a084234ec70b0421000634e80008d2b1a54000469f8d3e0002351c6a300014e8625f8576a73f143c1ac532f80c24cba124c32904914b1e19692c6a5f3123c97c4f3180623cc234dc3270d35498e1939262a4bf0c9c92f52798a1649e2068c11901a1174e33985d2834305140d0468b8ce21a2a347c6710d1d1a46338869082f3050c0bc4177828605da1d3c32b074d05860a0816082bf05040af415b8282056a0aec14102b905d60a1817486870c9c1a14349864e0d2233fc66f0cfd0d7e194835e843f051c10f43f7865a0fda0acc14102b14e7616b91f086830c9c1a0524b80e2492a996c07126594a5e1829296a47701d491d525b864e496a9cdc2b5055e09d29ccc38124a94e5e2899254a72b00f41c08084a67b01a492a52c1830e4b02933c06923f7143c92a427b870a0ca4212827a8e8b15342ba416b89ea05ac93392f4868b13941a24727860647ea369c6d305421e4c39346f580ce4d0a376c72b0de905ae09d83210dda1d140b5933d069d4afe12b82c0a4eb061c09d927503924afa960c13b039216bc9605393a57a14a29c8c03d07164c42925c14304e2492a9c7c2650ca20a329c6c14304ca14540bb534382864d0a97dc51325f51dae3e5876aa68f192c9a3538ba4160c2a97fc51504ca4bfa19bc31f066d4e2632b8444a70f04ec0b5538585c20b020bec071028609c40be5237828648da95ac13b256948de1319236a70713dc993538180de49029bfc4d109e216bc29453478b9213a49a353438a2a4d0a9bec04725314dee3d286b78f0e1adc03f537980ea48f29bbd22b25e91e9e35c87a70a514dd63d386b88e131adc10387870e111e7637a84ab0e561e72983c073260d0d76284832906c60d729b9d35b0a854dc601e8084a6df4aec103536d816e06fc103536b80720212390c7d50e420a82985c0c500564c2a993c13b030a4c9a9b4c07f0a060c8435c86b70e561e1c3a586f3069e03e499753678b9218b29b2c4db0a9a16f42bc5363897e168a9b0c3290a120e1c1ae535f828648da3ccc60f0f321bd29aec2db03794c2e281806102760c840e3930b0d461a7c39587870e961bcc1a780fd02d90d1e1938346a6b712bc2d153598a0e15029abc2b503c54aee95d86eca6ab13742a25353854e078a9a8c38d26910d16193804306894c1e284832907064c1a9a7c4bb097a007a98ec321049a4c549978749a63a1d229a6c32909b6010c1bf8345877e0d122e6c611099509be2e682c084d7)) (q (ReplayFast.packedGroup 6 0x36f40c89548aa97081c0df95270181552602984f727cd551e1b1837728463932aa2ce4906da398aaa1c11b2a83078405b553f80f20302a9ec0bd03d154ee92b8704aa7335840868d811c0654de1319304aa6b098c7035533823204346ce8d7704c6040a663ccc7199606440bc850b1b5154c667d810d1a0154be0e58206aa5b02dc6a3552b8a1605e227ec1c909fa014c10392bb02d154a6a9481cb038e3742a94c46d08c6116c2348d330392351aa93c11b016d54966de81c71a71548e08c811b2a454f9e08d80b7037e4f9aa91c15d028212cc00f552185da0c3a415c119023620ac416801eaa3f54741c68ccbaa3e05fc0c58ccaaa3f36540c28cc6aa3b54740c681871b2954766d4817f1b99546e1938e3eaa3303dc09555178a2e01d4a0d55158472056aa89c097024554462cb9254aa1f155c2b184caaa1b0f6423a80970246511ca83550b8cea154c237550988f25172a83c475296d54162b08555099517ce2f585f30995540ea2786c50935540625c84ad0bf553fe1cd83930a124902a7ed235093553ee09794f9a48a126a8c2d1851e2a0da48cd54f786ca0dcc77954f58a9e0e9aa79c3ed080553be16381f129dd53c618381eb8c32124434741e783d60abc0f354ef832a06b2a76c3ed0e4953ae2cc94e2a9d34e6c0f254e78e6e1142a72c48f29c70c1c34841d78162163c0eb54e18a2a05da39cc4770e71537e1f980d0a9bb115421854c785f61834a6354db80da05d2a6cc51f23a5535e0ca80b103ad52cea5987cca9ab1614a69c2fb0d09534628f81fd2281533e166814b04595336273815ca8db034ca3654cb890219ea394c6690c0e083c3948682a993173c1fb54558c7e515434154c781fa531634391e50261494e0549252a9871c040eb54c189ce056aa5fc61b0d1d52f6385871d049d1c0636f87008453083c11454bb832a07cc0d6478389021e0aa5cc29f034a08a2912c5e1244952de1cf83b2a96b17bc33f54b38eda100a977c16f25dd473e2bf91cea963189431494af8aca52b62ac84caa9570bbc34154578fa2515aa54c2d10bc219e23e9c3ed0c0a100c3e98682a90b1224171848f060a1a3c348855d2909528e04f94a2a94f065c18381e8a94b0beca3d54a38136007aa50c6210861527e1098242a93b065c05b549b878252662728346a413482433c46ad84561ab43b75497861a47d433d549585c6524e244867ea9230e7c1d7548f8a3e190a912c2d1244a19e2a46c71f0db5522e2888176a913166418381e5290f01b40f454858a1a03b2a41d1e30d0952060c090dea8ff05bc05a81e2a8fb1b543b747c18e6e1f02a3dc5830d0951e63028682a8df147ca375477816204c2a3ac1bd28e7139c0af547185ae121433d546f83ee445aa36c5d5048551ae1cf83d4a8d31cac24b4f798a1a3de2a33c2fb23ce1a0aa32c50d0c59518e94d85faa8c3163c342545f8c0e183464d545d81b60482912d22504551d76342875d07a9516e23e94598bb219e2a2bc5d92739515635387d88e471c8c3ee54538eda0ffaa28c2ff03d1513e17a86070d0551361118720a8970b3423d809701c20492a24c50b02ed18f631e86a70f99043ea21810ea88f1d5c36847778eee1f72a22c3a708dd510e36686c2a88306f40cd8574a87f01140ac543d81de180413b543b89c2056aa1cc0b1138950de039835aa7af13649eb543589c250ce01d815ca863140c0b453858bf617d41099384a85f4b149eb542d80d60412a15c0f9265d50a601392c528210a8627b805327524e1c10782f103ae1bfc150542789ee134c2d98528a84b123c347542380de47ea9d1c23701cd4d4606d89ce8def0ff49a846b78d6e1bca0e8c06d27450736269802709ee013c35986b124ae169c3c281510f524ea49c3820f059a07340e887210dee06b2993d257264d4d8e25c9362a8431384956540189da5002a0fc6f306c61ada372c6e502a14fde02293f6a64f4c9c0a8541d80820302a0dc4ed00924f02a0cc1790e4e05ea93bc07124ed08f602284eb047a057aa0bc043068550561be8346a82713a41a4442988524902a08c4d327ad503e2768049069150363838206a81713d41b780270f4f134c3d35409897e12bc2fd53c589a613c42d793c527ad501e0119405809e01faa01c42706fa1f52a00c049068d1e9e3d3807e8843108420d846ea7ff0ea419a53fd81924fee11b80e2a62f011c98b53f9866e0cd423d83ed07661d5c3b352b589fa4ad29fbc4e127eb08dc0af53f387524fc626c8334a70713649c153ef842609da9f6c7430d7201fa9f5c04327d3137c1a353e780fe4f969648168a7c7142432c83830a894f8632c8540a7bf01c49e153dd8a2e05e29edc5b306d614a29ecc6950d771aec04c53d7805a06a40a753d5871e00ec98853d389d6057a9e8c213060609da961c207258614b29e7c45308614f3601d8084a79712b40ae53c9830e071c4dd53c789c205729e2d2570f4214a29e1c50b09c24f060bd817902be1c9c0ae53bf89da057a9dcc4ed02b94d860349360a76b00ec0ac4f2589ee3c929d4c4f7031205a29bbc4d126ee3df29d1c1e123f94c6e98d8f7ca64f0884073531f8bce132a98ac6d502454a2e17e831aa4e7126c386878aa19f14540bc50cd833e132a865c4e30cc5430613181069f0712dc2ba43399f060ce47b0c3c7218d0ce68638339218a) (q (ReplayFast.packedGroup 6 0x1fc35a8707078e0f6c9b68d4486bb30c41ae926119ce566c08d81190652050c00f80471ad604346c494031cf9566e6ff8c3124c2399c6738d1d02360464194835d0286007c0108e2f270636a40228d6b2a8248dc7095541821a36229c1c37327065502accc5e70ba554c60a1879aa4c3136c1ae846308d24984a98923727c64d0c21894ff0f95563e71583731cc554c6375838328530aa4158831b19c7116c23186f1894a04d21aec35d0de2136c66993e319c51e6e26d82b708d2153481b84cb0caa193c2e9435d8de2136c6ff835d030a36e49f18dc886bb37fc378850906ba3414029879b2852560403f86b10b4e4ad4690958f07063462a14c79b06ba34140298dff0de2046408d926506fe50a4ab88d21259301fc96492b48f370d7468b86f106e6344468c9329260e54c21aec6f106ba1e6aacbc10d1b15565673583731c65563e26d85bd0a851e6e6ff86f10a12136c194846d05760aa422d879b0782563c2a685bd0af215d40de8141099640dcac9c5e70cfd563e011958f00a601fc35885a7256a4cc4740558fab1e046c08c83290282007c02295919aae04346bc93071b91563e011958f1b8a36f46ca93d7270748bc9c1558f8046014c03f86b30d62495c2d392b51b564f5c719555b9b8a36f46ca83ad03522a223cdd2610de30d2c6188dff0232046c68e8ce71cce3734011818500a61bc4747879b1c5e49946d480c12a8e50bc25393e68f37014c0c28023075a0dcc03f86b30d621cf42d38335094e1e6c0b4955b1a891bc602981850046046408d85b103924ad437886f30e0e4c4c103807f03520dcc6d492651c5d562ea9b8d88ab1337446e09587879e34caac2c1e52a4d560e26d82a908b6150c2a384b70ca619fc2ba5581804600a4688557f8caa150294fd29f013155f615482b70a161504a1d952302f617bc0228281048555de154845b2aa155c601380231a05552ea5f859eaa83062c9eb55358b4e1e6c6a254118c22167a618d41118620d8ca9a8cdf06d650a466d5535986250441b1837706de50a472254119862046408d941124ca335e66b837506ee389a66bccdf06e2335aa08cc311bfe33cc08c811b03220dd41bb836f1c4e398c68b8e6b218e391419385af035250443738707040e07246e281432806007c6c38047021a359a9d3ce8126fe38aa947cd4300a2559c6974d699b0654d40814c319bfe33cc0c88c311a32345c2d9957f2b06340c26980272b024c4c3d2852909de13ccabb9570986337fc679928f186255f4aa04c3188da116c08d8119251e49941e084e719e637fc6b48191186215342bc81a3274e561c35a87072a9655f62d98e76aa97552c6ff555b837e549a9d3c51b1cc60e6c9d34c3188da116c08d8119251e49941e08dff19e635a428d955b0b6655f4715839b075a30c2abecdff19e64a3caad85b32b1d556e08d811924ca398c7358e270b5e5622947cdff19e60644947955b2afa50449e295910dd2561498985b32b0e39aaabecdff19e64a3caad8d690322369c86385b32afa36ac278931b1b420df4502557d9bfe431c6d38cf3251e556c0c895870d661cf47be8da106fa50a6a1180c0a51f008c0c8811b09ea0154a14957c9ad337fc6798191023616ac94780231ad25504aad84f500aa502cabed0c7078a0f1c6d58d3127ce02dc0f08d94aab70644236846308b611a46d29429278a014c0278e511b82074469d55499c46502c6d055418046064428d846d0232116c08d926507820e54aad8e231c4e0f141e38e331a725504aa4555b8046556c72284f500aa55f2aadc3ad13f935a66798dff251e146c236811908b6046c194958b1cc656446d3814124ca007c71583c1073601141d6955b1ad156460c89429278a014c0278e811b92550c6a1558b9bfe33cc947851b2b1616faac7c3290232046c0a09265003e0114ac48d611b03559c0868d80ab1b12fc2be558986520644ac687a10e7a56247be810d2ace361aac6d37f252a13bc27995771d3d562e2d595850652008c0c881190236153428795870d664c4c39e87a51b62050427392652b12132c71f8f7d252a1bdc2798e6f0b9239caac4c11902360504932801f008a359c7be8d60ab0f008ca03807f00a60144ab38d792a8634baac2c19103525044a1486e7009e01443838207037e559ca938d2ea51f16ac0c88d191a2e55fc19495831a06134c01395810d664c4c39e92570f4a0544a138d05028656142948d1109e213cc1be8d212ae2109494755858b56064429686390442340c01384d30552116c19b937f252a177469084ef09e634942a6957101da15faac0c07f00a25602ac1c1912afe0ca408c811b0282007c0228cfb021a5606ab38d00aaff046408d8d132af613d402a92651a2200a4abed37b252955ee6818d1328170154a05557980c21ed2abbc425248155d60c69410a5ff109497f5573867a007aab8c1911a5236bca1493c500a6013c74f8dd92a86352aab7c055069d55b608c804501c955ae2a692caaad3060c6cc55678232109c082556589a2134c6f280491b31558e0aa81bcaac3063c6f093f51b31557e08c80e4aaa3554433f555d871a0d1a9a7c11902364d3aaadc0dd1855556625b857caaaf0e2432c8544aaab142c2a25553810e026254bc0dd152d554626e86530a7d553e02a811b016e0784682954d830a140c9f355499c5e) (ReplayFast.packedGroup 6 0xd7615482bb199606f473b80911bfe0ac40f1886106ba54a43f2951d105606a44d195750dd249644e78f7d2a49273e01e814c934735140e38dcc905736540e38d308fcb153499f435d9bfe218415882bb03c61f941548ccb037a02441ae84bd103a06a404b8da310c64e64953435d9cee37fc43082b10576078c3f282a9199606f4048846d0232116c08d92610782273c1ae8363003e20aca8e89a3035236841b88da8905711b4231845b08d220ac3758c30a4c3046408d8327007a007a4e7ce771bfe218415882bb03c61f941548ccb037a0244236811908c6116c234811b07820d7400f89cf2a3a49841c38c3198623702930d51d08da118c22d84690dd6556c618c17f1b49273e04189ba90c30ac415d81e30fca332c73b80911bfe344c6828cf71a0605fc0e383290232046c41587e7003d20ae236845b007a0f0404189bb07ae26f23f2ce770e121f9415d870908da30c41548ccb037a39dc0488dff08b6498443083c1139e0eb441592650352020c544482ba4f220aa430c2b10576078c9308119023600f49a7801f09862184a9493392a3a1f8c93cc1a924cb0f1c698486190c2547c3f3526186ca273c01e8363293139f615d82b12b0930c63848c30998f06a46d04c3189820aa415d8ccb037a12cc236845b064e0f042bc85ab1cee37fc15881e30fca30c4a9493652a3a331c6e68dbd09ea0dac98d4ccb9cee02446ff846d05760464158845b02360504932803b07824d3c00f835d0e12078c3f28c312a524d042d585bd198e0f1c6994cc78a06071c69c83651a8a061c98d4c3190ca0eb44e7c3c71a711f961e38cf68e1302f404846bd871e15121aec329012237fc6898e23075a02f41948dc105760ac40f18d3b038e2192199c0bd1a7d053608c811b0fc61f9400f4091812239da06bcd67021a361a048ccf3066602446ff8c3106ba035c1eb814d0e0a0eb468986bd12151c167118055078a0f1c7198d390a9a16f428285a303c255346de414d812233cc19983db07ae37fc1d48c3106ba035c23682bb02320aa423182b108b611a408d832724ca06f49b2890b0e123694728818b0352273c1e487051a76495c05b814d03ca050c00f80db008e358a384c46d08c6116c234811b00aa0f141e38dab1a8e062c0d480b700fe06fc384490b9216344a199c119023655c49329580812333cc6ff8c3106ba035c26d846d05760464154846308b611a408d809106c60db41b995451a26388c99492651ac606f46d2818b03520ccc4e78e510a9a16f428295770aed273e08d85b12a5e081c9928d3a8667008c382925701b60532048cdff18620d7406b84db0232046c0488d13066606140c58d051a0634349328d770b7a242e1e28d20866737fc08c811b0666340c9329581078a348435ec3c72a9e33da199c05509b60aec1548149004e06f403f86b30e7a4fc468883c51a4215342de93650aee39f468283c70a064f9c67b4091812237fc199818b05520aec0a481bd0232046c3f189a90fca269cab992a6866737fc618835d01ae11b415d82a908c6116c2348333037a369401184db078a36ac2a685bd26ca15dc9538e7d19950cce0488dff18620d7406b846d0232116c08d926507820ccc08d811902821af44d487fd003e01140aa93511ac51af60c28cc71b810cce08d811924ca02440118dff18620d7406b8055139e1d1c3a5873d0d7a1ae4aa9807f030a0f1472a833301ba55b44854e559c66395469c490b9216355c0e88d2c939f11b422d811b023249941e080911bfe30c41ae89cf01ad39560e88dbc939f273c72a846305620f141e392610a9a141481b864f0d1e16f42cf526188da0aec23182b108b611a408d81e52a59395608d811924ca136c99683c51aee16f4acb890a9aef142c93c85410cb20e4a4e7c0550046273c0c28db91caa1cfc35f8d769cab046c08c92651c060cd4253956f2ada102c6ae8105021a35fa6bbd5531a6e07441e28e16939f046c08c92651c06050403f89a90ffa1acc00f873d008a05541998d5d01c2273a048c0231bfe30c41ae80d709b611b408c845b0236068c0d480910d661ac439e92a91aee49941e09365023604649329523008a49841e28e071c46358ca8a86f71ca94986719890b1c2e1bdca8a8e9c9aef11b4231845b08d236946ce805519964cb49a18d770f0e36ba665c055199636541e3850327ce34c273ec3270a0a0464154845b0236050c965801f067a564c29f40919bfe30c41ae80d70122015402980511b82360c9968e06812337fc0d4802318620d7406b807f030a02446e08da3198f381c99693f7124b360c0868d6281230c846ff81850352046408d83c5078e02449328d951b56331c0f08d30812337fc0d481a318620d7406b846d08b60f049b28e330122242e6d58e1727ee35ba048c0230122037406a83330e76249434a40d788da046422d811b1a3a339c7338e4d00460db419080551cfa49840d48da9028249941e083951c5e242c4868091003e01146b580d70d6601fc0c2810d1b9a562c70940d78e7a1a6406b8332a4c334746738e671c9a39f41b6846d0232116c08d92611b52050493283c1072a2a24486801f008a05546b580db16b5498673e805506da008c08d818b078a01fca178e8f0d66129c35e95531a8a4f9c05b81e11b9939f602a836d0046046408d83ad1c5e49946d4818b0352)))) (q (q (ReplayFast.packedGroup 6 0x244034806700c63442378c09100c601a43c9420988da116c1e08469012201a40338063009a004c0d180ef08c60adc3cd93b3086e174c37885ab029a15641848133099611042778dc9298e54a410487030b4e05b41268e86a98f0244a01c06300d249666f692591a691bc6231845b2b06151c14286f0a7f700e40725327a64e1aca07dc0fb0d614f7608c811b028601d400f52c589b200d4254d2c5029d059e047953e81f704ec2d3816902ce12a407d8694a79306041bb84f70f4d4ec605a8090a45701bca934ce386da551a4edc06d016d273e292922b1ef9242e0c190c6829b0534671809100c633cc035806d00de0ac415b890b06c6273caa2490b99c60534048806d00de018c679806b015216ac4ed8ddd26de16fc26d85330a7a242a9cccded1cd64d9e95a8dc492170244026800302320aa423182b108b60adc09a828d051e1254252827d2aae10e407293672b02091c03f93c70d6a068c3b1890b1bda39ac5448dc49217242c6ce83ad07d14dbe23182b10d214db699f81851b8a0f146e0533f9bda0f146f44ddd9bfe06146ee4cc781fa4db24edc46305760ac40f282b708d24cfc26d93b30d2209f421b89db198e4d442c78ad515f64ec49b6c60d1b194d466fb81851ba1276e4dd8a0b13b628042c794c6a67f0aec15881e519ee26ec4f582eb05924c969489279a3d60c3a932c0b1137549866819259879248de1e38e509cdf01d49ee4e558e5e0c2a681c46d08c6116c2348d3f1a8e0f1469d4ce38122338c03380c099c70304231845b0de20244032814d05620adc04089cf8b7e136c32c93b304fa0a320a6c2bb056215342de80910006053467180c1026a019403380690102078c3c98d112932340c72a8d45139e399a72ace551a7e34bc69d836b2639395672a83c710c24c746c14e559b8a391471383672791340e23184691a05344672a8d111b82061c7264e559a8a061c6994d119a220f1c7334d11830e0f1c6e247939a6a37b41e38de8829b118c22d86f1012201b403580110006153415482b1056e05342728d112abe04d4a4c8349087e15ac146815d04fa1e4c1234d1185620adc143828f0ca209f20a6c09100d601bc2a6846308d202d409a814d1a0710dc21d850d051a4a5c2d4414d812216f4036806319e633dc2c0806300de0e54035806d0152118c15882b7088a194413e868f029933de67b8db50322373267bc185031237ca663cb0317e607d46da816517610536236845b078233dc6638d01029a4c7267bc9dd141e531c50b4cc79cee0eb471f4c7ba89e47949494c31aaf6347254bc06d01811e6e00880130a0a1e6a544c1c926de4ad23c9c50d0f25268e1d587249057136c2a146e78c3210b21aec119004a55c49fd8cfa866700d426c8a8927ad05366888d1d06ce344a048c35d0666144437380911cce20ac0bd409181220d740a192610dce389c19985110232118c234811b02f60534273803b02be007c1948e451c164d0c93b9281046e0a047398d87086e39bc6b384110c760ff463d414d8dce37fc1ae809102864984713846d08b60f0415d82a9037a268c863818d029a26a404189a7066226aa544d22f06691b9e048835d028649845448a970dce21861b583711c451b9e54b835d06661604048814324c2058c3738e23078e3952373c11b02320d740a18861003e12cc54b8dff151216cc199851102f206fc0bd81d10dce11b422d809124c20f041548463056211a41d68f7d0ffa1cfc0c687070ec60fa424a813506120c6c104934324ee09fc0d1843702c20ce2430ca971bfe2a241ae809102864984199851102f620ac0e886e705760aa401d81bd10c23df43a186a52aea34c41e38da2952f0d7404881430666144408c811b0652496400f48618076218491b8083134d2a261ae846d08b602440a1926107820ccc288817b105607446ff86e705760464154811b1c5e0eb45448329003e00ec01c81bd1b5235ac0d48a96951335144e7c3c71c9920ae288854d08c60ac441546e786ba0ccc288854d08c60ac40bd86e71a3a20ae2de954b206d1b9e6ff835d0666074467b851102f206fc04881430232046c373803b10551b9e0a192611a220dc42d98cf70232046c373882b803e0ca41e38d128dcf340c0c6814324c2344401a84d1007233ec68693431a5213cc94a92db0f421e8c1fe92570e0e349468c81510416195c1108309051d0cce618809106ba050c6ff8119023620ac4e78d171cd6399c2d7833306524f7400f81bf0076431c0c69575281a1b9a199c9cf1cd6024472283cf0665273e048835d05760ac4544803b269e273a544cdff01220d74618882b08da116c0a1926107820aec15481bd198e2a2428b925981064952544c46d08b60f0454452379c5e06346d04a89921636741d6808315120d941b88e4c9b3b388c1e28e32998f046408d801f096613042df85789057068c663882b1345331e01d95229057050c930886110560dc468e81a91b5120ae0a1926110c2046423184690236331c41583290a2e007c010803924b206a46ce92372686490492a8385086149666818d1d1a4233ec26c818d0b6613c496d937f0f42495c665c0e102a1331e1a5890b03520f146d54c3181220d7415d82b10a16273ea9e81789347345c0d490c690c3331c68847098c4209da1aec70906b920ae236846308b611a468981a91b49) (ReplayFast.packedGroup 6 0x23c0a6846d08c6116c234811b0e7a495c6908d0525420ea405381a303721e143358da49a431394684c3bf069134160a695491c46052465ec0bb078e347265cc54d013e0284020803f0086023c0a68cb90d6601fc02a805300a237046c195371c0d32e60a6925719723584aa48da10b56134c0a88579044a138c71b4cb9a4ae1cf40a684d1066e19ac6b18ccb1b4519ae268831f029a015427a807f0d624c4c95487a5069e3624335866d197204e434b4c31829a046c6f4805509ea30c403f86b326261cf492b87a5197a340405395650a5216ac93a4d0187520efc6f692a11bc932f60a681a303721e146cc4c31823634123d3c35d029a046461881431a12349465e8e5109e216bc3d3937f0f4a4c4c03f804d00a235a23d3c14d0232046c71183270086007c680804d0f4d32f6047814d0236015427a807f0d661ac4989873d24ae4aa43d2834f1b0e32f46c68d891c6634841df87851b3b068c0534d8989ea13449ed8d890669363665e84f5011e053402180411c6636ac26893f127b636261cf93f89b0f05342d783c526fe502c6be8043008255226becd290236029c0dc90c69a530efc7134d258286046408d80210052009c6908d01079e3474036801f064e0f147134d0188da118c22d8469023636946808e229a43046c7198d011b55347608d8d391a0234c2682c0211a0930c66188d09a67e37da682c029004e37946cc8d01877e06e40534ce380a6000c01093e6986330c41ae8ce31ca211b4231845b08d239ac1e380bb1a8d338e029814d023616bc95a87b515121bcc26881a3262601fc01080a7077e36747134c3186ba05346da8dc11ba216bca058d7f1b290d760488db92a7e01b41ae8c311b8237441e28dc498630534048953f00da0d746dc8ddd186201ac6719581004600946848d131a02348467d9579099e34349a38d2499c70244026814d00fe1ac42d393a919c6072499f4ce3812201340a684f700fe1ac42d3938704964aa4158806b08c639446c58e810f220d3c74f840b1c2e19443488630986302440268df31a3a3734747802325910d76618854d012254fc035806d1b72053467193b106ba39346e68d890f221e4c74a435d9b7254fc6718091009a000c0a68d050de64c4c1ae807e9a0b05346dc953f1862338c9d8854d012201ac03693410f2634146e08d8326023962682c0912a7e01ac036804d029a3404682802300fe1ac49548d290b6637146c387911ce534a66be87871bf9338e6718e6706de3912618c54d012254fc035806d1b7201346948c31016a3aa2618c5ab012236e4008801300f20534a8784cb09ca139c2b283951bba30c44d3809713f934a62d5814d0a1a34147268d131b82360c7228e5900460ddc35b93009a0b053468080231a0a37846e68d890f223a52682c4ef06de502c03f86b126264aa43d2852d0a5218e42678d051af2361c3e28d8c9a0b1e1c6d78ea51c3a08e4a804d019a3a34046828d2906de1e42754c09100063aa41aec02306ba3432754c14d012201346dc953f00da01ac72e8ea91bc237349b48d889d5312e42d5854d012201340a6846305620dbc27a807f26261e942d485290d1e133c2e48ea8a68703b423182b10d1d48fe26883349bbb37741b78de186da399a6eece4d06ee39126dcc09100f233da68bcdcd1ba24dfc6de4cf780de030207dcd3f1b0e345c6e28cf70046021c0e380fa99ef01fca03835c841348fc33d414d829a08246ee84e71afe0244001879b02be08dc67b80711b720644aa08d6a9b7305341048cf71bba35fc04880711b7137766ee8df3031e36626eec191031636a2104c20919e536e60a68d7d1be6063c6cc84e71afe02440019561021a356a3cdce13032237820a6d3431afe02441048cf3029a2a5c6dc414d9bba136c9a18d7f0122000c0af820919e6118c158879b26b2193c9d9930b26a20534348827f0c620d4c9b64ddd9bba08249a18d7f19e60244038807300d636e43cd93512b12061469a83cf1bd137761048cf32852142c6ee5429a68635fc0488003278e136c0af8013041233cc0a082b708d2521ca14879b0472174c26585590a820a046ee82bb056201b40f481769b7336e40c28de0a90f4d0c6bf809100064f1c26d815f0026082467982b1056e521c13b8ddd0026136c15d82b1056e11a4036817703d2153481b92cb0ca6174aa43c14109b60adc23482390cb2174ca5685409aff01046bf5343841233cc6d8818b1bfd4c2e15d82b1271a521c9a14d7f89ce06e40ae4209841201947434209841200e4aaf4d3781023a1a104d52309b60824a8e9525071e0214031806700d202fc95b86f11aba382c69b8db91c0e34347018365261635faa92c2091c1d548ea9182091c25548e10495231bc2061c6dc552380ce3a1aa8fc0b9012108261048e8700c6019c03480651af235f46978d83030e36243cd83cf1b154d66327935884130824a8ec003006e0242a01c0e5048d49d6154845b0af615e4271867e9a23046408d84c10986007a104c20901de118c15882b708d23a1c031806700d2344426d94032a3a0e3c32c93b304fa10dc93a828caa3b03bc2318469085e37240bf8338a8071e6ca0154c780c64962743c0bf01213446a8e8df32ad236d2104c4e702be05740dc820901220204a4c47938a1a168a104c1b901224a0427381410f26020410447938de2)) (q (ReplayFast.packedGroup 6 0x8426d814d05760ac408d86e90f6a01fc359873d0b4602ec0f192cb0e0a029cabe83a92a364fc47b08d308e0b1e140d181b9064e37fc0e68db100aa05341a592c50e0a389a3dac01325a91ba628285bd0a9a131426386e88f531534154845b26851e160e680210f0a024400884db0a0a004c2a684cb0b7a0adc23490370f52174c2f485e702be4b3c2bb47a98022136c28280130a9a132c2de94108f0b05346ff878508da118c22d84690f52351c1e38e6a8f530f141e78d3e8f0b015403f86b10b4e02440368785078a4d9a3c2c05500fe1ac4954809100da1e141a7806b0b4e3744a158d8a8f0b13ec2818dd08c6b004400984db0a9a16f428284cb0a7e167c23182b10c221a3a052c3a91b3900866ff8003039a0aec15880210a16029431a81e902f118d6001835d81760242052c1cd0042142c001809109b615342de80a4804300841ae80030122073426d8785000637046e88e7d2b0d00861ae80030122073426d814d0c6a00843c2c54d0b7a1414052c0a50a9a002400586e98552116c9a1859e8043058c01080031cfa340c029816300fe1ac42d392b5246e4e6231ac0030122010c253c4a706d20dcc72244a79c460db4713435d800602440e686352662142401f804300060d74021958f00a60104010814d00fe1acc358873d0b4e4ad425383351b4e3a041d492c503464d92253c041029a129c26c81691b5606fc004800b09b60aa422d854d0b7a16849a180a58aea02942bb435d86ba358231ac1cd0c6a1ba47078469000614240058463265a54c4985843124791ba600193308c6b07340018091007e56421aecd811c55073603c835d039a0d8c1a28cd7039a0d741b183451c5e0dcc73341cd86ba05340e68df3041638bc01486e91b9a1e1472686350a06014c03f8ce32a6a1ac231ac1cd0dd23734029835d0c6a35fc6d44785839a1ba46e6805306ba37cc1058e2f0052053408d8785000601bc31a8d4500fe36a435986b103721cf42d380a7251a0ea49d54785865207341ae811902361e146d487a78282010400f478586ba1ba40e68dcd029a014c1058e2f005201fc35992570e7a136431a833702a200fc06f8d6a8dd307341ae86e906524f743c28e1300a2562a3c2c1cd06ba082c71786e906524f740208da909b200fc6b580750052053403f86b30e7a495c3c283368dd3393473380bb0cd70f1c6a24635841638bc26c8029029a046c03f92c50d66068c39e93ff014d082e27280431a1107361ae811b039a082c0108029004e3412105c1cd0cd60d7410586350dd20ca49ee80431c4d18d60a6804d00ea18d2105c1cd0cd6053410587a7009a18d60378ded0c6a37123d3c20b039a1ba66e280531bda053427b93e70c6b34fc35b87a88543014c3da420b86ba19ac19493dd007e07346b3814d0cd60d7426881cd04161acc39e9257066e01d419493dd008213443c2420b86524f7401f804109a230c403a807f0416550c735937f1bd9082e0278d3e839b19ac1ae814d0f4e1ba40018043007e01040e682a10b6618d4aa1953909a230c49bf92950a5a36ac6b784f30c723a7c70b826525ca06fc65c873f0e861c1c352820b02a20c249184cb9a6fe1bdc74e92ff274d30c600187a10f4a1cf492b9313066e01fc02887851aa254dc6ae4785999654ca31ac5b30086010401f8329029a18d46d08d611a72134c027807f0d664c4c92b87a502a214a411284f309e238dc71d87851c6518d62d98003008200fc0a686350e861cf435c87a100fe4a54027805109e634bc6a58271260918d62d9814d0c6a1acc03f804f251d18d62688337029a495c31a87a5262601fc0278d31199634b231ad25709a20cdc0a692950a5a13cc31c8c311aaa35cc0a882210bba35c427186349863053494a84f326fe495c268833706521bdc6658dab1b5e36b43c2c54d0b92138c96542a186ba1e9c3748043008200fc0a68d991bca55946ad80bb1a6a013c03f86b30e7a495c6658336839b1ba400187a70cd605340e6807f00a601446bc95671b9107361ae86e9008200fc02180090f4e19ac047814d26261e9461882a100a60732150d3130f4a1acc39e8329029a36d46de8d171aae16cc2a6850f0dee4a546ea84f309c637642e484ca839b134c0a686b324ae05443c282cd26261e9435885a7284e4f249d48cbb0b5a06540e682a0986336846cc8d9509a216cc27b85288dd31e9c335832906ba053408c811b27ba1ba41d483bf186232e403f86b30d621cf42d38d01254236846de81410f52007c0378d1c9973046408d804d00a6007c0a08d9498630d743d386e90cd60ca49ee814d19720efc1d4814d0d664c4c39e87a51a024a84a138dbc8dd319ac19493dd0f4e0d740a6811b014e068c61887850dd24c4c65cc07f00a6013c05d8d329863046c05381b906524f740a68d991b2a16cc02984f700fe1ac498985a70f4a1ea49d4929518611e9e1ae80210052009c69087a6986334740df922a8f4f35fc6d0466b86ba05343d3854d186219ac0108029004e00946be85b319720efcaa48d6109ce06e40b082371c0532e608d8cb89a0b34a465cc0a70372358a335cd0519720534722805500fe1acc39e866b075248fc694466b829a015403f86b324ae1cf4047811b014e068c0dc87850cd6358e7bb8da09a0b32e40a68d050d6601fc02a8d25809e02ec69d4d058b66) (q (ReplayFast.packedGroup 6 0x37f6a778df78df61b426f9c07102f137b62fa82429bd30bb493c8cc69bcb47ac0974de1895a4d6a6eec08f10c1376615a82a7057636aa6eac2b5054e09026e8c0f71791373610b85d29b930904121804502b925e64bc897d0995371610a801e9b830b7c8fc9217042e132a6ded29105ee530a6dcc42b022935e63148d789b6b362c001803d24820e626d8c1e51b5207a26d7c3a1074606826d6c043073536ae90b90cd058136a6036817a9b4f482c1894da5842e0b026d1c32706520e426d0c4b1095a18ca6cec2c1242e066c26547ab80e21eaa6ccd279252536568f5830a921743fc48591ba9b1b173c2654d8b87360e4403492409b13019c0ba4d87832e0b7c01092010379360e14f81d49b0308bc1604d7d8b3a132a6bcc625099535ce39b830e9ae30bb40974d6f81fa04b26b5c6150c3e132a6b4c5930b2e132a6b3c18b285d358e334927c997b0bfc65e4d5b85a654326abc2cd297135561b593769a9b13d49ed4d4b86e24c6a6a3c3711e4914ae267852a8dd3135c3744d45804e4e0a6a1c50b2afd34fe1ec95069a77137caab4d39859e517269bc18d278934d60c7940a8cdb016494643ef864a0fba108c13f0421152e336854a8d3b04fc34e4d3385a63432430c2d710c134c601a93f09a5f0184a184d2d89d6545237bc47d295100ce01986f68853143c2144d29808e5052692c4e102bd34860c392b09a3b0ca497d478780be1e1a68dc32927b9346602493b88fab01d43ea4d1385f647a48f18d129a2f529436283149a2733dc096860101de10c2688c47507ce1272686c4832a253426241938b2a253416241830f2416544a680c479059e126c91a950899f7496c1a281bc99ef0bec3414ceb85ae121436687c9024251b49ce4ce788fa037416b812099c7185430f950e99b7123c182868e99af121c2524ccf9a3634642374ccba50e04b2663c0f7025932f6908831a997719a424e927d0f1216048f492e3015204ba65cc49b0d8a1a0a618c39f08f61142492c2cb28b5218624281229057011ca4c47b9860e166434645cd8c2e17323dac2e906150ef61db83bd08dd0956271956a84a7095414c82528f530f4c09547a7808e0d223c2c5070c9a1512382c11902361e9a378c54d0a1e167a295c4f30c7614aa374c22502a11ade21e86608cd70ff411289d0894f47bc92a4169a72605a2027c06b016d00860108cf3009e018ca8f404f809e3a1c0348e491a860f1c731404f8d6e013c0348e86809f1adc743804f094e053415d82b100ce018c0f1866b1c8a34ec93281cd10c119ae0318d4d029a129c02782b100ce0aec03181e324ca0d9c1b58e27039b139495b404f809e39340108ce71cce073474344a79a6e1ada0e6c0630cd5013e0278021071e33ca07dc50b27c1013e26d804f01f6142c2a140fb809e136c07d85050a8503ee02784db0042053415d846305620adc23481e501f6073435b806300ca54a441585470a0e19643498275086e129a35bc02119e518d601a84d9029d073601081cc81f7333ca638091006e4d3c2a1404f8042053415d846305620adc23485bd0d22013c285850703ca03ec0488cf300c6019421b827d094e54a492c44a79396270466389b681f716f401080fa809f16f4010804f039b03ec048404f8b7a008402780fb817e336c66f83c519d5013e2de82b108c61a4426d8021029a33cc03180670de254a415880670576018c0f180650a8a272c326865905620aec0f182a9056e09cc18d8135136e10ec66389c08043013c0109545009e00841b181cd00f2129c1a293290122030403580d706da2492052c3cf1c89008603c802119ee0242010c0bb065200849ee81cd05760ac40f186b7009e0d8c1a295951cee0dcc1e48d38809f1c146ff8021029a03ec0278e450c6a35fc6d180270dd239442d88785014a388a3c2c143029a046408d8327077e007c053804d00da068c03f8d3b0d6a072ca0646e9809e1c140e680fb0c6a35fc6d1850b0286008426d814d0a9a16f40528e23064e0efc26586e90ae9029669280a48c6b03ec6bf804f0e0a37040298dff01f607340a68da3004e01fc35885a7256a39442a685bd0a0a02ec15d82b125490296013807f0d661cf408d92c5014a4fc2027c0fb01760ca401093dd0c6a014c0278d328c6b0ac4194802127ba0aec0f18dff023604643c2801f0282344407d81cd269a14240a693390c691e1607d81cd269a0ca401093dd1bfe053415d82b1009a01bc0f186b71afe18d235bc5090f7118d63c286351c4e4e6401486b68f0b046c6d58e33004e4b1403f81a30d66029c39e93f28c6b046c2d886350346029c1d48785256a1bcc989807f079200a469c47859b2a36f401393ed27e118d65448d95258a36f207dc079012233dc0a680211bfe1c1404880fb0c6a01340088013039a136c03c8d13004601fc35885a7018201b46e092b51ca215342de85050f0903ee02680131c8a4f74039806f01f6382a31ac09100f21ed467b8091009a1c146ff81cd029a344c31a802300fe1ac42d387a88f6b4a9c38281cd06fe39723d4c04d1ca24ad46e0806d24c11c160e68705004600943d4957119f64fdc68647a980421c1401380291afe32f486347858b3e1ea42ba47058e0a1e141a580bb1a0649841e78e6a8e0b1e140e684db0a9a16f43828575014615da382c1cd0a0a16f42a6878500aa) (ReplayFast.packedGroup 6 0x65c1818e22ab57510c99b8d6ea41734cc905935aa3bb0bbc8ee9478ab53131425985faab4f0a8c3474d0d812e3432ad2c0f705ee565a3edc2f7198d07560f781d48b6f16dc3ed4d83a5261b7437f858503ee05946c1959483ab06540ea55a3829607f47e855a1829607f4856543fa87e3f9aacfc0e71fa5567610780db284e56540c0957aa8530384a149442a84f083c16780db2526509c113559585f603d4aca471b82261b04361871b0d9a09441498eecab3703dcacbd351198d50362ee940cab2b4eac94946fd8b0a083c17a866903e6556c0ca87d70db21bf2ac9d21b0cf555b6242940b0efd1bf637e86872ada0752ac8c20f2ab5563e160825703c5562e26d84e30cb9374607a8dd0ab13136c913557d89d617daaa2d57d2a8a2e2aabec5db2af9561e27585fcab0b099c1444d8da40a36342375583828e006c008810504f9543607a950cab0306248704f1583063c529ccc2f527315236181948caaff28bc0a58aaeaafb17645b9557b85ea03d4972d2e5025955e63108104aaef0b74a91c2fd2a4555ce107940caae3074c870556d849a04b2ab3c6132acd55a6309861d295d559e30e950eaacb070412752b38a264acaab0c0df29e5396694986070db61c7c72c555f85e60bec5ec555b832a0b343854e59841e3962985c2fb261651e237cc7110455088e37c870b044606aaaabc2e32b25553e17182c0aa9b0e843c9554b837a1534aa4c4e70ae95036167940d2885551e04583a6aa8b17746425543859e1c3c38b87210d56113469c5541a45a34e2369c20f0da554fe16780db2a7350a469c5537a87a1cbaa43c2ff290d54d617d8d98a7670bbc9d9553387ea174aa98c3f501a154b678b9021021a4212a94d1e923c6388aa93d443243e1bdaa92d2c51a71548e141831aa977548ca5d8b2ea81b0384a0655238b1e160c594551f8fae1b3469c551d85de0c3aa8dc0f7022538ee1828e3aa63f122c33f855b0ada4c7aa8ac509099552ee2c38caa9bef0a9413b4d0da97637dc6865513841e1b4c68651e185fa186c8f0550d85e61c6c8f4824f0252058c05481e2a69f4d3c3675507834a1c82a36d46d28b953be03c8116a98f0bb418554c3837a52fe27394a8a973086416054ad831e445aa54c03b02bd52368f491e31c560ad47115487832e50f43eb86d91c45043e06d810ea90316948b9546d8daa1f44907545d890a34e2a2bc50b1b51510e167847f01c20482912c48501c24892a1ec2d71c1f12147074e2385f6388aa18c6cb1a7135be1798d6e8a87185c2a1542f85ea51eaa15c6cd02414efe02493bea8531b3c3898226a84f1c4c36d5415829642e2a08c2ff06355036916822aa8171f3c3558d38a463121416b923110c100fe020803f047d501ea038caf0c123262a03c6070c1a32529ffc2ef28f535f62cd8d7ca7f34a649d353f38486011412053f185f604b29f6c2fb025d25f64c6858312f94f9e1b18d30a7c312e42a053dda3d64a4a9edc35107314f262c080a903cd4f1625f84b70c654ee628a8632a7671f7c34245b78f5a16da9d8c4910d254eaea46824ea753534c17d91e6a74f08fc9a1815ca73b29bc55a8c7b15614e663068686a66b19d499a539389b615049c1c4b70aed4dfe9bb807103c536963398da4a6ef07a40f1936d8a2205ea34bc2e12969175e2eb8696a6d305947ed536787e611ba9adc2c706214d4636d934f8856044a9a6c7c70cf538ae17d91e923c638aa9a3c305297d4d0e11f84eb04854cfe0ca92d4a673120433c53318482139c6e452e5a5ca1b6a98dc7dd0d0d36be6d782c0a6171f7436f8cc6835b37dc0d652ff80d6040a97ec53d0cc54bee23f80dd08114b9621581109e4b037479252dd85e20be45ec52d58b0e36f2967c6ab0fb94b26180831aa4631b5491852c5a4160c3a957c60921570fb46655099a886045a776c47f255d3b3676690ab29023bb2766cecd0312063c84c52b188fe0b24957c0dd02414aae031806703c548ae0d982409db33bbc8708181215908be16f822f24553b3676681831db14a9e06e94f2a54b0d24a07804303794a3e25d84c10b3d3a7616f81551d394a36005801d01c94a1e2858540a4fb06440c290e89b7336e436d51f785ae47da93ac5310cc1499607a8f6ca4b30fc430985e91b99494e17d92fd29a5334e78e818d1dad1e6e3cd8cd29e170d9c7854e7385f639ca91fcee51dde061c78e523d9dde3fd4086905ca46f47a49494e1d85ae121470e52318fa219e2915c1b3058148462fa8240a403019408151d1856a06f2726ce4d1dc943fe22191d09c8b4b7472250cf8a2a01b40bc50cd8a824ab4283868c9ec3141c3174f2585ae47dc36a94569d530fdc237410f85ae043c8fb4ea58d56339a74fc06502113a7601b81bc9ce7065c0f1854901521604739812e9d2b522ca70868c9d1f019c8674e8783d2078c2888e8180ce05ea73ec51f22e139ce8f294d29ccf4abc01692aa9cb303d41284e51a9c248ec0ba80710865393676b81831e393926174830e9c8b03e430682529ae735cc5eb4e3b8c561a4a71bc50d0c6d38ce2ce927a9c5f186c085867e9ae728cc0b28b2c8fbf35cc3ef4e2b99ee50f40964e27828e3712711d4d324a604ba70ec67b243e218270bc67503360b02709c2df02ae17c412046d78dae19e2707c7c90cf5381e08c821523f1380e090921f2739))))) (q (q (q (ReplayFast.packedGroup 6 0x5004b1f4cc188d611646bf83c080c73314031804d002619d433981411c9638a46608e471a7a393c27084cb0a0a38b2660ccc5009a392c7148cc100ca019c031801306c619d4339846108ce050467084e10996381425687850a624a8a725ccc5009a0d8c68c925b05660af4031806703c619c42b585a51c0a38e67238d3d1c5b0f247294e0585660af40f186710b4a38146a08d49878a3522702c6710b4a0f3c1e38e6c99c338c41b28e68998b0d8c9e64cc19c5a392c1b28e648f3b4ff40a084ed1bae373c68c8df5030a59122c4cdd71b6d0d5e31c863b1c0a591c71c41eda80238d2026c04d06c65004721404d865219d415e846b0ce60afc23082b308b219c415c8141063e39d4268837509ce375c95984cb09de143c670804d00e601bc0348357198a09f40f68cc1199a33c4676824d03a604ec56d8ae502da1624305879c99c339d41ba836306e24f346704e75a7fa39d467483632a2b01a49e653fd82821384a8a4e7586e639a26edd24d04f9375e33a8673065257c26e3c5b30b5a37e26bdc6730ce214543164d598ce619c43288e749a9b1184193814109da116433a846b057e4acc6ed83771b9655f41be963d1bae356429580250f4a4c4c086807f1af60134b25479f9b8e55f46eb84cf06de01543cb8049078a35346e9879f0f4a143495493131bb61e1c03f8d7b004a4ff46ac564b884e0d6ab23c6730cde591ab1bc5b319c139d628984250c5939c63cb84ed064e05046f784cf1d09396e72b863b1cb537be6f783770a5216ccb1b4def8cea11ac15f846108b237bc7238e712566143c73a8e6d0c7616bc293557d8ce619bc11c86572af9561e339866f0472561a9bac52926ea588ab24c6b126264aa43d292d30a5a102c31c86309d4f13dc339866f0ce21ac498992a90f4a4b4c2d285ab0a5a14a431c8609099e3a9cb23c2392af91ae63a586b92c4559163cb850f1d22068c0298df5151216c473447498ce619c4316862f0816092c3a456438c0a3ab23a4c74925a5545633a86730652545271ec67508d60afc23084591c7a389419492b299ff008c0128cfeac8301cc213837d06b558fe7308e4306d233d2b1ec4ed1a5158ee21394369c5338a41b583711c4938a672383671c511c0e10387030e0e169c3d18d2f0a4e133c6eb5639817a34f2b1bc5ad1bd6143c6fc47978cea19cc0a0832709da132a336c4f509ee370a31ac50302fe19b43cb863482d30b7433f405980b2061c0e38168ac6b0a14a08420987ce08220b4c4f702d158ce06e934f1dd9358e2c28d62a67f02c499f563185aa0822a5ac2e1091252d2b17c0dd2c5b47dc91a87c2ac570c04347562981ea4d4494956279e3646a41b691b6a577589c8d4420580c2072495a92bb0409589e8c88365236d557601e955cac4b092c2d3932eac47014c0c2807ea5a7140c9694153806a054aabfd57f170d1b1624e86c519ed58860a590a4ac3f1174252561d80ce05e2b0dc64d0c9e45b2b0cc2d92bd20c6ab0bc0f505e656e2b0ad43d0f15584e8fb9611a66e04b2b07cd39266e331a9adc1ff26b516ee2dd87ad0f1d5836183868cac1714241ac5609858a0c3a96ac0b125a952ce37b85e12965581e1678120ac0b01b4a95413185f604c2b01c6050831577e17c8cb8aa6705640ad8003095a05ea6a3c1871a8d518616495de9a870be4a3046e980621ba226ec4dd1a8554261679508843b0874a99442980e610a2b00c027218d05ae030816a99770bec65d472985ea1ca23e2c0610f89082623b8208abf30b24afc50fb831a05fc87d55c7ab8e1b62af9c6210859520ea41849aabab109caf953178652050caea513b9e060dc478c510584824c5c11f4f89a20a3e247d881c91f254416882913b21b957fe1698122abfb0a8c13b55df85a6577aafdc00d0006029aafcd2c502453ba6774818121b557de3668ce68f07487c3c155f585da331a3dec2ed0f7957ce039835ea48b491424e55f18a2e132aaf7d24b085957b60c7818121f557ae1698120a8d351a43ee5483a9061e22af4c2ad05460902af3c0cb01c957960bf818b1dbd578ea078394abc33b346c08df519a206246db55b1ab62378aaefc2d71509577603e8114abb70dd48c14d0585a63412ad8ccd50322385276dcedb2b6157661648122abaf11d42398b048efb139c2be460f8efa183aaeac5172a1d574e17d94faaba313742708240ab1b47ac9ad527d88ea11cc4954d0985a607ec6844edba4fa56340c38edaab1b49f477c4ea9842a3aa2770c4b12b193aa615c82171d513b4eae88ee102fe3b4aae8c18b030a427aae7c2f72b715736357812a807f00fc05355cb8142007aae4c4e7286555662569558939327240f889b0a9f353e40954d9d85be3672ae3c6cd024557165fe8d331505570e3668d32ab8346648d7836f1e2556fe2728340ab7b0ab41518246ab7708541235245a48a04b2adcd4f9025937961768de49b0308d46c04f7f8ce2084c7bf55b7ab6e56e40c1818f1dc156e67698189213d56de8648f190302440aadac4f10a5156ce15a82a7048d56c686a8ee70312445a69bcd37218d371690b8dc5058144160e581c7220944ee0e9913aab5f12e425685f4a42305040a39210a4130b2c9045211898e12d49084925924a0b2c9065343848617246f6d3431bd93bae82a8eeb021a3fb2ad6c4c5097618ca711d1e323d2) (ReplayFast.packedGroup 6 0xafc6a680330f2e143c6e393bf078605042768dd70a360afc0e0823900c613bc68c81a3065e013402984f100fe4c4c3d28e710a520df426781ed151237ea1e1c033277e070411c80631a32068c3cb84ed009a050466e8cef27fa375c2878cd119d233346e38ced19c2061c4e792c28383335403180330f2e070428b8e088383018c6bf8e0900661e5c277804d0a1e0f0c6f18e190cda36ea031c67500660c9c33984ed00c64b2c507406380661e5c03181c119a258dc2d88ce90a0a33b20e0c0630b5600cc70085b30b6207047488e83071250020e0c0330f2e13bc02686710a0a373c6bf8d1f00464c243be406380661e5c0e080631bea14141e28df880c701340198797038214b42778d190ce2018c2828dcf1afe0f0c3be81bf0b4a15aca07406387f600cc3cb84ed1a32013433a8673028206141e28e911afe141c27b8ea100461f14031925b0ad62812296cce90a0a152a0e0c1c10a5a152e1e28cec8a5b146c1a580330f2e14649df804d0ce2015415f83fb0a5a01fc0118d7f09ed14b635896252c9113de1e28d2287f70f146e941c18a3600cc9df81c1057e0fec6db8dcb0f3e36ea1fdc033277e146c15f84f11c0201341fd962289e335fc1e143fb80661e5c286804d0d624c4c2d392a90f4a4cbc69792d30a5a06fc3048ea71c3d0f0e01984ed0046203c67f41c180661e5c2868581064213bc9df82211a32068c276804d0cca33446668cf10276061c66a82391c5233bc66185c10c7614ac26787030f4207043d887410bc6179423e83fb0786152c3b344eb878e35221abd40100650afe03c82bd057e0accad881912bc10a8675183c51cc107460c484f70b664dd2019c58909e24ff419481d11cf633040268673028235fc273881309d652bc6eb850f00660eb468f8d231a16341c26882a08067050427884e71bae4ff40e88033009a38c44008e3d1bce36fc1ab80530f5d16262788cc1057a0acc0a0858d1002139c2c08dd71bce16240f28dbf039226f22c6c4f127fa0ca40e88cc1009a19cc0a080290b1a139c40984eb295e375c6fa84ef0a1e373c748866d83921df22c6c1d1005213c473d8cc1009a1344950873d0f4216244098cf90b5656d22c4c58d09e24ff40e881411bea062427385888b1b13c49fe832903a233043398141032206146e7881309d6145ca5744f183a201e473d8cc100660134712858d1c9e0e546bf8d151bd60eb40c889fc83a300cc27881d08b1b00cc278d3fd1cc10746019858d19ba00cc72780331c4a134473d8cc1009a35fc40984eb1a2a37ac2d581a3005e0eb47be873f0e7a1afc3d095531a7a19b40e88e5309e2149470495870dea396a336cdc30cda33922c6ce7b19820504667858d19b235fc273881319f232fc6eb8cd10b5613c46728ccc8b1b16344008cf9865239ec66086750ce605046bf84e71026375c26585ab09de143c6918df91ba633960c38d4a90030ca433a8673028238d4273850f0995163673d8cc1006601340a085ad0b1a139c2758dd71c7a379c0d18dbf06ae061c0e492c28b1b13c473d85ad009a1344672858d0a4a1e8439e8f7d08d6118422c84671001163631c858d065219d423582bf08c211640a08e8509ce18ec9598e8899cb01a401d8ce4999f0ca473d8cc1009a19d415e8673056605047188ce91afe139c68f8dd7099637d41d68dcf0a1e3a440f281c9199e2bda672c3850109338631d8cf119ca356466a4ccf870a39fa4e7c1bf039239bc666477d830a014c9f2962289d719d4337877c806739ec6608a0f0066138433a866f0b7a15d2019ccc11026283c0198d7f1a3e0f1c67c84eb03a2273c6678db7032202e46664ccf89d606240c380b919a1273e68581871a0d00ce72185ab009a00cc74d84f509a2273a019c4e7141e13ac6678ddf0066062471640339bbe13ac700818719d218e4275804d030e38549408e291d2638146b680331d2d333e0e883c71a9d283e1e28ea2902719d43379548901f38a468744eb89d6390a031c7d3101e018c51b47d38a7a14cc40984ca89d739ec660804d0282283c3e984eb0b1a18e466786750ce619bc73f85750a6214f43fc84ca999f11ac230845908ce3554400cd7f199d1f4e3e98a0f06960134400851b072227fc1fe8e8490031f4c660804d1001283e3e98cc1009a338469388019b46283c1fe89ff100219d4339866f028235fc2738d1f099614cc2ba4da3875a03745064d27998233843e984f51a4e0eb46a58a0d0b660ff46fd4d278fa6330467084f5009a283c1fe8a0d07b64b6a670c6730cde13ac2fa86390ca63a6c6aa8d7f1a55283e6bf8d268fa71f4c6ba93a31c191f4e6ba87d3075a4e8c6bf8d0e8fa735d46608a0d274635d43e98cc10cde285402689fd141e1764509843f2c5e2842507cd75047a386a3e9ccc10cde285423e8671142e1ff402689fd069619d4339846105660ae42338141072213849fb84cb0a1614d42838275142610b44ee85d9141e0bd43e945d78a7a368a2c6c4eb19c100ce71884d51cd2373c030850302760c84337867107fa00cc39d85a72552392c969850d08163a44318824b02da163c2c68c8f0bae3242734c6730ce21454132862e9c9719cc338862d0c5e102c13292d31b9d38b60c28df49c5301149fa4e059d3618ec7554ce18ce619bc2fa4cc5839226ea031c53509950136031804d06c6)) (q (ReplayFast.packedGroup 6 0x625984c51aaa1b9c67c853d000204cc47e85c50912240c94688eb0bea176406e90248b8b0004099832b064e33e419486e7072602fc38c88e519e2171436c86cd1a66209c2b48c45120517160008133002633e41948327072602fc048870712120bec0968cc701de352447740018dce00042478da319e2311416494eb102e25742e2887f1dda07d49c545c585ce0bac348859910fd031e36a8c3080030c2467c86e71aaa14f43ef886f05de000422c845b0912121c677893f22da341414688490e4e0a3a000c6e719f20bbc6aa853d06520cb467782c900022664187872d23c652aca3c86011ada25ca000c6e719f20ca419383931aaa14f425d84b30026002c00c856902ba12942468567014e4d9405e833903ce05ec125830303d2064c153867f2b524a34110813905920bbc334831d064e3cc4187872d23d2478c390812d025e52ac06385c500ae1a74056800090df206c67789a10ad221340fd82ed2416159c4a147df99f21b9c6aa853d098212ec4478489094a16a424682c90fbe37a44bb47df8026006405b87df10f6163c0588fb88fbf0bbc3ef94790d0a163c437488f8dce355467c853d065a33bc16489a11332205c43f82ef03ea0c3c8ee872d12e6123468946e799e2004c1958327065a1b9c33784891b5a52d46dd870708de1234099888f29fe01e405f8719112e250c4bb890912c622d423d82ed2c1d225e17d8897113a24b44a488ef059e11eca92489785f6244c49588970906583a489c0f701ba4b92447c9231226223c48b82fb1ac936ee23184a49b5b355425d84b30a81368e2448d4f891e1292373cda3091e33c42528d4f0266368c24784a5090e36b46aa84bb09660ca400e8327072615049a386e71d3e36ec49f8903102e235c4b983db040203f48294dbb99e231126d1cdad1b4633c426084bb0b3e311449f89a107b64a0a6d6ccf1188a264a6d1c4b3098215dc19384870656361605183c09aab0ca4193839119f333c4194801d002635546a784a5091a245c08280f720fa33e48424d6d891a10b26b2c47f2c1d3556678848f094a353e2448d4d99de24826a5c18d02fe440a2a5c54b22553526194832d1a7b12342174d2f99de240a101c1a904064f5a693c2ff2571348e67789869a3f122468dc48d0949080ea9d82029a2b0d9c8914d0f85b24b22685c3fd044a225a373c4910dcd341e179924499ff3bb4169856b109133e649183c7078a4ea2677c77d19b233bc194832b065a33c465f84a109460d9472e8e6108dd33c61948327257533be1948327257633b619384a10946390c71f920499d30da478b4ce186ea3c2a66cc77d06c6004c00580850efa336478b832919c233961b28f1099c30c9c7844cd98efa0ca41938cd9287a1e2c24f8cdd86e60db48c04cd98efa01f44054ccf8f3a47da3c1c7831a651f163e2849e99870b64b1a4cc18d96339a409d1e925211df64098c45129e03743be801d001603948104c458efa311465fc4a1094639dc73d9204988b1df48db4a898db2283e16c896f842609fc6754939897612cc19385411b151b9e194832d0dcd246eb0a849e902758543be849e901f02a4a8c47c5abee1e2a3bec77d05ae121440787c50cda283c409896f123624e24b7c48505ae203c3368a0f12de253a507c43d087e259c507894e90271ec4336880f102625bc4a78949151204cc4754a898db257d24b7c80f0cda204c16b84851e4a25bc507c3ed1dda03744e7c6cf0eda1002409c43910251f163cf87c5127219b44a749398bca24aa48dc80f087e17947928938901f0ca41938391101e14f448d85e5139e1e7c49c8f251255273e193919092370c9c1948391101e14f4336881393023c944a7480f8cda200440785e5890e1792407c677098212cc2ba4801929e1f163ce8ce68f630b5c3e494ca8f5f121424d47a387b20f8449a477d8efa246c336c4850cd91e7e1d68e1c8f3b487ca38477d92260b5c09988e105da4b14673474189461c1e338848f24091c0e24285e5090e246c336d615093517961958327078216360478e1c8b1300dc6d6454ba27a104482a452d817e3d2486381a9226114a612e92be89ef15342a881e889e312b425b857889db03744e844a980ce4daa21ac055004e12a21cbc397060654aa1fdc2d508ee19ea199c3ad06650f0e0c6911286af028c68c42bf857e28c46538521188d0afe15f8a2f0a3a280a15fc51f0a463112103c035066d07b62448168838301240198d1b2a2d00ce0198e7a80c70b5c9069470809b0e049d24033806613b402692b700c619d4193867325963a0c01984ed009a10d41e283c92c71018e019940f09da013495b80631a320af415981c11b8e07942b5820703da37c2103c671147627142c78e8283db00cc03184ed009a4adc0c38dca838300cca0784ed009a4adc21a80630f2e4efc68c84610ce2119c286842d1be2372c744856b0b66061c5138a3b0c0a18347088a3705022792031c04d00660d5c1c6838b1cfd013601984ed00c6070471483c303da1e74019879709de01347278d650a0a142c0128deb1ca619b46e141ed878600cc27681c11c524efc11c80630f2e13bc68c81a3064e013433a8673028207b472b8d65099e00946f581910b6607446f78dc30f464b2c3838e53040e54bc08681bf1a7a361413194da83db050401984ed1bae146c1e181c1277e) (q (ReplayFast.packedGroup 6 0x3d423c892111524a4c1f086ae9243036c107953f1f7e05fc7de490b85b223f2467c2831241222e677887e90d70ca4193886b230a0d9c43ac36f1e0121ae194832722f233848cd4857861204d2429ceed01ba426240bc0f72b711c0e183897c8a5b570c3c5431d87b21272049c09302bf0c2485e410999de2662049c7030a5a214c04982dd2aee4b2414288170cae1944445867e812714b4180885303d61c0c3388495098212ec2598329003a004c005832b098a0c9c00c885705060a14084821f0bfa05ec0af90c7102e194432c84412c561ee41ca845308c61fac05b890b063202fc16083c10342068c87d8139251a0ca418e8f9120a644a47f58f3d2266016c06287df044a024c7334817801612cc0af84bb002605ec6788817010a1fe4769913090af14b4180885303d61c0c24a84b3003a004c00592c905b60b640b08105218e25cc3f583c30a7a11048af48538a5a4a34381885310ea21ac3fe859910ad21ae45e95a9119d215e381847909321e248f48857252221aa42bc52d0ace11e438184990f1247a443a928d20320c9c8c183fd236656a445e885690eb159c23c8703092a110c24c8491252e1e24a7591e910af21d4948885690a712544bb8443252e214a4bbc4b3098a17d4296928d0e06214c467c4b300160c9c45e815f218e460c80c8d0b2365229616c82852591222e229962a87870f0c8b047eb88f21fbc40282f32c1e1faa429c49508f233bc45288d68feb5424429452d9a5e222c3fa8703092a14b44bb845309221a5c221452d86520c9c67888e107260e442b494350a5a209a445c47708ea240c2b388e48feb1c0c467888b0966002c3fa815f218e052c2b4882692ef1c0ca75885d11d71abc94848cf8e06240c44584970f161f2437b88ea90cb0a9c96447fd86024a2434684912b591df624c92352a111c0e43287fd003a004c3be88cf252e04143818973860a0a0c30d89219bee548a381c567092a110c4b98cf10e0624824b9c013064e542406d86cf085653bca7f48cf919e1ff2449c2f72c1d1df63be87fc905b036cb14477d87ba159c3be882d11ad21963fe882d0ace224c43288d691271ff42b3889310ca240a449c8bd112523f6142831a919f0f742b3877d120522c607c9632912722c4432c3dd0ef920b623c849511491ff624a88cf07b21ff423c8865105a224c47e494f8296083ca9f489388f24a5c49688bd112654240a586cb2a7e47a414c8cc6917b09fc6874865860219c416d831b129e224ca8486cb23d24a4c94888bd10ca53ac0cb87b908c64bc24a7c30105b60c6c24a847904fe23f645288bc919f0f6447248a5ac2e049243ac47901ea4a4c36d91e908561e24089849907b21f7a41fd08920f20f3c7b4481786520c9c1c8853d0515202e01993c09003510ca3e84028f9b01f408b4717abea03dc9a84709832a02c46de46d387b652da092c135102e130425d84b3003a004c00584c511fa1c2443a86d3024a25e438b828301c6202c0bc88cf03ee4da238bc1250e1221d447e89771302131425984bb098225e440b880b0a8207dc28f8fee824b23f400e800b01c61b4c38488fd114a1c5c467820f02491c5e4528817097612cc009800b0506202c0af8179130220fcad48ff31fca05fc7ec41258da61c2443a88fd114a0b3c40b84bb0026002c092822b044e20fc4c08283101605e446781651fb6062c0c68ebb1fc614f404241258da61c2443a88fd114a12cc00587170d561f344c0828302be233c09282f10326550a3e6c7130f9a23f4452883f100223f445282cf0ad247c44c3412590020b6c47e88a5059e205c0de8569011e261c242812490031c2447e8800907f17744a748018966002c0b0883f10ea229440b801d1016052c0f780e31fa11b4e40089870da615a4384887511fa205c26084bb0966007400584c512f2168c2c380e31ffd1b4e3848875107e1b4c26284b3097613044bc893183e64cfa369c70910ea0654400898705ba23f445282cf0ace4b2418d8931131a0b9c17e8d330cd21b4c4674967a8e2486ca6947098e12263417f88fd102e0074009800b12e60c6c16e898723ee1b2c8f480e32526233c94b8967020a03dc7e0497d8b3207a24b9c8fd12ee0c64384898d0ce2229440b84b3003a004c0058973252e202c0af8967020a03dc6a88fbf1f7605fc0a58fbd107e065c294497392e6260447e88a5119e083ca06894e92e7205c1419629119d1c2617f88fd114a25cc17d87090506202cace88ce8e1323f4452881706360a9416e8987090a584cb0780ef01ea259c38488ce92e7348c40588fd114a205c259801d001600640af89730ace24c42b4883f014e052c04b80e31e5525de00e800b01c525ce4c08681098212ec25984c512f2150428f897d0b3e474a47ec80b11fa0a1416c801d001603946918917055a0c6a47ec01d0016039447e827f0976004c0bd88cf102e007408180f51f7a3efc7e48187030a11247e5838f1d6d23f640b801d002623f4467810301ea3f0247ec8171aba357c16c84b30016131410982fd11fa4e1411f81b3274d1f063e0864492c70b146f44949860e1522495c27f2515248e1658de8922f17bc17082429227176490448fd842609fc1214897842609fc447c2fd04e521ee48680971051205e06e894e8fbf037449546e787c2264a34eccef12b9171672183651cf5) (ReplayFast.packedGroup 6 0x4eb449a818d02fe43a2262c53d0cc10cb602c87fc803b0c04346401980320cb400e856719de212200ec32d003a04cc09280591086131435783010d2212442218938898b0cb44268133024a0f7623c8d16865b0064099812506560c9c19683c107ba11c4245869d09361e2c36687c928e233fa24cc53d0b7d0cb60998125011e11e416994fd0245007600c801d07ba0cb4414891d011e04cc092847905a6048c36684978f160c52196c019003a04cc0928059097612cc24b832d0a7e1abc24c848b12f24a144c34499803a125c1968cf1098212cc2bb82dd09310cb6196886a893312ecaa844978032007405f83dd86560c9c48f83c0865b04cc1ee8124803b0074099812507ba007467480bf0266049400c856706560c9c1e08471092e1e2c36687c928e221244ae81a185a63bb200ec0190ace353200cc133024a00744868133024a00740d084c1096615f400c8cf108f2002c25d815d0a8a4c3cabb86592c32126200cc00b0032029c43d8f4a83431304259832d0af1007626084b30af20cb40d0800b0266049423c8019014e46dc00584b302ba431c099812506c60074193838f098a24ac0718f3106520c9c8d08f4b231a44dc78b84d900aa359a262c0930992130425d84b3002613140bd85e50fa6206ca8187ee89d7076c29441a1826604943d18093034211e4196838f09d602a4ae989431ab62132275c00b0032029c060432d80b216fa0d0c4eb0266049402c84c10652004c00584c5064e0cb400c8391072650d441382dd0f46024c2eb80a7012202f43f582fd12560c6c41f95a9058219fc0d0845303ce1efc996842d100920fe02c832904b2096c2198805907e0ce407b88048fd7016425d8329003a004c262862f020610cc3f5883e904f13044374741817607a2275c059065213ac7368e47104e1d0444e44eb913a13ac3a0c3270656116405d83c089d701642758740913b1304337886f896615f242ec36b06ee3bfa41bc74109d639b4413c3cf1a811d0602c83291c71029602c832924c2340c0528e6a8e0f431c2f2d5e51dd1168e23e83ed01be52ca02cc5a30e820164092856b0ace0c9c195848707820084383808f0b0217944ae847f12591fe60c5817f031a3b8a3a0c74100b21fe23a0c741104e1214437893e904f120c3a0c74100b204942d188370b32217494886d90d9a209c2b489031bba227241bc7411212168c472883711c2209c2b48d2e91c30bec3348059024a00042c086cb0daa47a48f1812d0d0e0f5c1cf88e108a210e420788ee8e83016409280010e8232fa3efc001094602ec67647418e821f7a676c0130122481415582bd006606f2437c059024a000425084a30b46004c00580190cde15a490280a701211f7e02c81250b4600042c08ced10de534c3eb86cd110e0eb43ef91d88e830164092800100421d02686d09b214a06147674935a1aa060c88b489d9a1a0002443c2ef2bf120de02c8125197e000224cc4990f121e2c8f486cd2a124a4c4434805900a22740a58836921b0f641ee890c80b3016449a858105f649f4a414d239e520eb47e14d0b9b2a57d2674c329064e33668c68ce9234126068b0914906ce45521ead13322420d9c89440598b46024c49a894307b2168c0498935128611d42d58581097612cc009800b064e463473b8e7b093a1e243ad9137073e0f5466c91bf1a16134402c910110364f044c04cd98b7a168a495c2d9125526868568993a1a6061c8514981831a431a4b4c0a92751254eac994d2926b11e42d185670126160449a89a105f6520a49ac49519b124b64c394d319de1f5c42486cd2bfd168e19583270b4624b4092895312d2122c1e08573011e24d24b4c92d024a168c373ccef0dcd254e49681250f46168a49ac47909361e2c366812305a60f84421492da51e24b424380210e0d24b694785a313020074009893512a610e4946810509461c1c1ed87df125a03dc6a8495393024a3c2d1893507be260494785a3126a0f6c4864935926a25a448e832712a64a3406e83311ac21d024b4c01d002610e49468953020a25a406e80f71aa21d024bed17522e218ec8bb4827904e34cc47245a38b4613042598577251e25f409280211aa925f685e928f0ce2260409981250d5e25f42218491004248124bec5a3123f1304259897d0af11fe609981248b47348c09a85a3251e0c1c69181250d5e264c33884bb09660ca419387f9123e15041ca491f817a0b6c0cb891e8ff30b6c0cb8307024a1abc33884bb096614fc3fc886b017a247e05f8d4903c51fe6357891f237e147c3fc45a3898212ec2d14d5589121c1a4c9d28f1a4604942c084c10976168c0cb830708f219c4677849913261e243c5857305c61d6c3a98935073e0f5405481e31a92023c69f4d49897612cc009800b01224f040de4d23997e2602686c48f0ce2004c0488d0c8b7716ec24f4d0f81524fb2686c4a32409342e194832719f346348d08367237d31161698d0c93330374813498799de26824c0c001024a12ec2598329064e4a3c3578981130d263616e831a930f00040928cf1123a0f848db49818a820e424bec48b0aed25e6677899292ef0b24724492188f21df2463c6cd2a11230e16496328fd703d407b88c68d5f42f4180890b0602024c00e801303d604144b9800b01c612ec0bd87eb0d5e231c461888701ee22a616796328d5f)))) (q (q (ReplayFast.packedGroup 6 0x1bc1ad486f8a9a143c199486b887e14f432d484d85960804a63484988e6126a421c3ed082520fe3198f7f0c5902262a78089074d00060008d9c906f0004713482980023712413c0012acd206e0009568900b000498f47fd800235f23fbc0011b811fd60008daa8fdf00046ec47eb800235e23eac0012961173600085cc8f4b000467147a1800255aa12ac00104a91e4600094ae8f0300046b44749800235aa374c0012a0919ae000950e8be700042f945c58002528a295c001290913ee00092d6899b000496544cb80021e02076c00101d90cce00084ca803f000400f42b98922186434542b385663ec41e391a485670f141e48fa8844b3354019818b1b3d081e2858e8082d700cc6cd40c982fe062c6664065806636dc6cd818119a101460288b210b062c9a028c58f0b0e327a018ce8d00623a6c710865900ca01440198db31c0205fc6ef80c9088901960188e9b1c42081c03280311d3601447308e2108c2119c11285070fea05ac133842f1a761712112c06500a239842308467044a10b421b85c5272233d41b68e7a844b1114746416b8ce619c4283862c80cb00c474d8e210ce205ac205820700ca377c6bd8a0b2c86281a103c6591d19019600080311d36081c751850502d6102c0288e611c4200cc6d986750ce619bc33887f71412282c98684cb1d56133426f8e4300ca1bbc997824b0c1a18dc75642078b02058c15e82b31c020794662416b80623a6c0288e611c4228040b58ea309f6081c3a586ed0192377c03092b51c01032623084670191081e969834f1bbe017c9968d9282d7000450080311d3601447308e21006636cc33a867308c219bc23385050fee282498684cb1d56133426f8e4300ca1d1c9698ddf01934cb421b961b1cd1019601a873d24ae081c2f0815080633a340288e610cd6388401886511cd2377c11280511cc21d242868ea3078a39ea018c0511cc200c467a836f006636cc756822509a6146c03292f50c723814339866f09c617d2032c36f006636cc02a802726f500c675682251c420ae40188263260a4c42018c0511cc2377c71082251c021ba40188e43066639ea018c065006636cc269851b26323aac702852b02d61e840649257006235d2374c0510cd6398215ccead00a2398423084671b2610dc20882b91bbe1e44335c36b1cf50ae60288e6100ce28040428367007a390a112c0331b6606347004051806636cc02882251d36060c3fe422580a21fac6ba88051d5a38840198db305560acc33882b90a124c347558247044a19ac72183fd16f63a34983865916ee181c6ed8b3e8cd734ec74640519c423a34028866b1d36142469d466b80a23a344028ead1c4200cc6d9851b09a613cc33586e91aea00c492b87a11cf60ddc67a93191c0a149c2d98e008dd301443d28e8c8cd700cc6d984d300a23a344028ead1c4219ac6c986e9006235d43d2c4e51a511ba637192570b4e1e84980852b1bbe3aac0a184e91bad00c60198db3006219cc33781510dd20884755865725e519ae7468051100a3ab471080331b66575421384ad271234a47558d750a564974374405180a23a6c7468e2109b64f8a028c7ef19ea39ec700866b006636cc72184d9006a3a344028ead09e607442d992951bbe1e943ea9313084e01fc0288d928fdf19ac7218e7b1c020cce0198db306661fba335ce430cd63a6c1b88e7a8cd7390c3358cf506e639ea335c5091c863a340198db305560ae4034936b261e35d4123866b1d5520167108d591d191ff69268dde8feb19cc3388f608fdf02fc69547eb9c0200cc6d9818b02fe33d42548dde8fbf037408f47a386024ec2382c2b5054e08fa373d229218d1abe000809d2b9513b606d84ec8c7f0004273956a8983000438280908967001c981432b9a8647949484327842638aa052c76d0ea90166396952080170f3c8e040018002002a009c58f2905000626084b306560c9c00084a30942004c902866f00b202ec3ef83c10af9016602c88368027004c1ae80a48017002c09a45e581ba57aa196c48f0d150496164951c80330c14348400b8dce1fac0998125065a12743c491e3001600642f2898729aa32ec44545e58cde1b9c3f58133024a0cb424e878923d2002c2f292910c7d179637387eb02660494196849d0f161b343c491e900320b6c02c82ff25c6065c0498cbb0152573409792932a1203bc14888db116a04842f2826b021a02f466f463fa3c65294441432d8fd61b9c0998125093a1e2c366878923d20c04357801905b6016400e832d063624ac132809325221fd2005c7eb0266049400586e700320b6c02c849d0f461e344ca86a70d5e26444bc928908a619fc00e85d50c0218fa3f5c13308f204923d1c00b05f604cc09286e70032016424e878923d2478c09780a925c6350c43b46e78016006409981250f4615cc37347d385fa179234ec27f24d912ee17c8d6286530c044c642059f3255c48a1409385fe1522005c019012604cc09280590026002c2b58499010a243400984bb00320b6ca91869d249216ac0d1830900b20ca478b91a1226e4704880818504091efe07a8d068d3b006416d952300b212ec17f81971b610426a34944e812704cc092869d012604244c3847909361e2400c91e3289e350c67788d71c4621fa34ec5690031179613f93ee8baf0bec663453f9c9a06040c7910a8993) (ReplayFast.packedGroup 6 0x4dc46c40eb9f0a3e5c1268f64802f005c0d282ff01d6207417e82ff10aa214433480110036040c07a84ab0db24fc2255c2fd05fe215410782cd05ce1c443858d57062e413a075c1a505fa03ac25584f9110a04cc68088ca89f3006c17e80110206131c18084bd0c5e0b9c27c88ab0c0e03d418b906889f319a4107955b1cb22112255c0eb0d9a069417e84ab06be1b3427c88a12886252a27cc6cd0cd20694173872909f2564444a44f988e61792255c885288622fa075c143034a1f5c17386d9025e02a417388670d09005e0d282ff05fa0c04173801701d6211c4ce88ad11a6207c43e40eb834a0bfc17e830105ce199c07588b31096236444082d1032a083c38587e881d7069407582fd05fe215409bc0110036040c07a831720d503ae07584770bee18e40d282fd05ce04dc008801b105e1a0ca6985c109f2162c41d85df020621c43f084ab102e183a438c14310e24384126905c90e3050c0e480f52099219e2c08205039607247c6483b81d611dc0d282fd2c2e2212417c0eb034a0bf43ee86df11ba231c3eb40eb8bee0d7c0d282ff05fa0c04173883b1312232c438881f1141005e2ea8009002e0694151867f0916029c238801b01d60bfc17e830105ce1ca441788b311b222044a0895f059a083c0ca944b012e03843658cfd0e4120be00d800901d620bc4428891012e1994aff482f859a19a44178867117e249c0ca9512905f0b343348141105e215445d81952896025c07086cb289a3caa417c2cd0cd20504107881f10c6510c07080970d963caca838f2c903f083c334955b0fd31b649494729834a0bf440f8821105e1bf6a218665a46e1b2a2fbc1a505fa0c0417385f71096207c4228e59104117de4aa81a506020bf417f82e70bee22ac4cd88d110f20b34334820f032a1c843658d330dfa24dc2b3898e8bef17540f682ff05fa0c0417382a30cca19fc23887290bee22143038cb88bef0b342ee88670bee22fa394c8b30bba257a332c989119621c445082cd0bef065439441a5911e24740d284b5098e19bc2fb89551d55069644781a51a821f8a0d2c88f123a0d7c6a682831a821994337867102821fa440a881910121fb41688477041e0bd46d98e01034a1c849a64d4d911e0aac18d491d911e0aac47e888f055619bc908888f123a223c6a0c143028238046ef817f1b65247613f88110fda131c33884bd0c5e20643038eac911f05140a3888f05ba24724cbced7030a428a4aac955132e22b42ee895892ab255444a85d91155223e010888f242d33fe06d95a29343427c0c390c8914f050c0a089a0911f0b640a180090022050444783190992229c6a080bd010a0e3c1c683870036002407181431a9a052c67f8ff71eb23f9c7ee86351ff135360a090b29a830b644478319114e0c6416c8143028235046868ee7030243526a0c1430282343400d800901c6050c0a5817f031633fc75d48a78282050c40f88a71db205040a184c900120044042838f2229229e0a08143099205140f781fd10a2229c2de81e492ab176c2f089549a0f1214a05867899db1214a059470911f205424282d90fd20c6469c86cb0daa47a43e89293241e1fb44478810925b05140a382db123b0084160488f8286004400d814705fa33b4447491582fe3f72447c143028e223a44cc20f2449223668386f686bf0d7c06e835f01b622521afc133111a0d7c44a88e712b20bb4496488d80360024071888d11124ac436586cd23d21cbc44c88dda526221244cc87b024a22ca446c35f059e510c366872f111a1784a9088fe911b12d4263835f0bfa40ba1afcd41087610fc48e888d002212f41af84b500120d1c00d80e9113201e406e8d489133223400884bd06be12d40048347098e006c1fb80e9091219bc2508133020a03746a480bf012211bc1ce847f11ba226444483ed256203dc3658d530e4923761678852911b223448a80df02661c5c46e4d499a9235348078373200935361b4836d200d35267608ebf06ca3b0a48ecd410876251444a80f70266239c06d891c9a833504004801b01c6352409988e7059e1224252848d1bd225126a4c4891a3603840a18fe102823f541678011003604147e480f710a606044014d419a3e226407b801b00220414004889501d203747e44d3b81ee4192697c01b0022040c07a906a9a570b3ca924d078fa21cdcb044d038012006c0a3814101ca08fa67fc0db103d33c624794ea99df37941894cedaaf209d2139c2a304e533a63f5927099c7189c49a4cdf87b651aa66ad0631ff6043477a4cd183d21e840f14ccd85fe0b6418d4cc5a69e47da65fd2790259113e24180dd0fbe0cc436886cf0eae1db41d8844f080132ee0f8920a967f1b64503c6cd2561265640986ca9323185c2ce960c931b47ac94849878b02494a4bcc87f0d1d257631386230665250e177947923b6049249fc2cb292d236ea7988db198d18fe0cb863e9273065c921863f83c618fc0de493589221a2a496c2c5090a549248fc29d198d2476176890da6a204b2484c2e10cfd240e24784890d1e21fc34848ef858a5482472c2c9258a3bb2400c47f01c22002470c0f72155236e3b686da91af098c6c441b7836606dc16046b98a061ae4ab748b5891e169244ec67f08a6116c34792170b99222e0c292b49107555c2b7855d066521fe286854d01d921ee30d8cda90ef)) (q (ReplayFast.packedGroup 6 0x51400d81fb03de1f8e4828859051a1cd6181882089870514453911d0986196489f44c3828a050c0a08ed9114e12f425a8545071e44fa0ddc48d248105160a2866f03761fc400b88b3115615cc2b482e706021f9c09987fb101a2064404847507ce358a0ddc143059206ec40c84c3003607c439487e6898706ec40c82c905da050c188872d23d2478c2fb832b0fcd06ee16482ed02861cd4188872d23d2130c0dd90e10fda475c1268d6f228a186440144c389861cd600d81f1102a1f9c2c5880c8987130c404847905920bb439a44c3902212f425a84c3101a15043f1881583fe006a3f1c2ed028a450428e82c91bd223944878da28987051418485690b161f8c3f382c703e237a488e8803252e0a320ddc305098505160a288510fe1051640a8145028206ec00b498d828a05049ae80169313263493544c3a52e186c2614983812e37f4699402d810e00b249fd0ed2172060477e4481890224fa29fc53f1c9a428c0c490d292f3123421d8cd6928b0b7c7bf490f928a10e448749698d9a1f2433c8ab31a6631aa4afd35f2bdd2566a4594e10d1525562a685be84db055441b426984da09a416044fb8282007c0ce84fb279605e24a5c0c500ae1a522bcc4bf0af12506240839f08a124ee11c93d2927300ec9db49378e5a04921e1c3c3218d24ce181819703c605bc33782e31266171408c94b892670b8c3378303032e00849378938925b3ff40868ef6905f20bc1af41b7806606da307c2f30c1d1f7e23f87de924f116c6dd491d86e2338247cc03327bd237601993c29117014c44548d98b7a562234ec2db282112a617e869c87770e3c254415389b2054a15ec2af057902261dd808891a71384a5448d18066365a465c0331991231e0198db284470b3411148c585e2360a456c3032b1d1ed614987b4912b13846bb42b7856e3aa2444c2f31cb108be019822e8f2f1e5ca0d4885806636023f7c28323c10af615e87ee90fb124493d855b12b9219e248895d0d1d218e248879d85ba0c042f2471d8436174a2f2c9792511163618081ea8987050cac1411f90261e2200dc5e5098612f40a18145028e05043ce801b05b606f4010871d023e15a442285a1062e0bf42c680bb10ab219c7dc81c7221916366978854823f05140a082db037a023c2c6811f1c3a21f208fc2db028a05040de808f1c3a047a38ec145028e19c418082c0823f05140a082db037a023c051893b09062224091811f05220a4c069888504fe205444a871d0ea6218a44ac8d302ca03d4127458d8b1a22b4167814502820b6c0de808f014624ec241812311131b443ab8863828a050416d81bd014624ec0478d3f0266260a2c6c145028206ee16d858d0379006e3ce85e5028a050400d888905460b9c0de808f037621442b988c5117e218a0ddc145028206f4047856b117e06ea444c021028a051c42888458cde553a0ddc86303ea1fea00dc79d0bca2114047801b1c3a23fa00dc1bb004215a405d8145028e19bc16082e710b2004400d8889118e0c1445b810324c922260588858908b17940a28141037a0b8c16f88ff19da22223cec8450bca050c0a281410f3a0b6c425c8331a4d1e7644a88ff0f3a212a44ac145028e19bc171802105820c0c18388b7120a04d463d889111f1212e24281450282218469c808f240e2222422c5e502860b24176872910a205140a381410cde0b8c2b981bd011e008445f82c1060e2502420c307058120ce05d81bc903b0bbc03145e5802e208c3f1820103ea21042f2881c8e531ca4a9048218286051441945e5802e208c2c582ed1096050c0a28821108a1794181883383ca078c2c089689043207c4198143028e0b24a9a8cbf104203bc3108894829f4fb40e594d2805b00b494f814e918f23d448291e729a923160fc8933117f120cafc48a78286229c45d90e10306450245dc17f031a442a459c92d002d162e0a181450b1522ae17f892c9143050c0a080bf1db12256181827c912352d41af488f8592120c090488d8b0a494a2dbc5b729a5162e183858a910b051c0a082df047d2146428888185da018a43cc2ed11c921c62468cd690a30bb44728958908f5374252482f891e20bcad38846905f002400d814101ca20ba423cd030012006c0a381410cae500a41dc2470cae08fa417c6510c92091240fc2c91bd11f862478cd68e531cb48f491e30bed1a1616595208d07223414c92248c5f0ba4472460f81ea4aba2fbd3ed2792534a2f2c82118f6212a2efcf1b211a0434813458b8b32079227cc0f52c6506960e981cb21b504de6dc93f0802f069417e801709f20a14697813689f304dc0d282ff05fa0c04008801b09f2212c440858b0206050c2ef88188b1707bc40c44f9898e069418082fd097a18bc09b82ff05ce050c008801b020613e42c587e71022181c07a904b038e0724a62458b828605042c5860701ea40ec0bf904a8b1721140f7887889f3050c2c584f90c0e21e42efc16501ea40fa2c5c8110c0e13e607a905a8957446c827824d21a904de00b81a505fa20843f682fd05fe21540f78137050a447209bc2fd05fe21540f782a3028e05042558137062e0902255c141215904de17e88d1098e0c0425e862f05fe21540f788d90286004400d8141026e060c76c911d228a4504302930d020623141c3838f086504de0a190e0802f005c0d2830105fa) (q (ReplayFast.packedGroup 6 0x161c17b94d6880f0c7c19280e1080d1dee0a0877b129920be19283230cd21c92412c19b033251123ffc53d0dd219823f9c31f064a11cc200476f8b2a338a3b3c325064649ca3a8c59505711d3618f83250646390493947338352089a1ffc6570cfd0dee0b28252861f037c1ff414182660dec0a0830f11da0c7c192847f01ba10043b4876f23d21b540908291198d0dee099830f11d10de63708cc6828304cc187837b087623ec47481410ef624020a0c379061e23a40a088df063e0c9423f80dd08021dbc36a81a1104a15a42b988f707ca238a1bcc30f06f623a421d88fb0ef624040a088df091a1d3c42d837911ee33c42b48907104a19a4192832308fe3d540d0437986420c8c1bc874d23d21d6c94983d1117216042c18e3b120d0dee1878321064604cc1bd89070e661d3c42d929729ca22e42c088f08e9f0bdc43f473382660c3c1bd89070e661f84471473382660c3c0a083d711bd0dee18781410266237c19283230cd221c4471837b07ca23dc24187250d961f1c69988250ad22244480437b82660c3c43888e30cd2050446f831f064a0c8419184830e1a1d3c3f9807d06f5148ea6983c927d90ffe2ee8404861f23d43b388510a460b2417683ff061e1ccc3a888ff06f30c7c190851d07be0de2291c2c905da148c4b08cf1105e1ffc94b8d9911811ffe176886d252247a4396830b03e215ac418452385da0ffc18f8321126e47a48f1812f29a60f2409287330ea20de429187fe8ecf21443b3892887ff220c3b383ff10a224a21ffc48710320ffa434c5e7097920d62418d2a906320bc41a476787fe1d9c47f886f10a212344b0929729d6230443482e900c6256c2b48cbb106123fe428895090df19a4192832310dd0ffe4178851128d02961d780a507fd1d9e3b388f582822144488476787ca120c18f8325064639e43b38757075d23c61e891ed2525239e0ff8da71a6522de164938b1a7121fe058887e91670c1c3c048ab8baa2002441c85112ad219e2ee880090a30c7c192877388fe03744e792b088a30f6c3ae414190ce11443b981411b462142433c7730282368c433487f86420c8c1e9812e90cf0bb422888e512c11146228847f028204cc3b98489094a12344a3882f11d111460a081330ee61224252848d05f619a4192832308a21b844338cc7128d219e33483250646114437087250d960bec24484a5091a331c433486f824a120ca73477390de220c333832506461dcc4a3847d10fd1dce33384850ee5220e0a0848d094a121c238888310dd229e06e88a181ea3312441c667064a0c8c39287c7110624a4448c2d72995220e3338325064621fe3928cc090fb1b84096486f82820c944378971091a1294243895b127a03740998901111e1b2c36a91e918624a4c33488d5252e267a437c133120257d459f895a905f57d436d8775105d1dce19283230e1a1dcc41748598c02175443540598e4a0162428c133120d1dee23e877a82830c7c192886f0ed6050423f885090231de437085d68283204421c886f0ed6216441787790dc257d407b88e902824fc44b04811887221bc3b58859102211fc242895a902320bc3bc86e1123e204242cc94708fe2162437c4390ee621bc417847f128d21be21c843f0ee60c94191882f128e25b43bd897110b21da43b787250daa19a44ba814110cf4ac44764863860a1e0242cc31f064a214606e84008ef70c7c19283230cce1764a29877a905f0c9419080f70825102616c92d0880b10142258408904f0b842f78e2e9047352c4d041b183622212410c50b00b9206e1008312903310ec68d414fa3d2478c0a748158f72185c30884ca90230c8c192870c901b156c02e472b8f9e1cac4244809aa8a2e2464185e11959179618082dd09161792402c19d0119200e7799111030a43923fec0db01ba2d722a7c4e30a9e01723fdc18d02a1000600089328bcb00042f2479d80021e723f8c00110c51fb600088668fd7000443e47e7800233a23f1c00110dd1f56000895c8f4b000443f47918002220a3c0c00112051abe00086ae8e9300046c646e98002209a35ec001103519ae00088048be700043fe45cd80021faa2e2c0010fa9162e00085cc8a5700043d244cb80021e4225ec0010f0112d6000874886670004374426f800219aa0a3c0010be5051600085c48287000429541418002132a076c00101d901760008332803f000400f401b836e057200bc05d26650026137867e8003000425e8009028a12d445385411122006c09a40118b1e1c22004c009000215a400b87fb1046051400881ef0fda1f8c0a34011a27e00240a08145114e12f425a86bc801305040a280090022021429e88a6828305140a181411db205140a1858b02fe1cd60c58ee48b1705140a18141132d131e0c28ed6898702ec0f1435f831a3f8a000c0010037005c0d1898d028a006c4504001898600040a3c1450286050485c817f21d9000626181450fe21fec47f800111e211dc00d81fd11ea162c48296170e6a22da000c7fb0fe21f9c2618145097a12d4263814706be200c338858b060e23d441781fd124e000441148038ff61f9c1af828111fe22dc48282f501ea584c06e88e68ff7130c3fd81448fe3130c0a287f10ff707ec00d47f18986051442c81ef00351f9e26187e70fdb051425e84b50036229c0fd81ef0a82162c42c47e78986) (ReplayFast.packedGroup 6 0x6640cd83a69b673ebc88081c7226d36b669c8ac49b572ffc5fe8f2517e9369e06e8b4c839f073c1274d9f85d20bac5714d9dabd2366e92c85f100b9365e8ce91b906ce461a382c03b00721c1474e4d95a27e44240bf90d084130b5c1044d8da23a43b40c28efc9b0739bc9c68263086536060c790ac9acf359c8634d7d807a0d226bdc0ef064935e60c881852215352e0c8818b21a5251e0cb81711a9614a23f6c5910fd921564a3906a840b21541024d77867a0e52671cce3226d34de89b91c11e9634dc8df45a18a9a14142de85a09acf43ec6b34d7589c6091a3f6c3010fd935ae2878d2a9ad33dc47ca81831f09359e86d818322653596a8189e4910b22140de4d638c5612a24dbd293136d3586511950313bd357e76d8e6f073135762488e3a9ab3585c5de4d57833202326aac17d085d15d667485749047208c85490dd030644e26a8cd410cc535368709141030642b26a5c673131935061c88399007a504a69fc19705b651d2697c4ad1f0513de17f819705b633a427b85749a5716fc4aa85a89a07082c1cd490785fe0b6c9718d27120e488c91093350999241e17f819726ee4b8c007890699fb4064789810d20fd33be1da866099d3139c0de4ce3a202061478b4ce191f6263265dc20f01b608aa48bc5ef1976245a66fc391007a0e62664c49129d5330629884ca99774fcc94c49358faa24d23f5c5f30fd52d76248934696ab24d48ff842c96832f9ca218b4a967f04649b349cf87320e4c26f8348908319c40cb8840895f3bd487381852225087e25684b1095e087c94e45538aa6551a3c9c7930d21268608080ff003d267e9488af0933b26745aa8c250bc230224ced2f716ae17645a6499b83ea0c4a4cbc455279d263e109827c931b15c42af805c905720ac1e0498b848e192c11f49858cb608ec3304875a30a247443a917892ff14d429d805c92f70fc42e94975802a0fcca2249718ade17ea4b2c47312c925b610c884492cb11d462f496182ca093a4aec3a728c51cd639a90a292b754245c04957811211ba4a8c52911f612f40f2494d8b9a1ee2074c00f000603a24a5c58b0b2a00724a3c10d200524f66d392b0926f239454e4887910e327a45bc47f116d185e3dc86170c220cca499c56f0b1524be2c5960c925315bc3c895570be6185cb0649278c2217ca48fc56f0aba0172488c443227d243e2c38cde920f488c10f4905993e517c5e5490384d617449dc490189624e821d8c3310761012e19e804a91ff1f7c63e48fd85de0ba45e848fb8ce649ba47bc5810931016602c894a8d470164351469580b21a5234fc0590d3d1a6602c869891eb4a4459148f3887e4bf2478c2db2a4523b606d80dd16e123a606e961291c7121c46fc43f1a9d23561c885131b1520fe6d2883e919b54245bf48c19a722d0245cc0ef0c021f4c56348af8efe47d49ad48ab8152349a451c6170659226e36c86db0e161c7cab2489185c61e02441c58701624a448f68cde90ff02a466f4873851e09e2395c72b28b51f2e29e87ca90df0f84b1840ab80ae02ac428c6cd0f922142436c2ed03e25634948485180b20b5c24291f70246532c062802b27b120f62f79618905f131429e924f0b7e14342654767832e0c0c7398da50e9b05c4265452d8a5a344220bc6d90fae33dc9f883238c0203bc3e94321867a53fa0a0c7c72995016602c847906420c8c3b3849b0cce0a743c4878b2b7247a436680ef0282240407b8d39252625c445788d5064b18ac3e94323864201641918479133e199c3b341418612050409a4321864a0164191847902820c843b3849b0e9a3a2c14b8e5f0f160df43668135089216347768960864b016423c8767053a0c9440b805908f20c8420b896d0d2e1d3472f8e8b06fa498a192c05908f218e43b3814108863a2a191c05908f20c94191866924e51fce32f86610bce14c4199477b8cba14dc38e805c8c27186c9a3845d0eb2184c2ff47598436566220bc947082e226a3a7c66f0d2e0b842f7845508a615842aa889d0b160ab42e9868b0c271654199441780b2510c07086cf0eda1fca1dac61d0c26017218fc27f199901660a0894d01ba11fc18f832500b21da4200405982820164417898a80b3050402c89850e9e23cc18082dd082e25fc47e81410eb223344a683b512ca56ac45147598282105c4bf8059130a1d3c47982dd129a0c944138e2f1156228a20bc1410e9e23cc4a6847f076a259418f83250eb2228c06e84010ed21dc420b892b11991d6619288668e9f0504428894c882f1824192832101f2105a356c3f11b990ed61da849102821a3c49a82a306020c1c47988730e9e1534356474f828201644c2867f091624bc0a08059130a260c41e856912f60f6c3a746ad828225341da84910d1e0c04479830710e64a5c466893500b226142ea95731146051c2ca897b080f02c40fc8cee876b050431588cd0c3225fc02c8985063e0c8c4a6847f0ef615343ea840711460b842b787a5107a122c169892f012e0ed498a8758880f11fc167820f0bba0384356840690b7083ca06477b8282124494488f3129a18ac31788cc80b305043bd88f305ae12143338325064601623bdc4850cee199c0a0832506461dec4bf858d12ca1c9438686cb0db221846b79291011e233443993470c360a0c2ff810b0d3a1ee422f883d1a6624bc97683c09063)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34cc6fb8dfb09221a3c4d28601291d03fe23a878f1a66585c539403f88ea0c9433782dd252e16d424d878b0f1a1b343538d331b8a2adc109827f01fe102408d803f0122040497740ffa52e0b7413f821305fe26cc28f86430c8a18042ea926d0fa637549f9816f01fe13ea2dacab90a5a32d2192c4751a02126c3c586cd1a662aec53186711aba0c946b182d9042609fc03881dd0ea609a2269c0fb05fe11d416d819709a616d4337849b122e2d246668b339c0e15bc0108d871b4a051405a8cd0922f0bfc24892890f7f1a3c2ce89168f1f1b2c36691e90f164a4c6888bda8b6b03ec26980fb08ea1efcb0b8b3309362f744f3849107b21e3c3c6851f0f5a1a9c321860124f616042da47bfa3aa1efc5f04b93ac2e2d1a269c19705b60bfc23a831f17264a5c00080a9016a008442288fb041a086448f814502e206f40f281490b0254fc5c884d306292e4e23a849b0f161e3c36687ad1a722e4c5ca8b8f07b235744ec85810a3e16d2538c2ff08ea37643c4878b23d2478ca9486cd25264fc467b81971a7234cc07786011bba1f4c68b8a709bbb11d468b8a608bef03ec664866d08ea37742fb8dd90f121e2c8f486cd252637dc6efc92b1b8917de07d866d1bd647a48f18ddf27da17dca6983d9079e4d7c8d04deb88ea379e3c4849a9bbf03ec6648ddd291a09fc23a849b08ea1e2c3668d391a660f640738a5b01ba40826eec2ff08ea065c6ec87892a52375e3c586cd1a721e248f492931bae15a45f14dd78ad20c7c5ca4dc7850638aa0a0c2d70281371669c8d3314c9356607a82f31b952d263c4878b23d21b349498d391691261e4c3849894ab1e243c591e90d9a4a4c69c8a65176229525b0d43d0f163762588c1970f660084674803312a10756178816503a92c3659f801e961703d44864ad789220c043478627122f188c48f461d8d2e114c22a828524b217bc16e891f12161874156865d122e142421b4ac395860f9c5c8882d17bd2b0e922892101ea2d220d6cd33012e06b2467c2fd0c42233a52cc6cb288525960a58fd08e7334e452c46b9a46a068207dc6b901f61ce448d8b0b16220f8424f878923d24a5c9498ad68e731ae407d873907ba2c2a009c2f900251d6e23c8d59125634045b746b981f642f435c891b161e1d6c5888491251216540a38ac28eb71a045b08b0d12ca1d6a5b0cc7b15ae24ac561cd011585246e23c8dc68e730be46e246b981f642f423b86b9123611dc39c875b8eb62ec449586cb1a722b0a48dcb11252e1d6eb0b8ad68e7311dc586849b2a061e243c58ad723d2478c3e493f119ee1ce407786010fa62b0a35cc4771b8d03ee1ec80fa89a71e243ad8dd6823f51c457140fb81f642f408f86b909a64a5c5b044d388ea1274269878a8d73047c23a891b08ea12743c491e319ee18048f493f101de047c3c587d30d71350e48582ad19d52ec617e82832a460a947154b61893e1e2c23a943d16c1246e48d8b61ac2e2b8a35cc7c90d712cceb0b8be2823f047c24f44d3a87a2ce221ac4d306de10d20d2cde7034a3e440e48f8695bf14446f94ad5818201dc0a24753823600fc04846b9924251c456743af85ba17bc2b4890b050a0ab499840fba17a377c35c80fb1bba11d41d783e305ba548c3a9961717611d4e16e82fb1972520c30085810b7e14c419992590bce039c3fe897b204e0ab432c831a875f377c85e80fb093e1e248f4929105ba548c24f878b0ea61e248f484751a860e7c1d7833125262b5235cd0bd01f6377423a86b907c60f9c6fa8c3915fe2124aef82f90f161804b0b95b901ba1b345d780ef2c0e1f4c5b046b9893e1e248f490bd1bba11d42d291c10d722ccc2c38dea8d7311d435c84750b062b7a6fdcd3314e137de6998a769beb0f8c1f38c4e9aab35542164ddf81f6377a56fc49f0f12478c8f48adf12424fc467b83231595377e1ec8dde9bdf14cc2df40fb87b203ea6a1d29315b11ae624e878923c6350a07dcddd217a03ec85e913706c63774205849f236e1e248f18def29a616042df8569071e0e0c1c485331e2e46848c680290d724404b0281792bf603026f7c49f0f1247a423a92911bd72b94495892115a103ee16e849f0f1247a423a80fb1bde0bf46fb827f226e2ccc0a7892115952cce9488b3281f746dc2d291c108ea37ac6fa82fd063644dc49585af01ce46fc81084db09da03ec6714df7893e1e248f48df71bdd37e668b8b369bef127c3c491e925221e2c366878916662c5ca218e2b04262b2a6fac49f0f1a10ac03c85870b062c7406e81169bd7161c6f54df185223bb458e4defa5222b7a6f5c58315cb585c5724de7a26a43f40e38fac95bf585c56f4ddf892a11248db4ddda17a1244180868f0c464a2428683331bb71244180868f251214349a049418cce250200dc4e70035376623a831c9b07360c7284dd787b251aa65dc2cf1975252e25b894a907b0a1441e47fb89a61fea204c2fd081114be163852e8eb318543ac4cbf85da32fa0e8c37703a1374e3c4884918b12596aeb832b12c9051e2aa8dc3028e11542b083330faa37323d8c2c927651c2e3d8872e839f0bdc94980f5041e1b6436d92530e161c7c0e74dcf9dda2fd26e5c0db2c25371e17b80b129f537162c784792905370e17081470cfd37062f792590cb618741994dbf81ba58a26decd33150d36ee198830e9b6f) (ReplayFast.packedGroup 6 0xfcb0b847515b60f64475431d84120c7423a849b0f161b34b0b950916750c76104831d064a11d424d878923d20b6c0098301007e1254083852d06521ce633880f72a32423405494a70b36110c2b78657113914b6009803f063e13de23a849b0f161b343c491e9102e546414880a909ee023c0914325807e11d46ec87890f1647a4366929311810c7e0cb82db060219c42cc894926de1a3440a890310810c76104803f063a11d424d878d08560c54b0b951b01b62af218ecdd90f1247a4948832484c30c7c09a4209a17a24ac18e803f04121ce423a849b0f161e248f4880f0f921b34000950914e1082618e8013007e0824009852d08ea126c3c491e9032e0b6c13083052a3202a40f184f702de05140108219108108260cb82db04c219c46ec878b0d9a23341ec82091242274c5c180010652053405e852919c509863388599259258349b78260863b00fc18e44fb87da3bb43ef80dd09f51e3e3c7807e8e732d3c1ec8920863b0c7423a83150936205c14e878b0d9a0e7c93983ed1b590c766ec878923d20f64948831c8d8b143441f401382be004a2fbd617179513ee2008297134510262f7933087570eac200409382e2024a192d29315b5004e0098495064a102409a449d81ba3032204c03f08ea127424d878923d2125420484fb0bee0f9c5a4862d9986110c8db45f79ade2f7a27dc47513321272204c475093a126c3c586cd1a7234cc3e484fb037e51c4204852d102e0a447768aa48a5b11d424d878923d2203c00044fb88ea127424d878b0d9a12ec6f88816897711d418a449d88ea327c68887890f1647a436687c9252634e4a388bd1170a329417e831f04fe084cabb8b270e720bdcadc80ef112e09dc28a862d096228b42a0946e864b004c01f8495026a11d41f18325093a11d424d87890f16523471186cd1762245a24ec475093a0f9c68884bb0f121e2c8f486cd0d8a4fc469c88b8893b11d4590849b2b9e577c3c580ef0c021b343e988cc88132e5418f8b38864b11d424d878923c60becb0b94fb29a62f2c054858107ce12ec2968adb25c629b218ec921158d03fe04080c0802700fc00980ff063a0c940a087c30f121e2c8f486cd0bae36f20a0ca7d1a661b343c58140864b15a43e187890f1617dc71184fa863b330c23a8325198611d4478856916c210243e140ff8026125409a8475093a1f0c3c586cd12b603fc2b48ddf063903fe3c586cd1a6611d407f8dc51576283c18e40ffa87a03fa4adc47507c5127601f8475093a3404534831f1709127601f8475093a0b742b4941129fa245e23a8d391a662aa452e950304fe29b224ec475093a126c3c586cd1a6619b4555449d85fe11d40cb8a9b09350f8e17d88168027256c01f801282832124601401388ea004c0a083e32aee2ada1f1caf5062a305a0a0c77d028211d448b8849093a2efc1f180f5130e30d248bc7890f1647a436692931a6615a45364141892a55dc09a401388ea004c48b814113330c54572414197a20504652491788ea245c3e1878b0d9a34e440b831505ce2bd44858ad0922f305c478891680271df44cc847509361e248f4929315b611d4009499988ea126c3c4878b176250f460a495b807e11d44ad899909361e2455b95032616125455c8ada93331ce43be96171799256e23a84951a02256c4cc8ac3062a2bd2561c47512560c5456849999332305a4adc95b1a024c2c24a8135133324ac2218b7101ce26624adc7390efa12545918c131256256c3658ab9829e244255bcae5062a29a6b0b8bd082834a4c8f48140922f32943c18aac8efb1f0c3c491e90bad1ce659b8ca3062b0bdc40b41098b06494a07dc2ed1b3100fe85e8109007e1ce407d858d08f231cc18a87890f1647a436692932a122ef45b7957705060b641098ceb18e903ee23c8d170e7203ec084803f1ba60bfc8f4952925260ad46e38bb88eb71ebc91983fa8e731ce4084803f08f2585c3ad83e117711d6e084803f07c234044958b6c8e731ce401f80fb08f212743c4878b23d21b34949875b177a1df455c8a688efb245ca1e8bba8eb724ac490929716dd1ce639c8109007e0bec3ad849f0f1247a48f193f119ee03bc3be8c7b0c021f4ca3d8bb88efb52944908b6c8eb70f746374109807e042407d8cc90eb50426084873988f20beca4183c929f5042608480fb007e11e46618cc90e721df45b74739893a1e243c591e90d9a2ec494995091679042623c80fb007e33243ad8ab7093a1e243c591e90d9a1ce40849293157306845d94739807e03ec664875b093a1e2c3668ab712561ce469c81a116cd2ade17f8197093e2a6ea94878882132a6c0848a6894e707fc9054a71a8e22d5a52ad50d0d951efe18192d08f2b165c6f7478f8d2a1ac23a9c0b3016a007a01fc03f21791cde14093d08bef1e243c5879523d21cdc94987bd287a2e922dace230d9513eea1e8c2889a70c1c24887bf29c510263c4878b23d21b349498d39168d00fe01f866d01f617dc2c6840905fe11d4269957712162b0c5a482f31a222f7a269c475196e34443c58cc30d9a34e45ca44098b1a0bfc23a890b081254a40cb8325864a3762204c4750d961e2469c8d1110922dd2192c78b2b86295218ec7890f1647a436692931bed03fe23a8dd7063900fe2fb866d01f60bfc23a8a7109a600fc07f961709361e2c3c686cd0d4e)) (q (ReplayFast.packedGroup 6 0x29fc16e81a705360a14a08885714fe0c8c5378ab5149623144d64323850a084c204429b834e2ad417d885714fe2ac49ce82fd042609fc71587bb135a147c54f80dd121a0c8c32141a794be2ad42c194d3089a1f5a08ec1350536047417f890b0226069caaf870f0e2a2f5494986df0fba51ea38acc7b294a1f5c36681a117811c3e08981a70b732f6407a82d32c66321a08ec29b034e047434b848b0b721c3694986d90d9a112a08ec1a7023a2db4381d2930dbe1f7463d94d516550a6e0d3813505ba5304073829b091619fc2ea870316862dcc43292928e0733fc4f1957314350a6e14d8cff0fa91be6241803e8d8f2b745648889165516e65938bb6834f04d449581a688130b74204444b834234cc62b411d822604720d3c135022655dc0d3844b171227540fe94d1206e4b9a225d577034e0b74a60844b091619fc2ad80e701b654042cf85832059112ead0829b941e28420d5cd331421069e5c69577195e321c06d81a10bba1b3c38994cf146904764988b2e8227215c089811d14fe0c0454f80dd034e29bc17980f503562a9c248868f0c021c6a0d5c0f505e6565a0d3c82704fe4a5c2218aa70bee34ea08ec1a7023a06ac24885e505a6283c5db84f918ad06ae089811d1ba2041c14d848b0d2e06aa14dc1a70602044c14d890b141e31a214dc11d020e374431c81ab88860b4cb19905503fa286a0d3c11d0226215c5cf893115da283c5fc866b0446306c607860f1809047644e811390ae069c0898a7f14be036c167848b02d217543f88aa7135a0474525866b0e1a2ac208ed29103ee4b5436c829f0df1044e0d3848b10ae044c5a887f105a62df407b963316e5044e0d381352982122c0b485d50fe2036c08e866b01ce568c51881131449047606d82cd176224bc0fe814b045a1c3c38a91e90df6331c14d81aa8227036c16680f72b3600fc089829908961b0436186c723d21dc436687110f5a546420a8413023a089c11583c7079e06a431d85b8834f069c54c8a5f090634e436591e9252629bc94b8739154d069e3ea870301b60b4c5078bb705e6083c94986d90d9a1c440d3873302391c0e38187d5941e2daa381c8570faa4a5c3818a0f18c231a409f8c568fab283c5fc46ad8d9a0684640444d8d9a510c54f41a781b6083c0d342238ab615b43f587d50bd61ab20d3c7110d9a048408e8227045611340d38222925f24c44e1466b860e15b4497866b054a20342f3927e925f12dc2ce892e976324c458f4b6f8ab615b42e64b6d92622b725b3ccc716cd2da63d2868e96cf4a4c5e44b61a6ae09f2466c2ad056b0ad410b8cd0912f183c54f476f8296278a386c13f153d051e3b781468217225c085862911990eae1d5870c96930b2490a4b3d86562ca259dc58503f2450a499c3db292124a63f18432921f02c44874693860a49b49f78adf0d25166e183892908a6538c347859b12652cde4418b2a9293065c18382e3000202ec05a835d19d223ec48f85f302e22522593ca6f188a2b7209fc3ed10cd04f609e813f0e412c1e2c189528e4719a430283ed0e461a1a228c39f0b061142572c58512a50ec623d839f07ae0ec23aec585073e0f6c3ae478185c21e02561c10720b9031ea2583ed018d1d76058875c83b30a7c0ec4141828235ba3b3c2df0ecd0c3617581f506192ae62e28cda829f0bbc36586cd029e395255bc5cd19b52aa62f583329347268c1ac4a9b8912370a451c595114529c61768d08863f332418f4a69932a34ca507c483012e34cca2386d2802307c400849b7890657623dfc28f0f7e0a324d1c877130d26662d8917292db065c181896c930f143c92681e692c30e6c284839292b7000c05b494d8b66474a490c3ad226d245e8879113075a3cea481d1531e8a0eb48b248eba8820ad46ba48b98c320cb239cc0f7007d1c0e478873889f7155416e94eb0b321ee422984fb01d900fe3818d38802711e445c8013007e585c23c8bb51766126c06e88170f160a44a15483f907e112cb0b48978aaa370c2568896919b189419948c181b603745b348b9892a203c44ec92b0269225e2ca87e6901f11e4009803f101e126c3c586cd1a72205c1488eed16cd203e4078b688977166425d480f901e5422432d337034120fe179860919952056a468b06901f1b343c5884918a91edeb198b748e730b7471785ff0bda4d12381c0db269d18b616b8195035917be16d92c88a5b059482344fb8a0e16fa192c555064912ee38187b710c911d607c860d2405082617085ef0502084c99841418dbe1f749cc401382be082401f8013028211d424d878b0d9a34cc23a849b0f161dac366878909f629ea009c0130976082401f852d092a03dc18085f7211a242c22145f785b2041c259821304fe4fe2296c4bb0412004c01f8475117a37643c586cd2c2e34cc53644f786c6501225dc209007e12ec23a849b0f161dac36687891a6613ec69c8a5a8977356c6808a5c87cf1fbc30d85ff12e614443dc8df2864b15844a6431d85e22582104c209063a0c9485e43d98ce20c1c703819705be1c0ca4480b300420514ab18828864b11d4192849b0f1247a4009830105be00fc24a810707b2333418f873909ed0f66192801306023a5401f810708ea126c3c6842b0f1247a425d89b701ee4174826818502290c960098475007e1254192831f0c5a0f9c2fb432588ea) (q (ReplayFast.packedGroup 6 0x4a40e381c329790c8eac59226861f0bb468542f98b3232f2166c2f728ed09ce0c48f6e845b02b402b885084130a949dd406b80d649a402741d9a2763c4a0e2c00512b506ae0418081003d0516404917480f746947d883c7236100d601a857300f5042e23a8777273101ee03d803505c619bc09a810b032e333417f8b32821700d409a81c500f6042c2b4883d0c3a0a14a0781b9020e374482f8f37209e06ac1d69062821701ec0e28135028a00d42b4810a828b00d42b782e306520c0456b8569028a3a54866822f088607644118a311436183c51241d98886208c4f1410b83b22f540858bd883b30764381873283b336fc64341cf8a1a01720e2c89d00f506ae6338b0903ee28420a2c45b08c62da49b7407b806a04d403d8569028a166cabb81ab16d62d0c5c38b8d039e27520d5c07b026a00d42b4814505fe55dc2cd819703560714107959d2a1a296450d41cfa52605342c186dd120e1aa443f41c59782278ca21814d0d96241c8f48d0e83572f64643820f14aa510a0a2c03500f605140d58b43171231ec5c684d316fa183c5b941ab838a051409a807b05fe00d40cb81ab039e083c4448c6909065434a1841cf976e120ca949430838b051403d803509a6374406d96290df22eda0a2c13500f60bfc01a819705c6252401088fb123e05c40a28e731719051601a813500f6252417f8197000202d40108845041a0b8c4b68145037a05240e288fb123e05c473941c598da120ca9f407b806a04d403d856901ce0b34abb81d9038a08240e786fd1629073e1678669039d071606d95770b1a0c040838dd11d2a354c7df8fbd059e076410781c516122c7c24182f32c1d07166e881c511362d9a0ecc22d15b901ee03d8569006906ae0d58cae80f701ec0ec827316862e1c3818b8c84e701ec13986c705f231a459b8ca685f322245e9830f176d09ce03d81d9165e31b45ec92dd090634e407a961083b301ec09a8ddb1ba20b3406d86f904e501ee01a856903b20be45648b87171a0bdc03d430f8906547ca6a42f983b20be4636832b16110be60ec848305f2076410442f99a721b2c8f194d308122cf20ecc035252e15a40ec82cd96d62b244418b8683b3036c0ec82739612569463041d989061ce40ec422d97a6220c5db4209965e32ac4418c6c83b32c7c649888318c1044e05881d882172f4c56e89e30b0a07dc28f85b680f71d745b540358226159c01a807b02162a7c4958dbf14dd042e03d8035022629fc08582090e9e29bc1648ab5153e4ac4365877108ea2a9c92c83330a62370421e8853151e01f44d6410b80f62a7c03d8113006a29fc0858ab504230bbc472410b9562042c0a38a6f112e2a9a03dc035022601ec1d7813480f700d409a892b00f61c345ea407b806a04d449582d300f6315c5e08483012e571c949407b88961b2c8f49293006a04d422586cb23d20b4c49582730cd208844648bb705f64fb49f880a900ae03c4116860310262b7417f885313c601e403d80ad0d3e084406087212bf6064c9bb422d85f608b2139c035026a044c4958273028e16e2139c035026a24ac0838dd1088609cc5ec8631280e422a139c113006a04d44958dd109f609cc225832305e20b4c365963323d2331c63b429f85f61814470427396562cbc56e8147163e183c58a422d873e025c2418d330d961b448f491e30eae4fb434383c90765089e1528272835b07bc0ca82d3035906ae5ec885b190d00d60d5803514de03d452f88a9153d06be99b93f0835706ac08985670e1906ae08981350ace00d45db8b4303562f0406f80e71a66025c36586d123d21d5c0d78bd90bae2f244f194c10762052c5d68f2b0a7a10f405f8d02835f185c2c68add05ee2d9a0d5c567176e34cc367876d0e261b2c8f48bd516860b344648bc12c66503407080f301e20a6435680ad025d00d608981352aee0b742b382fd06360be419281ab1072297c4d68ab115322ad424182cf01b634e436586cf23d210ac389876d0d4e4fb49f880ef01e603c405680e7153e17743e6830f045a214c547803500f2063c0c586991fde190477587470a724f8c3c38fe883570c9416e82fd0636159c125866f0356227c4ea8b6b171a05341698d33090619a417d86cb23d24fb49f880a901e603c44568193073e02b439087250b8e2dcc108869f00f6214a0d5c1ab02960b342b3957701b6112c36886cf0df61c4c113829f035e025c63480e118ad06ae16683250ace55dc4038a31142206ac51a86cb0d9e0bec8f487130eda04b409780f301e202b450d86ad81b6177497d8dbb045a214c01a878e85f3044c09a856729820be452f8a4b1532120c4ca8d3885f3159c17c8ac914d22daa17cd5770d5a039c17c81ef1656038458a46ad8ace270c4ca81aa85f3036c4b241d785f2075a089c113155e1ab4089871b0e2a32ac42b8c19155e320413f821305fa068471586ca8d5b2f4c94986ad0db11cce63d8ca68e37044c42b8c190e36329c6408aaf170e0b3406f957f29821ccc5e9820f28511cce141959e8e37044c5178b87155e0384640471582262abc1698c812c6603d407b8bd3252e324a387c9d5041e278a321c27f042657442a092870a0e12a2226c2fb01fa183496f93988813160c2c38b2e86472f0414dc2d32c65069e5978bd902ca28d2070c5dd01c2510c08ed22d299d044e42b8113023a) (ReplayFast.packedGroup 6 0x15bc466802123f1190618194e8858b0b643214229858a08a2318c47f254d180e2b594c087670bb41d945bb813e1902291c11912d91376256894a892b03cc564447d86062542239c47d122511b608c8974801319cc004446b8e8e126a225d48d0f8d10265c18b710e562e021e5c1fb13890ece17d82f715e90d761f08a60856b16643dc86110765098636586cd04c24caa150c1e902e20af2130d1e923c6148a118d2911669088e0f889888407345c5ac41db88da112a07ecc1501fa2e92093c1270796104a0cfd35f02f6142c1cc41738df6301a050c671060e381c16f80a100422102050c2df032e028c0ce864119d20ad400f404b8026125411085c7009604d416f819705fe333405180211109012e025801280ef0c0c0b7898e809742f4336804b0ace01dc45e85ba80ef012c2b382210b8e01dc13f847909361e243c5948d0d9a102203bc04b0ace16ea025c495026a08842e38cc3002608842e3849504c2125409a82210b8e125403b8443020e2444846819f0096151c4d191cb23521e1c245879d0ada117c0b980a1263a0dbc78d404b8442171c24a8911020e110c17f804b08f2126c3c586cd0d2e076c2568da10676583446c8d8a83b743340b991ca80970bfc16c831b091619fc3ce856d0bd608c411d823908ba17cc06887510d5e012a0cfc0770c621be424a8443020e42348db83e101ee241203bc2210b8e01dc111878680ef125403b844908d6151c8e581db095a11e40cf8187032244247408f1a83b711e40b9819f8d2a16cc3c74173831a064486894331e3501de11085c705fe0b6418d8077095a488419d8db102e64d7c0bd8e8126420e5426e88952b6505ce10181e680ef08842e3807708f205cc9af92870e36067c05f870d08e61a520cfc2210b8e01dc0b9928726be1c6c17f82d906c606740cf80b5017a0d740f081db1aee34dc1508828833f0304743819f0aed05ce101817288e70f843c7420388f202a405e86a908e653ea0b9d22703cd01de11085c705fe0b6418d8309033a19bc245867f0ab617ac118823b047200846e182c106a2080ca6f81ab009602ec357817300ed012e0ce81ab018202d4025801e840703bc10187a103b6180c23c95b908e70bec17983e117bd080e10180bb017e082c3818394840706fc3d680bd0e061d3c30e875d071611cc3c783e104051eb606080a908f253e23cac0b506b906760ce80b30746027404642b5816a0ad23a8c0b50ea11a5e34b962f034226c23c7ca3b1aca28da3c3c47909361e2c3e494710b751dde35780908ebb277c50f8c7b14451d3e6a6874f13251d46a2881e702e60af23a7c8bb1a991d1ea15878a8e670db48d1471b9a3257241ca47158ca60912386c70d1a96334a386d1411b023bba384d23f1af256048a0470383ce078c28282bc8dfb215477e4617aba23722050c0bf2936028430b46fb8b06303237cc49521fd1b1e3ca826e8d7700eca0e46b9a0fe10448cc46ad93464662354cce30d2b127c3c586cd08f21a5234bca21143a21bc4d54203a18e46347a59137237e063410146958d2a03746b08a1e8d2b048416989af134a540c4d94641832e0b7cab1461d9f6a46a41e391b68c2f00f41e04605851a45b2301d1a10017002c7d745f7896212b431b4409881232422e3c91b01e516ee23c849b0f161b34b0b8bc5034229d22dcc1ef0e110ece2df83298a6209ba193d23b1aa9075638081d4864b0cac61342b9a4b218643a882b90b22366c02e85370cb50a7616a8ae4823f159c00940f3823e203c0798acb0ace0eca079c11f01e62b1c08f80f7158a11cc42483ed102e53e43c4829d0ee249cc1e5884281e7047c19280f30b1a0c9a079c11f101e2b341948567159e11dc0798ac7102e0a443958ac481e7047c566880f0652159c56787af0f161b343c491e908ee585c55e8667109e102c94b8ad105f6520c65c93f127da180c07980f1015a0f34939962f23ee0fbc06c86a28653047c566880f0752213c5658329158e03dc2dc8acf08ee1ebc3ad94f90f161b348fb8861015e02b430b45b9823e181455e930b15a2203c192848b0ae605a452084e30ab60f843f385810b7607f44da4329823e0ecc08f8acb101e0c9424587f1064f0f745684325823e057c55f411f823e42f41948013064a0c9c23b828505b2126c6a1878a864f0a1459c83270f12212458d4329823e229485e4327a3d24a4c57182fd064d047e85e85b90026159c08f83291669047e009856705b2171c23c961709361e243c587c9023e0bf4109827f19d638ac59c45c78026159c45e861c8b7342f42dc8b3108f237e4009847905b21254b0b849b0bee2b843c5896f166916e62e385b91256187623c96170c3a2b8a2dcc0130ae616e417e821304fe11e424d87890f1638ac3668a5303422c722dcc4792c2e126c2dc86b915b1171e00984950bee171a30bc0d501b21a5435d45c78b8e126c3c5943d0c2d18767928ad88c2f171c24d878b0d9a585c58d8ae31dda0a4440b95b91af62c922fbc48b0ae61fc42fb8443211a03dc07a8adb16de1f4a302c0f7107d171e23b8473163516e65298a4f2a06290a2dbc4c9276a3b6a27dc43d19dd134e21e87fe882b03e4304841488d71254224913e889711ac6d7440983422aea1d9cacf2c5e2b121d8d62f16f50ebe06e8b1a865358bc58c432589161a5a0e1c0f51136)))) (q (q (ReplayFast.packedGroup 6 0x76607e8c1518164a5c6df8ba481fb07645d282f3081603f403b8bf1056a331a0ecc07717e20d340098c1d03b221ec61480f710220de20ecc01301ee07646108c1d07be30a4678837915e61de437082cc87bf3094408846a86f3104c1f68c0a83b303dc205807717e20d341ef81d9286e0d6428783792105076603b8bf107be4682021c013183a07645ff87e118520bec0218c1500ee2fc466380f7056b1b6c3ba82b5181507660218c1500ee2fc41a683d703b21ab457943798b0e0de4579434380ee2fc46058bff06620d0c1eb918c8087004c60e848d00ee2fc40218c0b01ba0fec5ff833120124c8422d92992bce10bc9cb843088b701dc5f88c0b17fe0cc401c8f0300fa27e21fdc01310e23072021cc0b002601dc5f88c1d091a03741fd803108b602fca0b804307720d1c59f84df259a408c80c83771d89116e03b8bf107f65004adf83b7105640647998fd51fda0f7c0d48c210ad62a121bcc013183a16042c194e5185107a63138e3280ef01dc0098c1d06f210e443840778026302c06e8c1d06f210e403b8c2117fe07a41ed901883d3039c0f48013183a0de421c807701ea2e945ff8c2107b6220c2bd8e651cc61c9c57941e980262ffc60e8379087201dc61081e90026039c60e8379087201dc991929926fa020c022839b0af6136c16f944086f30de46054403a69e04821bccc1504c303dc06e959b052258ca0f4c3db20fd01de03b8c0a82cf0af40f440778026116c61482fb0cd20de460e847f01ba122c60a848d087220646128077121a5154077860108620fac20182610ed101de6128c7b174a0cac57980dd133a01dc3008cf728ce1f5c3ec80a90d9a10ac3ef8167022d01de00980dd05f6243407782130606307421c848d08fe19a4218843304fa01dc1f5846708d20d44a0c8a8503421b2c130d1e923c61c9413093ec8917004c06e847f05f6307407b829f2156236c42c8c2488b7004c1bc8c1d091e33c42528af30872302c17b8c1501ba566a1bcc013183a121c5ff8c0b08b630541bc8c2919e22bcc06e95a488b7004c60e8c0b01ba116c6148cf1252e2bcc5d282f71615116e0098c1d0872302c22d845908a611541958d1315e61b2ca218eed16ae51843938ba501ea31ec92988f7184911e636f931a88d703dcb0143fb8026307424383632b7d0f8626d874486f30fb433482fb06f230c21e6c48909490ebe339867500b90a561f0887b0a760f344718133052a0fec5798ae3161e0ebc6cf80f52c22223a1fdc3fb05da11ac4728ad888d70b2c07d43fb95a6229c574429591c614f443d83e102660fec14a9291110647a4396846b08f22e844538c0688f30b2c186446b9336308214ad2910db21b3423c81f725aa11ac14a8eed18b911e694891e90e5a1b6c38f8bb917f603d418e81f50f6911ae94891e90e5a1b6436681f725aa213414a8dce88130b249c592b087f7238c29e887b07c20fec4ee8a15114e28321fdc88313ca28e44538a1c87c310fc6d143cd879a0f4a1eec4890f210f4e1839424879b249ca7243b189c2150215ac3ed069a104a0e8c02909a20742116c22d025909861e694d283b34a441cf834d07ae02c41e9415f890e36120a2c1d9028a46bc1b9918e828b0ddcaed413d802615fc0a240f381e628842ed89d081e717642ee89d8815f185438e409380261dbc537404b8b1e03ca009c04b0126004cb1782d708f2098409080d901aa02b46f340938026340404983b08027004c057856b0ace340415a40af827a02bc2e3815f290e58bc16b84791a0258b406c80d5015a1f1c1f0415f827a11e40098d0102be2e3c2b98a6105a609847768b7482bf0f7409ec4791a02024c5c88409012634040098b950ae62994169847908d603745bd40af88f23404049815f015d02b68f191e90cd20bec9f693f129a633dc09e80ac82d3065c18188fb097a065c18188fb0e9a1522079c58315dd024e85e80f30b8e004c0b480a10ae6024c680847907f62e4c204d43d092d0feeb0b8b4486bb028c0cb82db0abe06f467480a10602162c34793bf08a6117c1e040938602047c2ce809282d3004c1ae85e509223404025847902d2297416988ed08d505a61fd85c700260d743358d01091605a42ea804b0f861e2c3c6876b0d4e18c45bb85d50c8a147c4e843fb81e6004c1ae85e5092234040258a6116fe03dc16987b687c30fec52d435d80963404079840906ba1d6c1f08b8e8813340420487c50096127c3c587c90efe296a204cd0100960ad623c8a6305a611ac101c0dd16f1047e0cb82db00423382079c11f0812163426e804b0026080c1f382b50ad611e41378611003a16042e180f314ba16e44e945c38b8619b4524894f15b51026025811f0b8e332418f8d010406297416984088b8f34042e346958fea136c2df467b817a0ce2336c5c30b722aac6ac8a6c8b8728ac6ac89e0824f0b5c33380f707da037477696130d9647a43b894ed024e546224dc2a52bf911de48791ed0599103e820904f02fe40d21f7d0332062061c81c43e381b6369a18ad29115c1080e101847709361e2c3e48817052219ea101c203023e340407b804b08f2057cb0b831529f22d5c5a380f3015212ea101cd010406012c1d8847707c5080e680804b023e1df45ca40af84062d4a056c3cd015e02b439286a3081e170c1f746438ce20c1c2dd8e070ea6) (ReplayFast.packedGroup 6 0x16ac1d4827705ba0aac15481330892107c3bd83630d8e134c29e85cb26f2124c1e183bd07d20e543b0867b0e7a34c48878965831a45323bdc13306060c6c152827704ea05c449581dd12da1a740f082550b260b743018449083e54443bd85bd0cc11dee32983c308821dec0c69159078e3e823bdcf73078e42c2220d111078e3e3a20fc65d0cbe1dec29e841f08811126404857f043a1b1c224421d92f60874082425586360a9413b827505ba04cca6080ef12ca4a5c12a94150df61eb4242873884ab240419188d904aa25f439249658b0225bca0a896492df494c233496d860651fa0eec1dd27351a5e33686972ada1a9a4b4c71d0eba1e0c3ad4965a4a61c6a4b0c30316c1256e1d68f7d23be0fa22d4c54d2ab216a24a8cbe511ca30aa4a7c4d902a1252e06d8124924f404449390228ce719cc66c8ce51e1125265d78bed18720ba4204492fa2723454895492786ce402248ec91d124e46f41b29192924f0dac1b3918a923b467c8bf83712355246e8a4915506d23bd2004c67f001225c2224c44922d124661ef845b0c0e1f9a489c809239d244606e87508e6b1cd4870480d8ada2032487d14b22be0dc48b349098d9a339c370484f8b56004c2d2884e91d70b7c475490785be0554475c8eb0379241636695d891ef339c36a87d105ae3c94a658bfc9193123421d83cc918b169402594d891770b2418740ab8b0a535492993a901561f5a454c48305ae2c1a44fc54112c2151a192c32515e122768488f1d021a40aa44dc0b10b06272a139c2df042e17a4120418184e63acc7c581811ef509ce1398eb103063aba139c18f04e5225e1b58f18912b00644ac4889a18e57b478a8ede8e670ddc39948738b7227b420389bc8a870a542a1832c8aeb0e149d2404b8aea012c61145cd860a17344c78872848f091c109828c910b0a344a2828e90ff58ec988858690eb43cc8838411208d21761c485468b0f161c43a891d10b921c65fe887918b51e9ea07824709ca1e9a437d08120f60d9483948639d7e3b0c1b88ec690b327bc4fb88559e4a010a41dc23f10760a32428c88f18b920963958c128f27207c63c451d8a3a148423b458790ea161c1b983651e1d161e782836d22f915d6025858715e911de5098a371106271a1d2cbed17ca11dc57342bb85762092046c199013602341d285748c5f0fb405245b98b7218bc0998bfa8c5f3164317821118e518be62c8793252e18bc5dc4793903e318a0cdc48f055e065c0cd879328491eee01a88108df3122448446278c4e08040fe86f88b471e443a385a30f75213e8a1884f102e119c59d86f8909f07cc0ff85c6909307dc0f98696908700d437d4841952a175c5464313a7ba0c4a414c0df0e2d035696794a4812b12143bf8e1d199e1f1c04a80d501ba02b23b4c4ad270519ce03c8cdd19b1189e339869703fe189a136c2df058220a4136809f0ed114ee29d81f70b851dc685081851da91da615291d08bbb4a442ee4755a52211aa20ac2e10cfe17543aa8133183e301c5fd8c1108f60e7c1f687690ee210545d08863184619a4a7647698ed218c2052c39f08f60cc41eb80a48eab0b8433f85d5087204cc6038bfb17da11ec1eb833129221d543b692fa8e5703dc47441258e562d4c5ba92b10d9a1cbc092872b16a62dd495886cb23d257d45bf929725262d12092c12517211cae099872a8027004ca5d470f80261c3a0d3c013034d00d600980349013004c404483f802625a215fc013057d20f6009957e9073004c6e8482b8026557a413c0131ae520660098bc8902f004c525481380262cb2408c0131951203e0098cac900f004c63543e980260fa23ffc01318ed1fd60098adc8fe3004c5a147eb80262eda3f3c01317591f660098bd48fab004c5eb47d380262f623e6c013186d1f160098c568f87004c5e047bb802630123dcc01316291ede0098c828f6b004c64247af8026321a3d6c013154d1e760098c408f23004c607478f802632523c6c01319251e2e0098c968f13004c64c4787802630723bec01317d51de60098c188edf004c44f475d8026297a3adc01316d51d460098b728e9b004c5be474780262d42395c013170d1c960098b888e3b004c5c5471b80262e32381c01314dd1bee0098ab28df3004c53f46e180262a7a356c01315611aa60098a248d4f004c4ea46a38026270a34bc013135919d600989e28ce7004c4f9466d802628ca335c013146919160098a1a8c4f004c51746158026280a308c013146117960098b1e8bbb004c59445c780262bb22e1c013165516e60098c668b3b004c640455f80262f4a29dc013194d13760098c48893f004c6554497802632c2245c013195d11ae0098b2e88cf004c55a445b8026312a227c013123110be0098c2e87bf004c623437980262d7a1a6c01315f90d0e17680f52a6a4a4c14993aa856b362c1a9839083b312842374169a00e406c1b3900e81fb1594010816880ef065caa540439816037403b8bf100861b041a64043802607646148c1d008603f460a843b184a0ad46108c7b174a0d0c8f18e2329aa2bca1a1c07717e2302c54280dd06f2068215acc0b08fe0f7c69c81a116ae2a142b58343056a0fee00280030b7602da1efcc0b00ee2fc406e83798d9e10ac1a6c7cd13f10ad6605807717e203745ff833107ae113c0478343000656fc060936b200d)) (q (ReplayFast.packedGroup 6 0x29e45078be484a7094c5cb82ed11ca2ea2129c1330fcd07a65cb8c7b17dd040e5f78be71e4a2fc2066c26300e205ec06681e921824cb4131807102c64f6c28b851502b2040a127c8e50f99040e0778103019e10b4246845b0fce20ac94986db0e3e094c1278919041e0de414283430ef90336860932d04c601c437a88d724ee0c744af846108c6123490080cd248e0dec09a8035095a0bfc16c82851c0e0b04a1995af2b650dee1458035095a12e42fe865a863b098c038831c83d34304131807109220dec0f4817a86f712440388327063b033c08143198922098c18087ab03d249da0b5c34b02d61044843836b20fd0be607e8134853b44748b285b322e10a5e2d588f102250a4e242829d015509c6241876b0d9a3bb406e83ed052e0eaa136c06f1ee909a628f85211692314212ac66f1bfe44743df94b5050d02862dd8671060e381c3a9864301420b7c1ec924300ee023c70e8269026616ec33883071c0e1d4c0cb864301420b7c1ec808d04aa25b402182ed059209b450a8c71177608049ee830a84db190c134813300860c1c0cb85bb0ce2381c3a980a105be0f64046825512da490c03b808f090626dc36586d123d21d5c136929317b909b632183070b7619c4703875301420b7c1ec924300ee023c36942698b7619c41838e070ea6065c0f1864301420b7c1ec808d04aa25b49218077011e058c12d8e1d0fa9096e17980f525261b6436d86cd0e3e218412788070526120c0914255804209b2049c0930fe10946aa08cba8227089409a80350faa044c01a882d0e39044e01a87d501ea0bcc336825104aa125c94986dd0db61bfc38f85bf0b021664409882702260c7212ac03501ea0bcc94986df0fba095430086070c1a203c3c582850d6e096a12ac6870b0216fa128c03504d20a1440787d50cda03d412a849725261b6c21595dd09ba14e412886010c1200743f6878a84a300d407a92930db61c7c179825084ab00d412a425184a20a4c135c4f90f6909a601a87d50cda0b6407a94112592204c24b92930db61c7c1bd8607101e14f412dc44b09b909563ea8c7b101d064e179872103265432112c7bb044a157c16b87e91c1e1eea112c255026a00d411242558f76049412a80fd28ba1b2c8f485dc84ab1eec09287790d061672112c0fd04fe084c16c881119d61b642ee420d930e4cf20b5d1b523920dac8d34159ab821ccc44b8f0c81e703cc0ac8a3c825f21bc1b8836b20d9047e07a80f7176903f6099804581fa047c495804519da1c6a022c12f0fae01143008cf6825f50f408f40fd823e00d402286011256186c31580fd0d3a04bc34b8485041a05ac88e420d824a1ce43c6412f81fa0bfc18d82c30d3a011431586290c4a047c49582f9097609c413780a90176121409786a70e721aa2097c485025e1eb439c875c825f04bc3a6875b01ee025c79b412f81b634e40a595390d960a648f4812e81fb0bfc02286290c4a19c412d80fd0b320c649b7869481fb00d4022826501fa186c4958265006a1a5c20f93b50e9e151c1c78d9482d707f43ae86ad241e176c28f863c823f00d43368035125601140b5822501fa083437d40fd808a0bfc16d81971a4e152405d850d19d2047c07e8744844b00cc0b784c1041a1bec16d819704d508360d194c082d724ac01a871d01b601140b58265041a1bec0a5959e841b011413282db032e06f4010826b017e08946f1416b806a05ac37d82db032e212a0b5c92b006a1c740b595a1102105ae49580350e3a052c0b584c91a1a02f42de81e682d724ac01a871d0506124c407411d91a205ac0c288ca808b04cc01a820d125601141418449093e1bec0cb802105b619b417f811d092e39cc12a826925c5127e407866d09261c72224c133008a0a0c106892b089200d438e8035101e19b437d849381c21ed2224c31905fe065c22484c31621122e2448034889701f409b444982e20c0c0cb82db004223ec265441f8e1250ec191c7351db205fc263426986321e5405e85291c0233d40c588c684ab0c0c84e922104aa05c41d7852884ab078c05e8708841b19dc02282831256039c2bf8133101208343a880db205d0836141892b0cee20242bf80e701ba40ba0acc67701e6287c2f089d6823b065c16d8303004223ec0228671003a22b42f980bb19d101160ac892b026600d4022871d04aa007438d4045823a04cc01a81590c8224ac022820c84ab112ca38420d86060954408883d090a5174a9f86cb041a0a648f48277198e03bc3c693f10f46127a12ac0db04aa517436586d50fa21dfca46801d08cd095633686fb03fa50fcb104045826600d40b8892b06064b8c0cb82db004202f405d811f1a7e06f4019804501b609a466a8ccf10220f6c40341dd892e51b4245411d826600d40ac864102e205bc181892b0d3a1a3418d94c1054a0b0c13b80ef03ba09bc10e85d5023a1c7438d84850dae4fc208ec0350556036c12a84970cd60474a2e4255a82a0aa433641dd85560774a0a866d055219aa0eec75b0e3606bc699415992560c0c34e813306360b74152827701de09d40f0825503ba15ec2cc82ab02b250544b442ab8df61d7423382a985f6372a0acc1590bf200ec060425581de1a7433686a728ba1b2c36a91e90fa24fc433584bb241e0c8c30841dd86060c6c1528275125607744b6869d02e2095430185990b26) (q (ReplayFast.packedGroup 6 0xb1a10dc12501f60b7410d41f1824a03ec16e81f104372c0c61f82eb081107c60f88125049e0bb46d18445252e0b24129830b0e5e1b34111814707aa34cc2b3821a84470c244a441f183e20a9c09282ed0446102461e4223824a03ec2398a8b04462be20f8c12503e20b2407d856b127a30ac4ff8c3d15f21c2c18641f1854e049407d8aff189a0bac2398c38824b03ec092826903e20dec57f41f183e203ec58082a705da249457c41f1863a0bac0f881f514120a9c1a1892515150d0e12782c91572094ca9b8e48863b03ec16e831c84d303ec16e8269063b2c0c0fa8a0a84d3093c134812501f621ec1648253063a2c0457c889911622b0457d843b05710c760fa89ff132a4ac2163c61916aa10c2134c125189a0b2c61c824f05ba313c43d825301f62bfc4588c4308760d0a092c0fb05ba093c1348011296a2bfc627812503e221ec548857304a60c74a4a426981f60b7412782690ad20b1c12983d9152a07c458143d99b464a5c22242c781f60f5416381f109f22be21eac569059213e4545426981f60b741278aff189e07c4548814304a603d44618c3881f70ba41768269058e23946f4833301f6094a199d29718690bbe36682ee85d30b7417688e5187d09a616e830905d22a540cb82ed00622204629856905c615cc6278c33066600845058547040209a43df911686670b7412794b5106a2d92174c307049e0ba4448878114ae23bc39786cd28862a2a174c2e905df1cbc3de42e98d9a50f454980a116c6510c61e422d85da08b46b842dd8592485416e82e90ad20bbc1848211151634142b3895085d3207417788e518790b7617788e51871093e01a84dd05960ccc3e6824f05ba116c01a84dd16ba0bb449282a6849f094c174824e866737a43ce42dd85de093a160c03509b90a9e1ef82a702662fba153c879187509460f385bf02e24ef210ec21d02662f9a10ec011043a04cc5f68be511062b9a10ed4b5043a04cc5a5421d88fe1224a2186cb0d9e47a43b6821d292a15bc1ee95570266166c2ea8bf304a255849f693f104a62fa405480ef0c3e05c421d89292431087609980110581086e5ad9443185505de22a961e82d7123442340c790c6031c80383772015031e1ba8373203500460b586770b56044ca5a801102660a1c24488c9020e15a406385bf09321fcca6085670aaa14c407682a305860a9c88a8db129c2086c13b90648023031c00886590b7d004633b85ab02d6044c24480c7002219fc32985be8023031c2df86770b5605ac08994b501ce0b7415382c3054610fc46481070ad2031c29b85312876159c1a08db102ee0044afd821c83db13b40f6827781ee03d44f0421d8312245c13b821b09da3cbc1d68ff68437086c5d580f701ea01f42408b9c8313047c82790351f82087482040118cee16ac0b581130c9a14c415180c7054e36c40bb8537087e159c1a094b50ad250ec97c82dd1192041c3e58189023e103c008421ba06a05fc82041ed9a463f1a0c4c0e7020e06241d9821b04ee07b43fe8bab121909de7fd90c721ce08760bf84ec843745447fb914720be104447641eda9ee0eb41b280bf1e81062625591132222443c1b2825282d715842aa84b5006a12240b581890a62194c32c83330cfe086c151827504ee01c410e4189818e16fa0b4c44b02d105ae01a8489018e129422e8759066614c42df40c7818e00d2085c0db1221031e06385bd0ac2159c0c485e702161f8c6a0410b818e16f424481890cfa1e942b085e70f42042c05e8567026623242b494b5273e0d0407390a703da1ff4476892f02d621d48d191991f52351c8bd41ed924e124c20f846101ee1b645f48a0718690626063810b017a16f46d184890cfe196c33182a3054e143437a81e31a55042e06385550ac216f446494b503da4e7c07381590ffa042c32d84b5020e2eac7e4410ba96a031c0f685bd11924e7c0ac87fd01ce15846d185690b0216ac2f383d90f4253041ea810b0ff23f3c7eb81891d710f567f78fe91fa234d475e41ed8ac216f424480c7094a1174a5a83990fc6179c927875903da0a1a063c5bd087e23242b494b50912031c2b381ed0cfe039c16194c1273e0f543fe849f083e03bc2418402893f10fc2b494b50b56107c24181210d961b3c8f4842b08c23f147e58fbb1a6a0442230cbab0c2603dc4208be914e228021eac43f0ace56fc4648587214e10fc2b395bf296a15a4a6086e701ce23241ea844b11da03dc09743d5825e0f544c08651123a05a427688ed031a10448cd444b8896404c1b2900a88970dac225412f825e1182249cfc71f8a0f1c7a9448190a62ecc535898315b11186840906f06ce41da225c3712009107e5f28c2b16b620a461640c78896232421f85e70bda195c32485d50ad252d44aa805d099a159cadf88a30b6e107c50089ff141627f44e689a70cd2031a20fc41f04f212ac4ef89dd0c5e2782225c8c9087e179c2f6939f0cae0f642b494b509121604337895500ba13342b395bf114616dc010810b0b0e112c042800d001e1122225c4890cde00140038449874e0fdc0ec441f896621fa085ca01137627fc50589a7021607c4129957713d5004650b89bd135200444f643d98bda21a21d5cf6720c20f1c8314343868607e41bdc1f514090d0e6d187e105d6102461e848118550c762ea82512ae6120c61542c197da) (ReplayFast.packedGroup 6 0x6640de88450cfe08cc004408b85ea087c06380350ad2122c171866f0562076404584a10cfe11bc94d83f7087210842a3810283b30bd405b806f03da087c08182b103b217ac01a8569091615bc1588573018e19bc2a38541087212dc224430981ba0afa0ecc035091615bc2b980c70cde17eca0485cb074e076217ac015001e02da10fc2e30ae607b427492a50416087c1a442e9813e1ecc0e241ed89160b8c33f4189826600d2063c03505c615bca4a857305d200d4171848b018e0ffca4a8655031205160a2839b0089062601a88c90ad252d4a4a857301ce0b8c24580c707fe1954099818926f20a1c6d184a5297e02f433d8001116a07b417a830d06123d6c80e889b28710c360bf835e86133d7ca1c889b12990bd67f58f5707923fc20f6c035296a04cc464856907c60bd445d88ec83133504022892705ea24ba063c035296a039c2b982e3119252542b783dd0ad204cc17480c70a12191c32985350a16011418494bf017e19ec0de939b020e062488a81ed05ea2452184cd4905ea4452063c0c705d3504c1058d7d254a087e0028003293a0302063c0e705d24de42898661087e01149d2821f018d0ba607382e9008a10fc6a84307a0aa41fc2d8908885eb252c1f1820109d90bce6448c8f169230220f8c2f303e2444a179c5b30b5e458a10ec21d1ff50bae481887085d305a4460894b07ca33e214fc9f713f60a7c4f742dd864624ec6c642c793e22d2451642c18f821ef215fcc0718f232344a18c88854f03dc60842698f26301a12dca27103e27d2129c5b90906223c090825198220a44acd421f9db613b20f8c5ad223104ae23283f31aae007a071c1f11099024e3538d590ce901de1288253012601dc3f780e280ef16ac04980770eba24c424a80fd01c71fc4453875080ef058c180803511e23a543f8835d04b6023c03b40938b5616341808671006a09a407e89911072041c095817b1b52003c00180e301260b6c1ae9243029a087c3a24093aa660a9c6ac8092854f036c7dd412b8b1a09a407e8839090a51746ac8dcb0d960a648f4953f025622ac04942698b1a09a441c82931ab21fd2149c2f71b9509a62ff87ef15be25ca129c2510e4a121412980fd252e170c449878e84a709443928d590fb10946180890b1256093e3ec88a70f6d08a66ac871a80ef065c17f82db01fa01dc6978db0844751b4409421d9ff20f1c7ac421b8afe13b4079900083d73bcc830810d1ff107a648d94f71de20db48a341599a3244120a4c5a3008501f603e8044828f0e640ac80448287589c022413f80e63dd2081c3950b0e011207dc331008b03ec022877d02862fcc081887b04a62f9c09f81ea820703ec0228103027f052407d80450efa2f9c0a38b4b027e0874153414781f601140a4877d02862fcc3c094b5060e0c1415382530c1e2fa40a380f5074904fe07d804502862fcc42d813f04a64a5c5f4414981f601143be814317e6368c02280fb17ce1df40a18bf303d22d2c10d83ed17d210ec94b8149054d086e07d804503d22d2c3be814317e6200443385d5054e524c2b6855b0546162ca1241e981f601143be814317e615cc53c85670f022fb4183893115cd052642d8252828703ec022814304a60bd40a48be90c1a23845f3414983d2052415341e9808a03ec5f3814304a607a40f5c8a717e107a602280fb11921df20a4c0fb008a050c31c81e8828703ec0228143020603ec0228be7029215cc53c81a10d96478c0f594a517d907ae02280fb23d24fb40f58be68293011407d8be7029215a453c81a10d9647a49f681eb83d602c457341eb808a03ec8f493ed01521df42b48a7902860a9c4f5825101c2165c2c98a9b1695052607d804517ca2fb402280fb05f6220c2288a0f15ce02a40008a788287011407d877d02862fc4a5a8b410d9647a49f880ef0bae2fa4310843b02d5050e02280fb05f61df40a18be90c4210ec0b580ef11d22f9a0a1c0fb008a1cac5f3412581b6566a022c133008a1b64092892b2526094a092c37901b6333c1604045808a1b340a1837901b65174b0384dd090604920a1c6cd008a16ac495811319ce1f32022c04504a60bcc07a803509ba0894227814308b60a4c63d834d054e372c17f81488287011412982f3006a13742428301028607ac3ce960f0293242c1bc4143860200d426e82a728da0de416c831b008a094c07a8149260a050c18c93110c2a151c3844149857e151c8484143820e111c8464045806a13742428225089e01141a682f70526116c94b879d2c1e331c5448378824b159c21740fb8286049407d82230292101c57b414984360ba412782290f020524116c2e711c908a610d8573024a03ec1768229148e2b0457c81ff116d08a609281f905da0ba418984090e2e0ccc1294223828603746158149843615cc07d8a8b10da2be20a1c2c9024a03ec0a188e7148e0bb40fc83110e5e1b3444780dd1515050e10d82e30752093c1748891055e33eca4985d50286094c241812504461cbc36687112bb2023c0de8149045208b40fc8921224d08b610d824f05c6524c09285ab01f62b04a5a8239054e151c73e89ba8447086c174824f028625dc129421b8436101c092421b824a03ec580885f0d0a07c617688af0e5a1cbc8f4822c824b04940f8821b01f6093c43d91f30592088c204830f1869088e247843b02ee))))) (q (q (q (ReplayFast.packedGroup 6 0x6f20cac195059a1c040eb42f39a3235fc38c42739b1a090e308866b18f619d211ec34f04850696199890b050a0ab47098559034a14f41b341a5850a242c16d82af0ad60ccc4788133052e0b9c1568cfb06ba06941a6827301a606f4b09823d10721af432f41a58266242c2b588f10fd6330c3fa855906660a141568e13017a36241b385bd05e606921aec28512160b6c19988f10ab204cc14b82ad1c260b9c1ae807906ca0d9e3318661039e16fa1b2c0f50a62132c2f4824301a64b921aec0f5069a034cb0942739afe09cc660814486670b6c4858133052e0a1415685ef11e2330c1ae83630486197406986bd107247dc36591e927e20cca1b1c48506bf175416b86790f8e1f3c8f486ab19ce4a4c3e1435d8ca61934298824327e6132c1a7d5e71b990d3612181b90bd2041c35e927509950d0e24c843f11e615340e784c4866f01f442943358872347a199c7890fb611aa0e7c5c9039d0cc615794c286431b14348431da25a43d40bf90c2863343c4892817f217d01fe1b1807e86270d8c292431186c60fa2187c363066d0c361b1833486130d8c1a7404586ea0112179c3d700890bc61b9804485d70dc402242e986de0112171c36d00890b861b5804485bb0da402242c786ce0112160c365008907c61bb8044825704ac8d1400983e2002215fc37112b50aee0c784348573538c44a41f383e620c215bc5bd07c10ac628583b0852b122c6e1425589be5572129c6f9006908fea5a803483870bc40e1421f80060c8210ec3af0e9107fe1d787f683db4e94b05814483d3000417688e5153a0bb447281ff03d221b458941e983d20b8445941e991da039c7fa41bb953a31fc63c852f1805035606a945c82d347dc64e412f89664baa039c169087612442528169117210ec248861908aa265c216807323f605a430c82950d6e21ec097858d050d066e38082cc81cb071417a80e4825f04bc0b4c58d026904be21d88b90c320ae4097865b0be252d424884a5090e1d12097d4f111720a5428293728257421c20891c8818f160c33540a58a2e01d40dd407ba18e3bd40c5911280a307d41008b1680731d4c0f3400f800e003c0424009a2de45842d89116800301442b9856905c6122c0638009017e19fc01c80010b724c6405e807b037a00ec94080a5008a021403483d713010296940848b006a0e1421c94bf047a105410e80dd0f2501ee33782e3091600d42b480c70012014425085730cfe00e400093190baa00840998079033601ec21c821e80f70aec1f581970b4a36dc2dc8045088a108405283d7162e32342c78d9680730e3c2a3400180a20024171848b006a19fc98c8573017e04cc0638569000222cc0cd81bd25020bac73e890310e5000601c82e3006a002405e8133018e15a42d2819700020a348b882550b66459201cc2e3091600d4028867f0baa002405f813300f2031c2b4807b037a065c0cd8039087208fc2b480dd03d20bcc28f82c7025e250c5114039818e0b8c245803500a219fc2508009017e0084337857300f606f46db929b123e0aec2b4819b032e4c6405e8133008a1114210841d0a32019c09580390a3a05a40f4c56901ba0bcc171848b0cfe17542b482c1118a27ba03dc2e3091619fc004928103d9014601a8569018e002403c81331b4615cc171848b0cfe1754252848d043e15bc6be80bf017a117c6ab8177047e034c0f4807b0a8e150484e9287010206aca8081e7106e03440778050847f08fc08b86c10d8647a43b586310e2e175c606423f822e1b04361842b23c61b3439882392562206c50c4239a94a305a10fc3092132094a0f6d1651332447203dc2e3006a15a406380091b4607a403c866f026601ec0779311020e362c1c880010a1e014602891cc825f0a7c1634051809601446dc95f480f7008403d806926f23dd4097907120fe41548238f691a8e421a097c1e71f1203dc02889c116422c8c28f91c680f70e44022812f121e0a3c146872700f507a604f8083007600f425981bd008a4e942a382e9032e04bc03dc5a5013601ea0dcc92d20c9050e44f81448013087c00481450ade031c2b481430a1215020dac48b1a3600d20a1c21f0012022e1c981428013087c245803505c619bc00480c1094219fc2ae856f01120084237929b258e017405b808b167e07a2045c0350ad20024099848b05c603040dc809f0cfe0084250866f011211bcaf380c70ade4a6c2fd855d00ba022c963821f016e06d40f6823f110a15cc047823905ba0b1c23b829f1176250c0fc89ca8473122c01a85b9057e105423d881f110d07b610a82b703d3108456a40b78a2e142c081408b8ade0b8c00088cd1075002600480b70116008405981970ae6031c24582e3013e16ec674855d12ba19fa004c1ed011602d401080b3006a04cc0cb821f018e007c2918239051200240838439084e07a4022400989160b8c05d8ce90cfe0024a9885fa8473022c05a80b3003e148c0f680b7006a0b8c0998573018e122c33788370aba11b4083828d1076090c11c86fc84673bec833810d1ffd07b605b808b004202cc2b9848b0cde039c1fd95e729ea11ba05bc4a10069002617182ad042a002204dc0f700a1022e24582e30cfe022c04d80b700de0bd4245821f013600d42b9866f094200842ae83a708de4a6c1fb843903b319cc022409b818e122c171811b0136) (ReplayFast.packedGroup 6 0x64c1259449020e03d405381c90152040433581310db61dd423a8644820305948208659208d029e01585bf0a6e12640c986a90bca029c41c8107289220640e980bd0391029e0c985e50d5200ac478892b02b61eb41b8874c801b00ac0c985ab0b02040400681131072029c142812504e20bdc0a5812f0e9a567440c412f825e372c3f8412f82ca04ba0a5cdcb0e3504be7229398824b19d4335870f089a1aa2053c02b020200340838839014e069416c890b055a049429e833302b207b483c907f058241c2092c02b06c6072a053c193001a522c2d58113012616f40ee400d805604040c982fd11e2548c141892b024a00349b880ef096604bca39814b03aa193405341d5832600d42db866d0d521a8c35384851125052e0c980350df6205c0a4c2930eb9029e88a8035014e036c7e9841d02960becb09866c814f064c1f38494801b0bf4a918283024a187c47891fd2c3a433c0068003018214ac0534125854a126c56f82748203064c015812505fa548c1418621054a126c13a810123f904962c0802b0b7a04943748149050a0d8c32e41258a9a00ac01a8125034a0a14485857d2ab2139c6ce41258b020754a60812483bb1324a5f8eda83ab00ac2d5811301260b5c35e85bd03aa196c21e833683ab16ac08982d7090a07720a4c6030ad604962d581130326024c09284670e0656743ae4125824a12543f881d5029104961b8814b02490cde19b82f98f861ebcace8750832700ac17c81351986042c2d5811323ee1b2c36a91e90fa2052421882f9005604d4661810b0b56044c8fb86cb23d2052416b82ff0cce083c0c94417887a432c27d43638b560d8c08941dd8baa19e43e387cf23d21aaca2e8149a5261fc2062c035029100ae08e81dd00561f4c3f485ab287a044a015c1dd0b56044c16b8485287a1b649f88ccf1c3a51c4062802b0f8e1f3c75280ac83bb00d408e813501fa114409a81dd04fe0b641098ceb082e04d40ee821305b209fc08e8ceb0db203f43aa41dd88aa00d408e81dd006a113c09a4455806a04d407e8223023a0cac38d4453806a1c7433683711085114624b832b1025027e382809f0181113e07e832b0445112e16593b288934a4c38143138eca0c4a223c8391585110e0108766886b16fc3f1810288631bdc3e1442f89ca35f2215c0f718050fb61f68772883f0fcc69e440f8b4a103a20cc487071a0e3c25280bf08be1c62209c1930d9510062aa80ec87cf07bc353431f83de18b216ec7f50b8631ec23542718d461fd424a959d08d506b69268708824b509c3fa411188fe03741f680f705f6175cb0788e111b61b6436d860b0d9a1dac21587750fbe1004088841304e2135401782dd061a1a842f1411d823a049445e8134824b04940d68839020e0c7c2219064863f04744528134824b047409282850269049609a811d063e04940d688bd088620e408382d72c66415483f841f0ffe1edc37087c303de35bc30487b90db616643ba9089078a106208ec135035a049433b811d07ce10ba08ec80908860472217c1ad01ce042c41c81071f990fbe3fc83ee863f04d418f842f035a20e409283011216042c662431f885e06b40838839024a110c09a831f06020b5cb1987b90f86107c74a852c885f10b40928677035a110c09a88bd122510b64788134824b06b442b80350f1616ac0898787117a03f438e83e7024a088a0d6c5ab035a4a5c08941ad826a124494487ed0ac615940d6441f8cea13e432241ad892253ac94b82d700e6107c0d687c30bb21f620d6c0f5035a58cc3dc41ad81ea58cc3e286e1035a191220fc2d7090a19dc41f86790db21f3c3558eed25221ee220ec4670cd6052c38d4053830a014ca0f888a804f009c0c5807e882b189c11243478a020d1a207c0132285101e18c82c10639100e60180430bc22d3a1ffc0f517390fee2df826d02050fae8f1823882473bb40914247848e0a3a091c1231546025c62e43e9a31a3c5c02291be87cb0fa41f282f105d63be21f4d1491dea01148b043e59de207c48a643e19dfa454c178916487bf196438a43dd87ba0b041718f0887bb3c44178918087b312349af895f1a790f5e1f180e7133a4002190c3210d1d080e06d820287ab114c22a843b29410ec68db919105e20bac1608f1b23964d848d443a588a611541d243a78656125a1d2d2d908590e6e6f287bc87333c943dc4395a2c245241639154872703d41c980dd0f850e4e01a8ccf06f10dee94887f486f303d43ea42cf806a042c167880901ce15fc81742cf806a042c1bc82cf0e3a229c3f842cf821600d41bc82252a4e1f5416788b11dda1e2c365807323c650bc24b4379999e1ed208ec57f0216039c81240c9a24e44bc16e8eee80cb0474064806486ef10fc66b437183de0dc21bac2a326a50dce1e283c71f450dc60a590ac85a31344017830e8387083c16881c286df0c0c0cb92aa86db123421d95f28437039c10d436b8d7246d21b4cfb31ed210447d4436782fe03ca1b2caa904a50d7655b85910031088e2e1822309290d3e0bb848d077a56fa1a6c0011a5d0d1e00b824d0f3107ce00183468337066c0f9412585ee0492199c6530c2d074e0b2807d1d91072e32e85f71b9107260e981c90396071c82441c99ec607247b541d3a07e41640e98f64859b41948ab841122d5075e10982df0042065c2dd83030036)) (q (ReplayFast.packedGroup 6 0x58e43d800c82b722d400641599b4600320a5ccd70019052666d800c827b4b8400641378e32003209ac48d001904ce21d800c826310e4006412f887e0032092c48f00190476252800c8227128c006410f890e0032085c34d09e1040600680190a9a2ada07fd3c50d1503561478008818f0a3414e40c58942003205ac00d1342107a055c1e70146490c07f830302f5029e099800c812b0184281816c811b141492840779ada003201ac00d091a145428b8436803b01a47ba401383ca09b40f1400d826a003407e82ff0026023403b8035003a1c7424b87d51ce6083c0b19594803b04d400680fd05fe004c0468077290e1c6c09787d2801b004c046800d044a00d404a846b003a204a04ac095006a004c1d340958026023403b81a3001a089404a899528b902563b780ab0e35004e053801300e601dc04a88f1011a00d4021871d12c61e2a053c0a7002601cc05a89630d061ffa05ac077012a004c4788073011a0312053c01300e601dc04a88f1011a1d1c491874c80270234009800d044a00d4073857f1012042c8148ff30b66407a04ac08d012a00d409e8095011a0a2a04ac013001a08940398839020e035484885b32109023609a892b014e02340068225006a02d408080c703ee025429d4101801a089401a851f0201031e0099140816b00d4092866c814f029c05a810700e60234087943d0db24a4c1bd40b580ee0b7ca9140a7925600341128393014e4214059c5b320b9029e0099090812702f476d408d80ee0b7c006803501260674059808c812701dc0508135198603f41c982ff032e004c04980b525564dfc765905d21220644121409380ee04d417f80fd0b76065c16f8021106e4ddc0db883280ef01dc09a80fd006a024c42187d505a609aa049c135014e01dc07e94710f8e47a42248093018d029e03b813501fa029c01a8101849e203a053c0a700ee04d407e80d5001a08941c98035105604b436c86df0f921f74a3894a5092d03560398446814f01dc0068225082a03f405394710f8e47a422481fd018f4a4c33a40a7801a089401a884303fa19b203bc077014e170c01a80958732204a049c013001a5344112407780ee215c0068225012a171c04980730f2203dc0cd409580ee00d40538813018e11ac16a8094818f00d44098301121633b424a40a780ee0034498822480ef205c01a86fb2522242436c402b8b5a450a00ec0d50929004e009850b026a007401580fd050658740bc8df3125603a437e402b803a04d4009944905fe242c009850b02f600ac0388207003a18e409a800d044a00d40748697247a07f41c986fb00ee0aaa015c0130a1605ec00194572892007409a803519864b8c69f80a3056d0076009850b001a3e02009c135018e029c015801309b602f40068d2702020a149ac87e5003a081413841018056004c16d80bf020206f4157831a8203004c469802b017a349c16d80c7001a089418d82ad0602043c2d08ceb040a1f5ca52846a818f029c216802a814f004c26d80bd001a4ab42a08507014e079c01a8135040a12a411140a7801a004c26d8541096e02f495681e70a8e0e3c0638935014d031e00682251072041c18340a7840a0b72015c02b014e003409a911d05060a1416740a7826a586c01a80a711b20072053c00d044a212405381fd08ce205c07e83930225029e01a866d0cd6029c4b34093801a213c1124013826a00d4063801301fa0e4c0898093092e01cc2238107209a3b2c0c2866c8127031c080801301fa0e4c0898093023a1f4a097c2d70cce083c209945c823b242c114409381fa18e4006822500ee242c0494113801a04241124013818e044c3f78283001a004ca404113818e040401a811300e6111c41c81071b22242c8268ecb030a1a9c3518675038619b2089c0c70202043c006890b00261694207910d1e3e06140494101862e0bfc18082fd0201043e0068225006a0de424b888d102504066c686a3001a004c2d2820505ea4bfc1c99092818f031c080830105fa09ca080c101001a00d4336861128da1a9c162824309b6003486641019b1a031e0068225006a0c5c063832309c24ab4866810f020224ac11181f7081d043e00684e1255a1524015410185ba003411281f721c2450c2c281a6818f0c5c00680c704fe090c26d90cc818f031c35180fd0515031e06392910db21b348fb80db0d4d031e01a866c814f003406382248057003401a9392801b04d408e802b0b5600342df80a7034a0a1416c890b12560ab4089848506be185a053c02b001a1264080807d014e04bc14b88f1021e1fc445382f8825f029c0c98035025e204c23582a9092904be015800d0b7e14dc0ad8101014e04bc015800d0b7e14dc0ad8453014e0522097c1ef06e2065438d40a78b5600ac05380ef119e044c080800d0b7e14c40c980f50fea04bc92c81a504de1c0c18f87ea825f00ac05388cf0fe216ac089819328ba1b2c8f4837a8203029c015810101de03d44678674820319ac17d80350cda0404092c675114e1912080c035026219b2053c00d006a029c080812f05ee0494336867501ee04c64958dcb0d4d049600680a701ee040409782f7006a049424b87d31256052a092c02b001a1264092412f8056003424c80a703261a8c23580f702490406015800d0932064c07a81010d4611ac092c07d026d0406015800d0b7e) (q (ReplayFast.packedGroup 6 0x25a091cba7114e3032037c1650baa01340378123002218e424c858108960b2413c827f979e04445e2406f82ca1754026806f024700440539231008501be0b285d5009a004403786d9246257d4652406f8d9a48c43ef8c90809b013400880a709321604037814f0246010c13f8ca5059222c4648427f859209e694981410db21b347768c7c8247053c03784990b02029c00881230896090e0a0824c8247053c05384850246305c07b82d72c663032091c2ed029e048c037414f807220bc29e89550932029c0bb86bd02ca01dc2878d9b050d048e09188a718fd048e29e856b01ea00fc1658039093257d439586d90f9219e42ea81651c6e2dec2e882df0f4e2352037c03909321604053801100de025c5d382ed02462f443958bc6824700e435e8bc702d603740779612812f112c17d809723d2478c2eb812d0d0e053c5ce40978d96339c5cd406f8072010c5f182ed059201bc3658eed178901be8f491e30bae04b4343814f179d0136047803902ee14f4008806f009a029c05e8083048612644aa8275299a0cd497485a9082e0dd422b847109c6201414381ab2b76034c0918279012e09fc02189e714e229d204bc09714ed09fe04b881d14cd09e65cc8bbd103a2eea091cccf00860b2433281228487004424c95591dc24ba431b84e302c9013601c820f00de023c121845f026e013408380790022029c05e84991a3219ec2c082790352518416e885314d6050455242798b0209e489880f720a20f1c7b24279849a0b2447e830b0f621cb491b8bd0849b010c60188a7173901be047853d0072051c0608499049a01bc1078f74849b00e429e8147028a004424c84e51dc21f8a0e9c53d1ad612620e5c0390ace09fa0a7c0ef0c0205aa099c039039504be8d091ad05d6460207dc4f30a4e4af400b409b81ee0ffc17688e500c631f201cc0390cb204bc099809b049a03ec8df8f17008a0be48c640fb815e0be404f40af85e20bac78e409f9e1207c48ca409b807204bc32c82e9039a0c5a01cc133025e0d1cb0583450072429c0ec4039825e0d1c1ac81332c16193432980fb068a0d7409b84650742136c05e80af040e09e411f8dcd065201742bb8505013e003c0e98039029e026c8b9427981ce0d3a057c279015e20821a7c14f069e03dc476435d817e0d66099812f068e582c1a281d8868f04bc1a283e5026615d41ac40fb81f604bc1a2834707c90d6e07b80f5179503ee09781332c1603ea1a3c0fb049b04cc2ba41efa10a0bac84840fb868a04bc1a380fb0589053e83190610582417a07dc3590c9a0d1c1a2812f02660d6c07d814f03b201e40f78279059245448718853049a2efa0f7c12f068a04cc0ec893907760f7c476834e829f19341a2835c81f704cc07b835b06b219343298347025e0d7c0b1849b03de0b241b180fb18ca4ac4365814f10290d8e62a8c7d0f3e45921afc11f01f603d45df435da2a210448a3435b81ee0d643268653068e029c097813307fe2fdc6018279093603ec06e81ef182a339c367876d080a100ca4f8737264254aa1acc12f068a0c5a1a7cffb1fee0b047fc4347868a04bc0ec8133025e429a1a2c1cd068a0d1c09782e8868b4ca412a83450df90d36282933a868f04cc09782f8858b0b1483e4345826612cc09793e9063d0d0e5bc8111172908f69f9823c866f4f9c9178152866b04d4098811c86670edcadf431f863e58ec9c882e885ef0bdc6b3431786660c5a18fd63b063e0cce19982c105d646b218fd63b062f463418b91be85ef0c7c20382eb05c242ea174c2e905ee0cd41718f1c85d346fc8d082e91e2d0cd617082f686674634196d18105c24652154c28d065a0e52152c2a905490bfe14782fe865b0a3417f42a985520b04175912c863f0634203431b939207d40fd8a50862f0b1c8d043078002010a17fc2ff05820bac8ac4301a15e443c8a7836721c50bfe8a682e1228d0bf62d982be83e7137c0f986ea85a718ec16942f986b60d6425681f2839307242cf42a5854a44ca17bd1ad03e23c42138c27107620bce01e949885bb29f49d98aac85b70a3c4c7828c81c7029c0718c9b1966248c60f40e3814e038c16cc12b06d616cc2a540e392d6304c65080e314510b565908aeb04022702138c27107620d1406042719e3609c40f8807d01760b6403794230762500492686eb2272471c7a69103219206a416a427185b2399405d806f01220ec4138887685b346a417191b685ab16c427e42d38b820d1a016c4d9035200b20c0c0f102761a7c37980f502d902c60588180859f2bbc1e58a4c839306940e49362858b41d41609084855f01e4a9681f111390aae264821a8553448489282e1223d0a9689482c7224100b61d6802c852f010c541878317f90a4e08783c108be0472145c6990dde05b2142c31123be4f9a08dc10f0236484a13fd5af26a9003620c800c84eb0f64006427387aa0032138c34f001909ae179800c849f0d74006424386ee0032114c335001908961a1800c84470db400640a5814a0032107c979001907a60f4800c83df524c00641ed956e00320bbc177001905ae0b5800c83ab232400641d38a8600320e5c3cd001907261e9800c82bf057c00641c3914600320dec8f3001906de46f800c834f238c00641a5865a00320cdcd4f00190656a12800c832733c4006417b8fc200320b2c86b0019) (ReplayFast.packedGroup 6 0x6940b5801f014601d405380bf021e05142c4833b077202740aa93791d9a05f405d80b1059e079c287813f1eea0af41f7896d06b5057e137854080eb05ac1c1837f0a124d8400f84db00ba15442a6815f00ea39bc1cb874082bf4d841914155826a4f6c1a983af1619007e00f816b0336064c0e087088127093410082c90e52025a00fc16b0336024c0af84ad06a238a46bf814d026e11941d1801f028a50cc0d594bf042a03440d6822e803f12b41aa8e290a1e00e400f8d2d298216fc1298768803f35fc09b83a308ca0534053828f051a0554117825f275e007a0d6c25f020d057e0af84e700b9069609893790e11066e284837f09c201740afc3a11afe04da049c16b033606940498d5f02be117c0a5405191ca01420d2cd192b920512049c571131a1f8c28b809303cd066e0b5838502624de476d415f84d60e040af416b833654540b581ac833705ac926874e82d74934b0593610a1204d40b584e1064505ae0b58544832701a49ca417d91123b343fc85b30ee1046608c877682f705ec76790ad032242d20bdc17b1df20634773417b831652b20b5c0390295059601c819a829f138c0e7402ba26e00ac8a0406180c2017c81f412989624f82091cca30422304a090c00126c903b65438c23141e300206dd1e923c6331ca698c16812f32344728c2281130e7c1e8887d0ebd01ae1e1844112ca063414283ad1e85013604480a7024a004402685330b7a0a3c0d2869105720a8c03580970ad65304006893f0435025e00881250112029c0268539051e14cc2de81a50d220a8c035857f07ae0ae407381930436025c08980db0c46132c09494c1127e0c041c380bd01da03cc8aa83c91f3503ce1e283cf1f3903b688c8fa322b643ac85b81fb0c69036e1518125049e041c06d81b9017e0cc204bc125009a16f40448011014e0a3c29c824f01ce0cd408e8107071e0e0c1198cd5078a07aa035c48b08010136092808901ce029c0c98011009a04c40358149020e0a244ac81dd09da09dc7e0406b8b7e16544aa8021024a022405381930d1201ac08785630ad6159c137821d05ca17440ed406b812e01340c9806b0716139410581230691025e04480a700220a3a035c04d0022064c04485bf0b2a044c035813112aa025c9bc8e8f0205025e07381dd043613b40768fc1044e09da026c5bf0b2a049404480a7032600440bd8159023a05dc094804d028a4a5c19394bf05120aaa035c19306c201ac098833502f604a41c8406b832605f40088089014e56141b0812501ce01ac083824f0b8a158427185b7012d036e092824f1dc25564974863303490226053808901b604c429c856309ca159409080790ac203cc0a0d46110a504862df810302ca03d6afd8f748113008409280db0262029c0c986710022093c14681410b2216542de805d042e02240ca82a3047a172c07a81210182044c4ab4121804207141fd811f877a0d2207ac13126320e1405e80bf024a064c4ac8011014e0a3408383ab029e047c07a891701ee04820a7c56b2b9205aa044c1410b22165402e821706ca16f40928193049e256400880a7051a036c0988107004219c434481cf0b9e053c16f857d02260ef410e808902ca02f41c295c9075605ae264827682cb0fec060414f824a0c849158dc8828300440538125049e0a3406d8193034a1a442df82ad054614cc1c7836524724d0c12080e51afe0302090c27707fe07d456d40db814e049406d8565049e004430240db824a0474238817b02b2029c0c980110282036c0a7819328c2048436591e9133e064c176823103261cac47a929725260c520a7c193024a04740ac8471014e518409086d50fa2516402182ed0636102206dc0db199e2a8a0a0c17b01ba03ca094c42f24be082c091c1c5018103ce0c980db14f6220455140db81b62fd45348ae881b721b45828783163502960989378812f03cc2768f5d203e0f1c80a4011802206dc0e180730a7a00e4026cdb524be362a008c097004212640268123007205dc008828102821754271864b014a083c111833502d64ba422c847103a603bc12f8263032e11f40f182c30152036c0a7820302421b2c36791e90e2605941158299025105969f88b94829f19e43e382ed2581036e02183e31c0502960a085d5009a0a04091801101b602940218b5905ae341a052c0db0282192c2ea804d05020b240528b8502ca57d424286d6814b0b24008814f05da02920a7cd071949036e0a085d5009a0a0424c8581024600443d8814e814b036c24c804d0a7a00e407b960f25ca11c403c811d028e02940e9826d085225820b2c0110c720d0c5c1414f8086121416b86790f8e1f3c8f486ab28ba175c5a74141809a14f44aa803902ca188425a84e511a9048e1418097837a138c112406f85f611e42eb404d80de0cd42388457041e013429e80110072029c24c89550b02105c0a084ad09ca138c2738565028a0ad40b285a900f202f404186f5017e18041ba8287100a20dc4c580d30246010c0a7957b012d053e4508ba682470bb409192e501ea29dc5de8d0913d1048e0918686828312641078011029e4ba2091c9050fad01be02680110c7201bc30084990b02048c176814104860bb443086cb23d2331c9498bd0848732944708c908283112c34387d704fe050436688fe824700e424c8581014e004402181230486)))) (q (q (ReplayFast.packedGroup 6 0xb9c028804b00ea10ac84940959afe138401c80850a8e0ac442e814d02ba002406080a700760712042c009003e0174a0081d880cf139c714828d051e08bc12f923c807700d4147828d06060024032821323f2007c04581310206136c9ac827d09664f1c1914035806a002400f803b010a019c0b8816f02323e0404940858012007c042851102de046481b809382061e5c0bd406786063b6c49f864103ca138428382bc8077002404d8095003e024c40180670075026e04d84db250d026e01a8009003e040c0bd93bf1a32084c1ab82df018200040728dec812b00240428de10f41021676d9421127d00d6004801f010a00d4049d11922220f148894035806a3bcc40181910316456415890b0810b40dc037c009003e040c76d833b0f41019e1e284ae80773bec0c8818b030a45bc85b82b121d500d601a8efb22c606440c2837322de515c8754035878a03cc77a84af0322515c8b04009801201e401a80670076013403780a7076603dc6dc8cc680eb2154192406f806a00ec03380110ace029c026806180c221e442a812280c3300c63e881d18fd00ee004803500de029c01d820103fa07dc57482d5148a11fc0008127008500ee030806f0056002401d810f02b60472037c01f007601bc898912b017a0f1c7c9406f817a002401a80670076007c0308391010a01e403a806f11ae3e7c8ab83c722bd021663c8b2101ba4a440fa86d918221b340c4816880eb020408c8cdf00f201d474781750256063419c82cd04ba095c00d4075872201be19788231a320004053826907da214c16b8c20807702143008009006a019c1c5806100f2007c05f8137073a117caa680a70076006403a802b040207dc0258aeb00de2bd2042c009006a019c1c5803900c201e400f80bf026e0e74053803b0292169403a802b040207dc02594d915e101d601c826908fe214c14882c90096307c61187231821019e1388039088901860068271007b00e42a34035807a00d202ec0110a6614e40af403d807a0e3c01c85470ad6002412a813500f2007c05380bf0ace04dc46c84db0aae119449a8785086e03bc08a86c123d20ecc096403d803e00d40e68131062d00d609a814a8013017401a80a700120e2c04a4009807a00d400480a704e20cec00884bd051a02f404e403d806a00242b58d19007a017426480670d8e0212004c19d014e00d400f805d017a02541c5833b035601840f3809d012600241f982748013041c0048074812702f400f805d006a029c04a806103ce0cec04e838b0dea0334219828d050e08fc04d80930162414c84085af210502c605890570b5a4162058c5b10b66423a049c43301260acc1b5409d83ce0c0c1504095817a00f41388085007247bc990806728020dd412384c88127304443c8c7880c3018401a819d03560c0c04a838b067601743d0882280c3043c00f8035007a06741c5833b0356020408c85f3013a029c02e8f7926da041c030828d0992346400085f512fa038a030c10f003e00d401e819d07160cec0d58081023217cc04e810726da3de403080a700ba02c422e8133017e02f41ba92ed0c7e0b9c049836b05b204ac1b4835b030e0f1c82140b1821e007c01a803d033a0e2c19d81ab010204642f9809d020e4db47bc80a700ba02d405893be816b041c2648287016308544c280d0813b04d41f980b52a1601dc1da921c80c300d419d87a1006a06740d58061020e0c0c04a838b00ba208a04ac033277e381c68c4061817a029c01a838b003e02542a5805d037e02c418181df013a3464000898d09de03ac063806106120f1c3a586ed01a903ae04d905281ab03ac0b68f84818f026c82840b1806a007c19d805d0f42078c0cb8d19013b42b46b38d69078e0c740c190d8812b00d419d85f30a1a494201ac0a70069023607b83fe807700e41468107011900d601d801f00ba00d41c88039051a04c408386c7011b02f4063807586b60eaa01dc035010204640ce81ab01060c0c10c801b007501ae9858c0c807703f41258035003e01741c88131007206fc1d4803b0992359c14782210cf60274035807527ce1cec2d3808d063a025486f408d8306438203ac17d063101ae0c6817f03fa0cdc878403b817e05c407e8303033a00d400f805d072204c401c8079075204dc4c6826f101a11942a7803b00d619ec03a814104d101d606a802b044207f40c68337232901ae0ca9250807706ac10c839102621bd492580d101ce375401d81e106720a74035403b860654f201ac01f00ba003c138831f0072111409a803b1272019c357936b026e119421b80350dea153c74083c3048a03f417f403b803e017415282f700760214ae482710072029c1b782a880bb136c02e80bd03ce081c285830302cd017625e85f30119007e0b581a5067601d4058813f003e06b402e83a103260df4087833b067a06dc9bc8e6f033a05520dbc1932b6d032e06583f6835b02c40b58075027e06940c985170e1106960b58075016204fc0d282930a2e0e1438441a582d601d4149838502624e04060419b821e0cd20bec18321ad04fe284837f026e0e844bf8f80816301d40b580b106fe0e0c14940cb851a033c0658209048d02c60b5801f262e14fc1c2882280eb02fc03a409d850a0c640c1818d21ad01d603a809d077e051204ec16b013a01d41be8563086902760b58075017e) (q (ReplayFast.packedGroup 6 0xe3c8d0912f230246b417e802c806f014c003963b009e0cbc02382c1025e00dc0058f4680a74c44003404f808e001cb1d804f039a0cb2027c255000e58ec02380bd23020f1c7d34047808e07348c64047800e58ec8d0913700720b1c8df93d5218e02fc7a5800f23420b1c8df81a90c6a440426d9554801f02f47d7400b811e0cbc023838f000e002c16093d5265a44bc87b90c502fe02f4007400d801a011e05e861c808b03e4184403d9f6a003401dc3c7235100b605f8f46801b001c1c38381017e0032015c2bf05fa00aa00bc02f05fa0eb47be8f990e7e021c35f8099034615ec0ac86f0801b46dc8c891cb227e0bf47a7400ba2ba0b048a94007800e02f4003800b24ce00349b085be801b001c0058069279a09c401c8547001a005c8b2917105d6454a00bc271000e002c01c854724ce029c13d820d1cde1d3c10282db137e08b44dc400fa30246848978fab005a3d1a005c00d000e0014005812f230202fc05e80a71e8e3eac8ae8057010e00bc897827100720a3c007822127f6405c00b90c509c224e42a290f709de071c0c04017810e00bc09c81a900b21b8c0a9400b801a001c18b80bd002e16f4027800a802f0034138803d062d0036179800784e20014003851b05d2003400b8f1705d63c2428d82e900721114a00840b084a3c8c92692550a7e3b948f782d31e41005e002804503e2463468e91c5002e129c8e1401783e201148c69401218e063c01c8445081649341699100801b001c28d82e904e20014256800d008a07c48c68d29055d003628d82e90a26145c28784b900623c5c6798f1f1dca3c8c17585ad1e12003479084cf0c7603ec01d925b0a7d003625684b9007217d4222834109160edc2104007800e3c7400680071e3a09c401c8f17002e4d241ee401784e200e40038f1d0a8e3c5c1248eb5079216f478f400d9e2e14142848f1f078a3c42003c271000e46fc00693292a59003613881d91a3a471492691010dd64634014800500fa54b400b83e101d21bbc9fb822124ae253c8634007800a001c00681d905e21bac086932120190036171800504e24ca401c810d2696405a003c2f1013e001c34d82ae800f0bc404f82710072111474c82e9006204d420d83bc800b42140039075000a0034023907d05c609547654047801a001400381f320e90036002800720ea42440f882e11d96064c83e4005800e41d4002908c800f001c023810f001a424c81b8165069900360038047010a0034765802920ba066c1e2805300ea41f2042c007065e0bc416293611d9500760cd8145003a0e42003c093010a001a049d0911e720bf482e408581664242003c0bf03de4244765800700520ea495091df0621011e003905d008e09c405f8f39010a0e1c17e9090810b001c05e8f6d078e41f2023c007065e011c0f793610589011e82e8385071e41f484883c70b663db415f80b91e71001e76582f120ba001c09880471d960cbc848810303a201d2023c38320fa0f148498121056d001e82e8ecb00520bc419781450bbe45b49fb903d1a8a13640c58f3901763db499384f6800b001c19d837d07160e246bb80c51b1e364c08f838921220df483e8007075242141c58ecb00aa011c7e68025010a0fd4002807f0d6a1d8c0598310810b11941c4909106fa41f427a8007075242141e29093018a044c0988d8f29920fdc84b84b9097e4a6c0e490950b56133c31d83130621001e1c58ecb018a044c1be907d0712424484281311b1e364ca07903d078e0f147b690930aa611bc7bb8d350576001c19f85ab034615e41fb4047808e3ddc02380c51b1e364caf383bc80eb4de4826403581ee00d2037c86527e1019e5d18c09114e010a032c54d029d017607b8b4e80a341140868fde809f0b041e283c71f4900d6ae281af184d007e0048129097212c400f8035009e070419e8d19277e01440bc8357152d01460a38009042e0b7c25f84b9096201443cd809303fe01b40ef80aa80a30a3449d938f128e11a42e9404f820602940a14035801204a4386401f801204a43844009809e0024002801f028e00d4028805d265a177c07393210502067a02ec00522d901460048005003e013c0458147006a14d44c68064806b0144002804f0012007c045833d028e137c053810f250e00d402e828d00ce346471480a303ae030417a8335285a177a033c009000a007c0a3808b09be0144943832280cb34641914051800a0144138405d851e349449f40518012007c002805d028d013e13880058012007c0028103001200ec002804f014e01340988039021e031436385bf0ad634ac288806f28ca34640a68567076e56bc03280cb08dd013e00280090e1a031401d8039014e00d4147828d0262001400480331a32028c0eb80c105ea0fdc08d89db0e11012e13488c32c660374128403b800a002400f82e8800b029c025805d0072002400f80050a0a4d240ec40058096017401c80512692141c28593e9000a4ca49f581cb0076002449f828d051e091cad995bd0412079402780c080a3012c02e803b0012007c02880b704dd0146064870700a20b8c178818521dd01460288ed102fe3b72028c3c505823c1a025c03b00120c8c01c885d001202dc7c0403b89c200e4042854702624ab4158885d029a00246bf8137074602540d985730182029c01a803b051e019c442822f009e) (ReplayFast.packedGroup 6 0x3c14689168037005417688e500360b24a90872d23c60bb44728015003a4ffc0048c5e803b000417688e5169229cc5524019802e00540ea8073003a080400c401d85da018c00b801505da102403981d500372d24648401991022d2451f4017802e005417682c91bd2239400d8001003a2d2400c401d8012315200dc2c92a421cb48f18de927fe0bb40318ca4803329cc556401780162204014400b824a0024000813309e2005c083800b052a153407f400b8016029c07382890df9005e0058001024a002400c812102021394081826d01ea005a00ac00905da16e417792b11a661ef43978aa1000250f4013400f800e04c409a821305be029c3158305128a1a4c70b81991b0626842e64009801e029c00a804305ae121400f80090d02333c4a980dd02e50026004800f014e00540218007199e006c06e81a71811002600e800f014e005402180091e4a300a004c01f0c72003c05380150086121407b8261007e2d3460694710f8e47a49488ae9014224040048858803f007400780a7000e013400f8023982e0984606401f800e004400e800f014e005402182fb003e2094604401f803a003c053801500863c949858c02802b001c0cd85670002003c053801502b2007c6088a7d1806068436591e3001e029c11c401f802a056400780a7003e0984035401f802a159c2b68001001e029c003801f180e302453d823f07c6039c5a6800b043e0584ad189ee803f03dc0ac80010cee003c053811105362a1a00ac015000e029c2b380390016007c0078023053e000400780a714fa300c0378c16804700542b38001001e029c15380f714fa300c0d083eb0d9500562ad856d001e029c0f68005820e0234002400f804a005400785670ada001c0118131026a0b2405382ed0f7a239404b872d2a6a1ec4689839b178616041f893250152027458b400f8ace15b40538007024a05640988101001d00560128007002a01341768063004d00a6176881f11ca31f200ac01d004a008c00e82c9014e001c0088014804f2394645402590f2207c44080070b56043c0538335004a00040f481ba804b043c003833518f9008e053887904d100760cd80068037127466740159bd20182007c35b009500361768de9126d000e001800b1e2d000e007800300f2468400a8147011605dc26f801d049641fc066825f04ce096403b84b3027a047400d96010e0e003200dc4630035003600690f8803b01e400a800320fe001c08393050336273a00ac015001e000c00e91a0801b01540068006803b001c1c4813100aa01e4002918d265a041c014910119c6092c0064015800e04c400780032342015403c8103000a44dc8df81070416064412582631e964404011800c801f000c03c91a1002a040c0458005000e04c425981072532092c00e8055000e382c7fd9149004a01fc35986b10e7a169c99790e700e22374863800f09b2037c187401d80f212bc0388e0b11ba01ea00ac00300f2005425790631c16444c03d8191009223e48b04015800e00748af8389002a458200ec0a7000e00748af838905390076003825b0262457a00ac00700f246842d58d35218e34642b595e28007000c8b2400f8052444c03c8007218e01ec01384d90dc9000e0019136801b507c997400380f2003c0c590c70066005401c800d0006012435d80410122040c053828d051e08d467184eb2c09003600a8039001e062c8638185032203bc08680a7051a4e8c03c80d7001a406c46e8d25278e01b400b825d03610056007818b218e03bc03c801c801f003cb008025002900760a393f719f900569d19020801f001c8d0805500fe1ac4954801d00f2005400791b5028e43e43278265014e0a3200ec41109fe0c2200ad2a90b4e140c022400f821a4684810800700aa01fc359925701ce001c110823b046e431c3fd815109b2135c8dd83892311001e0058007001e582c00a400f801e0fa4057809e800f09c400a8427000d005e00580c0802b002c0ec800f802a003c00582e8802b09c4b208006801f4fac9f48003012209c40898039088a0ccc0188423000d00360288ede8017003c1388081017e02f400a8017070e0e34006800b1e9646848c69165010e016c017932d003a44046d98105020e04ec28180c304960a2a005c00f04e2005c1c3838d017e3d3c0059190803b05dc13880a7066a0e9403b864f05190036007800c802f003c8db800f2396003c1388083017a00f494c80ef002a02fc053802d00760e0400b804d0b7e1604929849d059232fa00bc0170b66252c00e83c9232e0bf47a8401d84e210a400e811d091615ec3a284e711d5005e1388f3f224e00ac15f801d0b56005a016cff500ae0f1c1c09016802b003c05e8fb4801f00b40078037071e00b48df838b231a39ec73b80530262020c04080bf022603140828f4b002a033c027846f075253d2016c0bf005a00dc1c5838f017a011a029c0bd00a50116022938680af403481582fd1e69014e016800500be00dc1c5838f0106020403c80bf0122011c73c91bf231a3ebc7a584f5009e0ea4029874b0e860c2416883cf0822103461891c1238a1b2403291c307fa045a029d1bf226e1bb43528d212aea440486384e7101614442df810a809f00bc2689137061a1cfc3a186bf0d4a554caba81a3299a431a023c3c71f6e3e6479382fd1f4d00b601b83850716))) (q (ReplayFast.packedGroup 4 0xcac3c18ae9088629ea001c009014e003c00a8005000616e461182fb0bae1b643668d3315020004021872b180d000e0028009002a03dc00780a7000604246004003801e0054002800901ee102c0538883073e0f6c001834b26f21ea4054800b01da2bd40cb81e700261604173808880170f6c001834b05f6160c0444005801e029c00a840b0032002c0218485000a283c00b812714f50016053804300122fd400288f68033003c0538c0704c2005600780a7000e005400d8019182204c40398159183e010c7928c06803700540078009014e001c5fb813100e605646d54019802a003c0538007141e005c53e813100e6056454180431e4a29ea00bc883014e00040218009000a23dc6678ae901420f8a00ac00f014e001c00a8c1118460cd417d848b180e010c06e8f25114e584c60f8ba101de09ca00ac009014e001c00b833508e2122c02182d7002a3bb436591e300325294600401985ae3bb436a87d10da21d5c99c893307f2250200bc009014e2fdc60b8a0f11520c1c53e4005814e01cc0b18004802b00240538c0d11522fd2007c2ed00c6001c00b813100360564176800911ca317416495210e5e1b3417688e5002e006c00c801514e622fc41a888f011e034c003813102b200240538aa316f20284010890711d62c6c0ab940f03f2) (q (ReplayFast.packedGroup 3 0x214462e80d9090602b2001c005059237a417688e5000e000c0268c7f026206d40318c90800b001c001804d014e0014011800b000a001c001804d0012029c17d930b17ee003c021800114fa34cc36591e901b64fc42c085bf0a660d944f8805d01c2300a007c005014e0024005930b17ee31ec5ce80030f0651b453e8b4f0656110c575400b800a001c0018011009a00240538c271826175c01a86d900021f24a388042800b001c0018011009a00240538131036a010c0028c27052e30241928ce70b6a019a002c0a70006001c09881b5008601347928c0d0012029c0018007026206d4021946d1e4a31ec5fa8b4d1736) (ReplayFast.packedGroup 1 0x1416482ed0012001c4728de900060004114800d1a0a3152001c009000a1ef439691e900064fc407882ed11ca0b24397881d0d9a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35459 : (runProg 6 (evenMask 217) (s35459,get4 s35459 0) p35459).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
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
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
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
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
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
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h12 h14 h15 h28 h39 h44 h64 h72 h76 h79 h80 h84 h88 h103 h104 h106 h118 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s35459 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4288 u84 84) u106 106),(R Z7245 u28 28),(R u1 Z18 1)⟩,⟨Z1219,(R Z5376 u84 84),Z1219,Z1219⟩,⟨(R Z2158 u44 44),Z5724,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2999,(R (R (R Z6492 u64 64) u88 88) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u72 Z174 72),Z4418,(R Z7371 u104 104),(R u72 Z174 72)⟩,⟨Z1443,Z5460,Z1443,Z1443⟩,⟨(R u45 Z2337 45),(R Z5843 u106 106),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3211,(R Z6638 u44 44),Z3211,Z3211⟩⟩,⟨⟨Z558,Z4547,(R (R (R Z7611 u64 64) u104 104) u128 128),Z558⟩,⟨(R u93 Z1583 93),Z5549,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2590 49),Z6038,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3542,(R Z6840 u104 104),Z3542,Z3542⟩⟩,⟨⟨Z992,Z4700,(R (R Z7740 u64 64) u128 128),Z992⟩,⟨Z1848,Z5640,Z1848,Z1848⟩,⟨Z2787,Z6254,Z2787,Z2787⟩,⟨Z3738,Z7093,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z35,Z4322,(R (R (R Z7271 u64 64) u104 104) u128 128),Z35⟩,⟨Z1307,(R (R Z5401 u84 84) u106 106),Z1307,Z1307⟩,⟨Z2220,Z5748,Z2220,Z2220⟩,⟨Z3035,(R (R (R Z6532 u28 28) u64 64) u128 128),Z3035,Z3035⟩⟩,⟨⟨(R u72 Z286 72),Z4450,Z7495,(R u72 Z286 72)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5490 u106 106),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u80 Z2468 80),Z5860,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3326,Z6696,Z3326,Z3326⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4584,(R (R Z7644 u88 88) u104 104),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5573,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2647,Z6086,Z2647,Z2647⟩,⟨Z3589,(R (R Z6882 u64 64) u128 128),Z3589,Z3589⟩⟩,⟨⟨Z1091,Z4732,(R (R (R Z7775 u64 64) u104 104) u128 128),Z1091⟩,⟨(R u109 Z1905 109),Z5659,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2835,Z6362,Z2835,Z2835⟩,⟨Z3794,(R Z7122 u28 28),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4354,(R Z7321 u28 28),(R u65 Z67 65)⟩,⟨Z1355,Z5418,Z1355,Z1355⟩,⟨(R (R Z2290 u76 76) u106 106),Z5774,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R (R Z3076 u28 28) u44 44),(R (R Z6567 u64 64) u128 128),(R (R Z3076 u28 28) u44 44),(R (R Z3076 u28 28) u44 44)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z4487 u106 106),(R Z7532 u44 44),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1499 93),Z5511,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2516 113),Z5960,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3432,Z6755,Z3432,Z3432⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4618,(R (R (R Z7677 u64 64) u88 88) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1759 u106 106),Z5592,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2676 u84 84),(R Z6140 u104 104),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3639,(R Z6983 u28 28),Z3639,Z3639⟩⟩,⟨⟨Z1149,(R Z5334 u84 84),(R (R (R Z7814 u64 64) u104 104) u128 128),Z1149⟩,⟨(R Z1972 u104 104),(R Z5688 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2895 49),Z6414,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3864,(R Z7177 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4382,(R Z7344 u28 28),(R u1 Z104 1)⟩,⟨Z1393,Z5439,Z1393,Z1393⟩,⟨(R u109 Z2320 109),Z5802,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3103 u128 128),(R (R Z6600 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u14 Z478 14),Z4516,(R (R (R Z7577 u64 64) u88 88) u128 128),(R u14 Z478 14)⟩,⟨(R u93 Z1533 93),Z5529,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2552 113),(R Z6000 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3467,(R Z6811 u44 44),Z3467,Z3467⟩⟩,⟨⟨Z934,(R Z4671 u106 106),(R (R Z7706 u28 28) u104 104),Z934⟩,⟨(R Z1817 u103 103),Z5613,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u118 Z2771 118),Z6194,(R u118 Z2771 118),(R u118 Z2771 118)⟩,⟨Z3690,Z7054,Z3690,Z3690⟩⟩,⟨⟨Z1193,(R Z5357 u84 84),Z1193,Z1193⟩,⟨(R u39 Z2038 39),Z5705,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2965,(R (R Z6450 u28 28) u88 88),Z2965,Z2965⟩,⟨Z3927,(R Z7220 u44 44),Z3927,Z3927⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4294 u84 84),(R Z7250 u44 44),(R u65 Z22 65)⟩,⟨(R Z1225 u8 8),(R Z5380 u84 84),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2162 u44 44),(R Z5735 u106 106),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3009,(R Z6500 u28 28),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z227 65),Z4426,(R Z7379 u44 44),(R u65 Z227 65)⟩,⟨(R Z1462 u76 76),Z5464,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2358 109),(R Z5847 u106 106),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3255,(R Z6648 u44 44),Z3255,Z3255⟩⟩,⟨⟨(R Z562 u76 76),Z4552,(R (R (R Z7617 u44 44) u64 64) u128 128),(R Z562 u76 76)⟩,⟨Z1606,Z5554,Z1606,Z1606⟩,⟨(R u113 Z2604 113),(R Z6054 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3550,(R (R Z6847 u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨Z999,Z4706,(R Z7745 u104 104),Z999⟩,⟨Z1858,Z5644,Z1858,Z1858⟩,⟨(R u39 Z2801 39),Z6270,(R u39 Z2801 39),(R u39 Z2801 39)⟩,⟨Z3758,(R Z7100 u44 44),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4332,Z7280,(R u1 Z39 1)⟩,⟨(R Z1329 u28 28),(R Z5405 u84 84),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2233,Z5752,Z2233,Z2233⟩,⟨Z3043,(R Z6540 u104 104),Z3043,Z3043⟩⟩,⟨⟨Z300,Z4456,(R (R Z7505 u44 44) u88 88),Z300⟩,⟨(R u93 Z1487 93),Z5496,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2497 49),Z5864,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3335,(R (R Z6706 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R Z4595 u106 106),(R (R Z7652 u88 88) u104 104),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5577,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2651,Z6094,Z2651,Z2651⟩,⟨Z3596,Z6901,Z3596,Z3596⟩⟩,⟨⟨Z1107,(R Z5318 u84 84),(R (R (R Z7781 u44 44) u64 64) u128 128),Z1107⟩,⟨Z1924,(R Z5665 u106 106),Z1924,Z1924⟩,⟨(R Z2839 u103 103),Z6378,(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3806,(R Z7138 u44 44),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4364,Z7328,(R u65 Z71 65)⟩,⟨Z1359,Z5425,Z1359,Z1359⟩,⟨(R (R Z2294 u76 76) u106 106),Z5781,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3081,(R Z6574 u44 44),Z3081,Z3081⟩⟩,⟨⟨(R u65 Z434 65),Z4493,(R Z7546 u44 44),(R u65 Z434 65)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5516,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2520 113),Z5976,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3439,Z6766,Z3439,Z3439⟩⟩,⟨⟨Z883,(R Z4652 u106 106),(R (R Z7689 u28 28) u104 104),Z883⟩,⟨(R Z1763 u106 106),Z5597,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2680 u84 84),Z6156,(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3649,(R (R Z7009 u44 44) u104 104),Z3649,Z3649⟩⟩,⟨⟨Z1155,(R Z5338 u84 84),(R Z7821 u44 44),Z1155⟩,⟨(R u39 Z1987 39),Z5693,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2921 113),(R Z6422 u44 44),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3874,(R Z7181 u44 44),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4395 u106 106),(R Z7351 u28 28),(R u65 Z118 65)⟩,⟨Z1400,Z5445,Z1400,Z1400⟩,⟨(R u109 Z2324 109),Z5808,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6608 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4527 u106 106),(R Z7582 u28 28),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1554 29),(R Z5535 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2556 113),Z6008,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3495,(R (R Z6821 u88 88) u104 104),Z3495,Z3495⟩⟩,⟨⟨Z959,Z4680,(R (R Z7715 u28 28) u44 44),Z959⟩,⟨Z1822,Z5619,Z1822,Z1822⟩,⟨(R u118 Z2775 118),(R Z6206 u44 44),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3707,(R Z7061 u44 44),Z3707,Z3707⟩⟩,⟨⟨(R Z1198 u88 88),(R Z5362 u84 84),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2056 u8 8),Z5711,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2976,(R Z6458 u88 88),Z2976,Z2976⟩,⟨(R Z4262 u84 84),(R Z7229 u88 88),(R Z4262 u84 84),(R Z4262 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4302 u84 84),(R Z7258 u44 44),(R u65 Z26 65)⟩,⟨Z1278,(R Z5385 u84 84),Z1278,Z1278⟩,⟨Z2209,Z5739,Z2209,Z2209⟩,⟨Z3026,(R (R Z6508 u28 28) u44 44),Z3026,Z3026⟩⟩,⟨⟨(R u14 Z255 14),Z4434,(R (R Z7387 u64 64) u128 128),(R u14 Z255 14)⟩,⟨(R u29 Z1468 29),Z5469,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2420 109),(R Z5852 u106 106),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3261 u128 128),Z6660,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z4563 u106 106),(R (R Z7634 u28 28) u88 88),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5558,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2614 113),Z6062,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3564,(R (R Z6855 u64 64) u128 128),Z3564,Z3564⟩⟩,⟨⟨Z1008,Z4712,(R (R (R Z7753 u44 44) u64 64) u128 128),Z1008⟩,⟨(R Z1865 u104 104),Z5649,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2815,(R (R Z6291 u64 64) u128 128),Z2815,Z2815⟩,⟨Z3762,(R (R Z7110 u88 88) u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4343 u106 106),Z7307,(R u1 Z43 1)⟩,⟨Z1337,(R Z5409 u84 84),Z1337,Z1337⟩,⟨Z2238,Z5757,Z2238,Z2238⟩,⟨Z3048,Z6548,Z3048,Z3048⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4464,(R Z7513 u28 28),(R u39 (R u15 Z320 15) 39)⟩,⟨(R u93 Z1491 93),Z5500,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2508 113),Z5868,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3351,Z6735,Z3351,Z3351⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4604,(R (R (R Z7660 u44 44) u88 88) u104 104),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨Z1723,Z5581,Z1723,Z1723⟩,⟨Z2659,Z6114,Z2659,Z2659⟩,⟨Z3616,Z6907,Z3616,Z3616⟩⟩,⟨⟨Z1127,(R Z5325 u84 84),(R (R Z7799 u44 44) u104 104),Z1127⟩,⟨Z1946,Z5671,Z1946,Z1946⟩,⟨Z2850,(R (R Z6398 u64 64) u128 128),Z2850,Z2850⟩,⟨Z3843,(R Z7154 u44 44),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4370,(R Z7334 u88 88),(R u1 Z90 1)⟩,⟨(R Z1383 u28 28),Z5429,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z5787,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3088,Z6586,Z3088,Z3088⟩⟩,⟨⟨Z455,Z4502,(R (R (R Z7551 u44 44) u64 64) u128 128),Z455⟩,⟨(R u29 Z1507 29),Z5520,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2525 49),(R Z5984 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3455,Z6797,Z3455,Z3455⟩⟩,⟨⟨Z907,(R Z4659 u106 106),(R Z7695 u28 28),Z907⟩,⟨Z1799,Z5603,Z1799,Z1799⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6170,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,⟨Z3656,(R (R Z7033 u64 64) u128 128),Z3656,Z3656⟩⟩,⟨⟨Z1165,(R (R Z5345 u84 84) u106 106),(R (R (R Z7832 u44 44) u64 64) u128 128),Z1165⟩,⟨(R (R u39 Z1998 39) u47 47),Z5697,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u113 Z2934 113),Z6434,(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3879,(R Z7203 u88 88),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4402,(R Z7355 u44 44),(R u65 Z128 65)⟩,⟨Z1406,Z5450,Z1406,Z1406⟩,⟨Z2329,Z5812,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6620 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4534,Z7591,(R u15 (R u12 Z513 12) 15)⟩,⟨(R u29 Z1564 29),Z5539,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2576 49),Z6024,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3501,(R Z6829 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z980,Z4687,(R (R (R Z7722 u28 28) u64 64) u128 128),Z980⟩,⟨Z1830,(R Z5632 u106 106),Z1830,Z1830⟩,⟨(R u118 Z2779 118),Z6222,(R u118 Z2779 118),(R u118 Z2779 118)⟩,⟨Z3716,(R Z7083 u88 88),Z3716,Z3716⟩⟩,⟨⟨Z1203,(R Z5367 u84 84),Z1203,Z1203⟩,⟨(R u109 Z2121 109),Z5715,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2987,(R (R Z6468 u44 44) u88 88),Z2987,Z2987⟩,⟨(R Z4270 u84 84),(R Z7234 u88 88),(R Z4270 u84 84),(R Z4270 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4310 u84 84),(R (R Z7265 u44 44) u104 104),(R u65 Z30 65)⟩,⟨(R u93 Z1292 93),(R (R Z5397 u84 84) u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2214 u44 44) u47 47),Z5743,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3031,(R Z6520 u28 28),Z3031,Z3031⟩⟩,⟨⟨(R Z270 u8 8),Z4446,(R Z7489 u88 88),(R Z270 u8 8)⟩,⟨(R u29 Z1473 29),Z5476,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u47 47),Z5856,(R (R (R Z2457 u16 16) u44 44) u47 47),(R (R (R Z2457 u16 16) u44 44) u47 47)⟩,⟨Z3319,(R (R Z6670 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4569,(R (R Z7639 u28 28) u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u80 Z1644 80),(R Z5569 u106 106),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2626,(R Z6074 u44 44),Z2626,Z2626⟩,⟨Z3570,(R Z6863 u44 44),Z3570,Z3570⟩⟩,⟨⟨(R u93 Z1076 93),Z4724,(R (R Z7769 u44 44) u104 104),(R u93 Z1076 93)⟩,⟨(R Z1869 u104 104),Z5654,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2822,(R Z6354 u88 88),Z2822,Z2822⟩,⟨Z3767,(R (R (R Z7117 u64 64) u88 88) u128 128),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4349,Z7314,(R u65 Z63 65)⟩,⟨Z1348,(R Z5413 u84 84),Z1348,Z1348⟩,⟨Z2273,(R Z5770 u106 106),Z2273,Z2273⟩,⟨Z3052,Z6560,Z3052,Z3052⟩⟩,⟨⟨(R u72 Z380 72),Z4471,(R (R (R Z7521 u28 28) u64 64) u128 128),(R u72 Z380 72)⟩,⟨(R u93 Z1495 93),Z5507,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2512 113),Z5899,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3359,Z6750,Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4612,(R (R Z7667 u44 44) u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1737,Z5586,Z1737,Z1737⟩,⟨Z2666,Z6130,Z2666,Z2666⟩,⟨Z3620,(R (R Z6931 u64 64) u128 128),Z3620,Z3620⟩⟩,⟨⟨(R u118 Z1140 118),(R Z5329 u84 84),(R Z7804 u104 104),(R u118 Z1140 118)⟩,⟨Z1957,Z5676,Z1957,Z1957⟩,⟨(R Z2863 u54 54),(R Z6406 u28 28),(R Z2863 u54 54),(R Z2863 u54 54)⟩,⟨Z3857,(R (R Z7169 u64 64) u128 128),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4378,(R Z7339 u88 88),(R u1 Z100 1)⟩,⟨Z1389,Z5434,Z1389,Z1389⟩,⟨(R u109 Z2316 109),(R Z5798 u106 106),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3098,Z6594,Z3098,Z3098⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4510,(R Z7569 u88 88),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u93 Z1527 93),(R Z5525 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2532 49),Z5992,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3462,(R Z6806 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R Z930 u84 84),(R Z4666 u106 106),(R Z7699 u28 28),(R Z930 u84 84)⟩,⟨(R Z1812 u103 103),Z5607,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u118 Z2764 118),Z6184,(R u118 Z2764 118),(R u118 Z2764 118)⟩,⟨Z3679,(R Z7042 u28 28),Z3679,Z3679⟩⟩,⟨⟨Z1174,(R Z5350 u84 84),Z1174,Z1174⟩,⟨(R u39 Z2032 39),Z5701,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2958,Z6442,Z2958,Z2958⟩,⟨Z3883,Z7212,Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z141,Z4410,(R Z7363 u44 44),Z141⟩,⟨Z1410,Z5454,Z1410,Z1410⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5839 u106 106),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3181 u64 64),(R (R (R Z6627 u64 64) u104 104) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u12 Z522 12),Z4542,(R (R Z7605 u44 44) u104 104),(R u12 Z522 12)⟩,⟨(R u29 Z1568 29),(R Z5544 u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2586 49),Z6032,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3528,(R Z6833 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R Z985 u84 84),Z4694,(R Z7733 u104 104),(R Z985 u84 84)⟩,⟨(R Z1839 u44 44),(R Z5636 u106 106),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u118 Z2783 118),Z6242,(R u118 Z2783 118),(R u118 Z2783 118)⟩,⟨Z3724,(R Z7088 u44 44),Z3724,Z3724⟩⟩,⟨⟨Z1210,(R Z5371 u84 84),Z1210,Z1210⟩,⟨Z2144,Z5720,Z2144,Z2144⟩,⟨(R Z2995 u106 106),(R Z6480 u88 88),(R Z2995 u106 106),(R Z2995 u106 106)⟩,⟨(R Z4276 u84 84),(R Z7239 u28 28),(R Z4276 u84 84),(R Z4276 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4290 u84 84),(R (R (R Z7247 u28 28) u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R Z1222 u8 8),(R Z5377 u84 84),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2159 u44 44),(R Z5732 u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3000,(R Z6494 u28 28),Z3000,Z3000⟩⟩,⟨⟨(R u72 Z180 72),Z4420,(R Z7373 u104 104),(R u72 Z180 72)⟩,⟨Z1446,Z5461,Z1446,Z1446⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5844 u106 106),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6640 u44 44),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4548,(R Z7612 u44 44),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1590 93),Z5550,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2591 49),Z6046,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3545,(R Z6841 u44 44),Z3545,Z3545⟩⟩,⟨⟨Z993,Z4702,(R (R Z7741 u44 44) u104 104),Z993⟩,⟨Z1852,Z5641,Z1852,Z1852⟩,⟨(R u39 Z2795 39),Z6258,(R u39 Z2795 39),(R u39 Z2795 39)⟩,⟨Z3739,(R (R Z7094 u64 64) u128 128),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4326,(R Z7272 u44 44),(R u1 Z36 1)⟩,⟨Z1316,(R (R Z5402 u84 84) u106 106),Z1316,Z1316⟩,⟨Z2222,Z5749,Z2222,Z2222⟩,⟨Z3037,Z6534,Z3037,Z3037⟩⟩,⟨⟨(R u72 Z289 72),Z4451,(R (R Z7500 u64 64) u128 128),(R u72 Z289 72)⟩,⟨(R u93 Z1484 93),(R Z5492 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2474 80),Z5861,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3327,(R (R Z6700 u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4588,(R (R Z7645 u44 44) u88 88),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5574,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2648,Z6088,Z2648,Z2648⟩,⟨Z3591,(R (R Z6883 u64 64) u128 128),Z3591,Z3591⟩⟩,⟨⟨Z1095,(R Z5313 u84 84),(R Z7776 u44 44),Z1095⟩,⟨(R u109 Z1906 109),Z5660,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2836 u103 103),Z6366,(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3795,(R Z7124 u28 28),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4356,Z7323,(R u65 Z68 65)⟩,⟨Z1356,Z5419,Z1356,Z1356⟩,⟨(R (R Z2291 u76 76) u106 106),Z5775,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R Z6568 u64 64) u128 128),(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z406,(R Z4488 u106 106),Z7533,Z406⟩,⟨Z1500,Z5512,Z1500,Z1500⟩,⟨(R u113 Z2517 113),Z5964,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3433,(R Z6756 u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4620,(R (R (R Z7684 u64 64) u88 88) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1760 u106 106),Z5593,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2677 u84 84),(R Z6142 u44 44),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3641,(R Z6986 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z1151,(R Z5335 u84 84),(R (R (R Z7816 u64 64) u104 104) u128 128),Z1151⟩,⟨(R u39 Z1978 39),(R Z5689 u106 106),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u49 Z2907 49),Z6416,(R u49 Z2907 49),(R u49 Z2907 49)⟩,⟨Z3866,Z7178,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4386,(R (R Z7345 u28 28) u104 104),(R u65 Z115 65)⟩,⟨Z1394,Z5441,Z1394,Z1394⟩,⟨(R u109 Z2321 109),Z5803,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3104 u128 128),(R (R Z6602 u44 44) u104 104),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4519,(R Z7578 u28 28),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1535 93),Z5530,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z6002 u44 44),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3488,Z6812,Z3488,Z3488⟩⟩,⟨⟨Z936,(R Z4672 u106 106),(R (R Z7708 u28 28) u104 104),Z936⟩,⟨Z1818,Z5615,Z1818,Z1818⟩,⟨(R u118 Z2772 118),Z6198,(R u118 Z2772 118),(R u118 Z2772 118)⟩,⟨Z3691,Z7055,Z3691,Z3691⟩⟩,⟨⟨(R Z1195 u88 88),(R Z5358 u84 84),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2041,Z5707,Z2041,Z2041⟩,⟨Z2968,(R (R Z6452 u28 28) u88 88),Z2968,Z2968⟩,⟨(R Z4254 u84 84),Z7221,(R Z4254 u84 84),(R Z4254 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4296 u84 84),Z7251,(R u65 Z23 65)⟩,⟨(R Z1226 u8 8),(R Z5381 u84 84),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2189,(R Z5736 u106 106),Z2189,Z2189⟩,⟨Z3011,(R (R Z6502 u28 28) u104 104),Z3011,Z3011⟩⟩,⟨⟨(R u65 Z233 65),Z4428,(R Z7381 u44 44),(R u65 Z233 65)⟩,⟨(R (R Z1463 u76 76) u84 84),(R Z5466 u106 106),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u109 Z2363 109),(R Z5848 u106 106),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3258 u128 128),(R (R (R Z6651 u44 44) u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4553,(R (R Z7622 u64 64) u128 128),(R (R Z563 u76 76) u79 79)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5555,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2605 113),(R Z6056 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3559,(R Z6848 u104 104),Z3559,Z3559⟩⟩,⟨⟨Z1001,Z4707,(R Z7746 u104 104),Z1001⟩,⟨Z1859,Z5645,Z1859,Z1859⟩,⟨Z2802,Z6278,Z2802,Z2802⟩,⟨Z3759,Z7101,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4334,(R (R Z7282 u64 64) u128 128),(R u1 Z40 1)⟩,⟨(R Z1330 u28 28),(R Z5406 u84 84),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2235,(R Z5754 u106 106),Z2235,Z2235⟩,⟨Z3044,(R Z6542 u44 44),Z3044,Z3044⟩⟩,⟨⟨(R u15 Z314 15),Z4458,(R Z7506 u88 88),(R u15 Z314 15)⟩,⟨(R u93 Z1488 93),Z5497,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2505 49),Z5865,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3337,(R (R Z6708 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R Z4596 u106 106),(R (R Z7653 u44 44) u88 88),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5578,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2652,(R (R Z6100 u64 64) u128 128),Z2652,Z2652⟩,⟨Z3613,Z6903,Z3613,Z3613⟩⟩,⟨⟨(R Z1117 u54 54),(R (R Z5320 u84 84) u106 106),Z7785,(R Z1117 u54 54)⟩,⟨Z1931,Z5666,Z1931,Z1931⟩,⟨Z2840,Z6386,Z2840,Z2840⟩,⟨Z3823,(R (R Z7144 u64 64) u128 128),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z87,Z4366,Z7330,Z87⟩,⟨Z1360,Z5426,Z1360,Z1360⟩,⟨(R u45 Z2298 45),Z5782,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3082,(R Z6576 u44 44),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z441 65),Z4494,(R Z7548 u44 44),(R u65 Z441 65)⟩,⟨(R u29 Z1504 29),Z5517,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2521 113),Z5978,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3451,(R (R Z6778 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨Z894,(R Z4654 u106 106),(R (R Z7690 u28 28) u44 44),Z894⟩,⟨Z1765,Z5598,Z1765,Z1765⟩,⟨(R Z2705 u54 54),Z6162,(R Z2705 u54 54),(R Z2705 u54 54)⟩,⟨Z3651,(R (R (R Z7015 u64 64) u104 104) u128 128),Z3651,Z3651⟩⟩,⟨⟨Z1158,(R Z5339 u84 84),(R (R (R Z7822 u44 44) u64 64) u128 128),Z1158⟩,⟨(R u39 Z1990 39),Z5694,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u113 Z2927 113),(R Z6424 u44 44),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3875,Z7182,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4396 u106 106),(R (R (R Z7352 u28 28) u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z1401,(R Z5447 u106 106),Z1401,Z1401⟩,⟨(R u109 Z2325 109),Z5809,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6614 u104 104),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4528 u106 106),(R Z7584 u28 28),(R (R Z510 u78 78) u106 106)⟩,⟨(R u29 Z1555 29),Z5536,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2557 113),Z6014,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3496,(R (R Z6822 u44 44) u88 88),Z3496,Z3496⟩⟩,⟨⟨Z960,Z4681,(R (R Z7716 u28 28) u44 44),Z960⟩,⟨Z1824,Z5620,Z1824,Z1824⟩,⟨(R u118 Z2776 118),Z6210,(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3708,Z7064,Z3708,Z3708⟩⟩,⟨⟨(R Z1199 u88 88),(R Z5363 u84 84),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2083,Z5712,Z2083,Z2083⟩,⟨Z2979,(R Z6460 u88 88),Z2979,Z2979⟩,⟨(R Z4264 u84 84),(R (R Z7230 u88 88) u104 104),(R Z4264 u84 84),(R Z4264 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4304 u84 84),Z7259,(R u65 Z27 65)⟩,⟨(R u93 Z1281 93),(R Z5387 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2211 u44 44) u47 47),Z5740,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z3028,(R Z6510 u28 28),Z3028,Z3028⟩⟩,⟨⟨(R u14 Z256 14),Z4436,(R (R Z7394 u64 64) u128 128),(R u14 Z256 14)⟩,⟨(R u29 Z1469 29),Z5471,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2433 u79 79) u103 103),Z5853,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3263,Z6664,Z3263,Z3263⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R Z4564 u106 106),(R (R (R Z7635 u28 28) u88 88) u104 104),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5566 u106 106),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2615 113),Z6066,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3566,(R (R Z6856 u44 44) u104 104),Z3566,Z3566⟩⟩,⟨⟨Z1042,Z4716,Z7757,Z1042⟩,⟨(R Z1866 u104 104),Z5650,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2817,(R (R Z6292 u64 64) u128 128),Z2817,Z2817⟩,⟨Z3763,(R (R Z7111 u44 44) u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4346,(R Z7308 u88 88),(R u1 Z44 1)⟩,⟨Z1342,(R Z5410 u84 84),Z1342,Z1342⟩,⟨Z2239,Z5760,Z2239,Z2239⟩,⟨Z3049,Z6554,Z3049,Z3049⟩⟩,⟨⟨(R u72 Z329 72),Z4466,(R (R Z7515 u28 28) u44 44),(R u72 Z329 72)⟩,⟨(R u93 Z1492 93),Z5501,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2509 113),Z5869,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3352,Z6742,Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4606,(R (R Z7661 u88 88) u104 104),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1734,Z5583,Z1734,Z1734⟩,⟨Z2660,Z6118,Z2660,Z2660⟩,⟨Z3617,(R Z6910 u44 44),Z3617,Z3617⟩⟩,⟨⟨(R u118 Z1128 118),(R Z5326 u84 84),(R (R Z7800 u44 44) u104 104),(R u118 Z1128 118)⟩,⟨(R Z1948 u54 54),(R Z5673 u106 106),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2859,(R (R Z6400 u64 64) u128 128),Z2859,Z2859⟩,⟨Z3848,(R Z7156 u44 44),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4372,(R (R Z7335 u88 88) u104 104),(R u1 Z91 1)⟩,⟨(R Z1384 u28 28),Z5430,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2313 109),Z5788,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3092,Z6588,Z3092,Z3092⟩⟩,⟨⟨Z459,Z4506,(R (R Z7556 u64 64) u128 128),Z459⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5521,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2526 49),(R Z5986 u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3456,(R Z6799 u44 44),Z3456,Z3456⟩⟩,⟨⟨Z908,(R Z4660 u106 106),(R (R (R Z7696 u28 28) u64 64) u128 128),Z908⟩,⟨Z1800,Z5604,Z1800,Z1800⟩,⟨(R u113 Z2719 113),Z6171,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3672,Z7037,Z3672,Z3672⟩⟩,⟨⟨Z1167,(R Z5346 u84 84),(R (R Z7839 u64 64) u128 128),Z1167⟩,⟨(R (R u39 Z1999 39) u47 47),Z5698,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z2942,Z6436,Z2942,Z2942⟩,⟨Z3880,(R Z7204 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4403,Z7356,(R u65 Z129 65)⟩,⟨Z1407,Z5451,Z1407,Z1407⟩,⟨(R u45 Z2330 45),Z5813,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6622 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4535,(R Z7598 u44 44),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5540,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2577 49),(R (R Z6026 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3505,(R Z6830 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z981,Z4688,(R (R (R Z7729 u28 28) u64 64) u128 128),Z981⟩,⟨Z1831,(R Z5633 u106 106),Z1831,Z1831⟩,⟨(R u118 Z2780 118),Z6226,(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3718,(R Z7084 u28 28),Z3718,Z3718⟩⟩,⟨⟨Z1205,(R Z5368 u84 84),Z1205,Z1205⟩,⟨(R u109 Z2122 109),Z5716,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2990,(R Z6470 u88 88),Z2990,Z2990⟩,⟨(R Z4271 u84 84),(R Z7235 u88 88),(R Z4271 u84 84),(R Z4271 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4312 u84 84),(R Z7266 u104 104),(R u65 Z31 65)⟩,⟨(R u93 Z1293 93),(R (R Z5398 u84 84) u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2217,Z5744,Z2217,Z2217⟩,⟨Z3032,(R Z6524 u28 28),Z3032,Z3032⟩⟩,⟨⟨(R u72 Z276 72),Z4447,(R Z7490 u28 28),(R u72 Z276 72)⟩,⟨(R u29 Z1474 29),Z5478,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z5857,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64)⟩,⟨Z3320,(R (R Z6672 u64 64) u128 128),Z3320,Z3320⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4572,(R (R Z7641 u28 28) u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5570 u106 106),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2628,(R Z6076 u44 44),Z2628,Z2628⟩,⟨Z3572,(R (R (R Z6868 u44 44) u64 64) u128 128),Z3572,Z3572⟩⟩,⟨⟨(R u93 Z1077 93),Z4726,(R Z7770 u104 104),(R u93 Z1077 93)⟩,⟨(R Z1870 u104 104),(R Z5656 u106 106),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2828,(R Z6356 u88 88),Z2828,Z2828⟩,⟨Z3771,(R Z7119 u28 28),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4350,Z7318,(R u65 Z64 65)⟩,⟨Z1349,(R Z5414 u84 84),Z1349,Z1349⟩,⟨Z2274,(R Z5771 u106 106),Z2274,Z2274⟩,⟨Z3054,Z6562,Z3054,Z3054⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4478,Z7522,(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1496 93),Z5508,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2513 113),(R Z5907 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3372,Z6751,Z3372,Z3372⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4614,(R (R Z7669 u44 44) u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1750,Z5587,Z1750,Z1750⟩,⟨Z2668,Z6134,Z2668,Z2668⟩,⟨Z3632,(R (R Z6971 u28 28) u88 88),Z3632,Z3632⟩⟩,⟨⟨(R u118 Z1141 118),(R Z5330 u84 84),(R Z7805 u104 104),(R u118 Z1141 118)⟩,⟨(R u118 Z1960 118),Z5678,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R (R Z2864 u54 54) u64 64),(R Z6408 u28 28),(R (R Z2864 u54 54) u64 64),(R (R Z2864 u54 54) u64 64)⟩,⟨Z3858,Z7174,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4379,(R Z7341 u88 88),(R u1 Z101 1)⟩,⟨Z1390,(R Z5436 u106 106),Z1390,Z1390⟩,⟨(R u109 Z2317 109),(R Z5799 u106 106),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3099 u128 128),Z6596,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4512,(R (R Z7570 u88 88) u104 104),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u93 Z1528 93),Z5526,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z5994,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3463,(R Z6807 u28 28),Z3463,Z3463⟩⟩,⟨⟨(R Z931 u84 84),(R Z4667 u106 106),(R Z7701 u28 28),(R Z931 u84 84)⟩,⟨(R Z1813 u103 103),Z5608,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u118 Z2768 118),(R Z6186 u88 88),(R u118 Z2768 118),(R u118 Z2768 118)⟩,⟨Z3680,(R Z7045 u104 104),Z3680,Z3680⟩⟩,⟨⟨Z1186,(R Z5353 u84 84),Z1186,Z1186⟩,⟨(R u39 Z2033 39),Z5702,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2959,Z6444,Z2959,Z2959⟩,⟨Z3884,(R Z7215 u88 88),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4412,Z7364,(R u12 Z155 12)⟩,⟨Z1411,(R Z5457 u106 106),Z1411,Z1411⟩,⟨(R u45 Z2334 45),(R Z5840 u106 106),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3182 u54 54) u64 64),(R (R (R Z6628 u64 64) u104 104) u128 128),(R (R Z3182 u54 54) u64 64),(R (R Z3182 u54 54) u64 64)⟩⟩,⟨⟨(R u15 Z524 15),Z4543,(R Z7606 u104 104),(R u15 Z524 15)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5545,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2587 49),Z6034,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3531,(R Z6835 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R Z986 u84 84),Z4695,(R Z7734 u44 44),(R Z986 u84 84)⟩,⟨(R Z1840 u44 44),(R Z5637 u106 106),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u118 Z2784 118),Z6244,(R u118 Z2784 118),(R u118 Z2784 118)⟩,⟨Z3733,Z7089,Z3733,Z3733⟩⟩,⟨⟨Z1212,(R Z5372 u84 84),Z1212,Z1212⟩,⟨Z2146,Z5721,Z2146,Z2146⟩,⟨(R Z2996 u106 106),(R Z6484 u88 88),(R Z2996 u106 106),(R Z2996 u106 106)⟩,⟨(R Z4278 u84 84),(R (R Z7240 u28 28) u104 104),(R Z4278 u84 84),(R Z4278 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4292 u84 84),Z7248,(R u65 Z20 65)⟩,⟨Z1223,(R Z5378 u84 84),Z1223,Z1223⟩,⟨(R Z2160 u44 44),(R Z5733 u106 106),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3005,(R Z6496 u28 28),Z3005,Z3005⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4422,(R (R (R Z7376 u64 64) u104 104) u128 128),(R (R Z191 u76 76) u84 84)⟩,⟨Z1452,Z5462,Z1452,Z1452⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5845 u106 106),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6644 u44 44),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4550,(R Z7614 u44 44),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1592 93),(R Z5552 u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2602 113),Z6050,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3546,Z6842,Z3546,Z3546⟩⟩,⟨⟨Z995,Z4703,(R Z7742 u104 104),Z995⟩,⟨Z1853,Z5642,Z1853,Z1853⟩,⟨Z2796,Z6260,Z2796,Z2796⟩,⟨Z3741,(R Z7095 u88 88),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4327,(R Z7275 u44 44),(R u1 Z37 1)⟩,⟨Z1327,(R Z5403 u84 84),Z1327,Z1327⟩,⟨Z2223,Z5750,Z2223,Z2223⟩,⟨Z3038,Z6536,Z3038,Z3038⟩⟩,⟨⟨Z292,Z4452,(R (R Z7501 u28 28) u88 88),Z292⟩,⟨(R u93 Z1485 93),(R Z5493 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2482 u104 104) u128 128),Z5862,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3328,Z6702,Z3328,Z3328⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4593 u106 106),(R Z7646 u88 88),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5575,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2649,Z6090,Z2649,Z2649⟩,⟨Z3594,Z6887,Z3594,Z3594⟩⟩,⟨⟨Z1096,(R Z5315 u84 84),(R Z7778 u44 44),Z1096⟩,⟨(R u109 Z1917 109),Z5661,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2837 u103 103),Z6368,(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3799,Z7133,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4358,(R Z7324 u104 104),(R u65 Z69 65)⟩,⟨Z1357,Z5420,Z1357,Z1357⟩,⟨(R (R Z2292 u76 76) u106 106),Z5779,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),(R Z6570 u104 104),(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),Z4490,(R (R Z7538 u64 64) u128 128),(R u1 Z408 1)⟩,⟨(R u29 Z1501 29),(R Z5514 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2518 113),Z5968,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3434,(R Z6757 u44 44),Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4650 u106 106),(R (R (R Z7687 u64 64) u88 88) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1761,Z5594,Z1761,Z1761⟩,⟨(R Z2678 u84 84),Z6146,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3642,(R (R (R Z6991 u28 28) u64 64) u128 128),Z3642,Z3642⟩⟩,⟨⟨Z1153,(R Z5336 u84 84),(R (R (R Z7817 u64 64) u104 104) u128 128),Z1153⟩,⟨(R u39 Z1983 39),(R Z5691 u106 106),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u49 Z2908 49),(R Z6418 u104 104),(R u49 Z2908 49),(R u49 Z2908 49)⟩,⟨Z3868,Z7179,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4388,(R (R Z7346 u28 28) u44 44),(R u65 Z116 65)⟩,⟨Z1395,Z5442,Z1395,Z1395⟩,⟨(R u109 Z2322 109),Z5806,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3105,(R (R Z6604 u44 44) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4520,(R Z7579 u28 28),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R Z1552 u78 78),Z5531,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z6004 u44 44),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3489,(R (R Z6817 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨Z941,Z4675,(R (R (R (R Z7711 u28 28) u64 64) u104 104) u128 128),Z941⟩,⟨Z1819,Z5616,Z1819,Z1819⟩,⟨(R u118 Z2773 118),Z6200,(R u118 Z2773 118),(R u118 Z2773 118)⟩,⟨Z3694,(R Z7056 u88 88),Z3694,Z3694⟩⟩,⟨⟨(R Z1196 u88 88),(R Z5359 u84 84),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2042,Z5708,Z2042,Z2042⟩,⟨Z2970,(R Z6454 u88 88),Z2970,Z2970⟩,⟨(R Z4256 u84 84),Z7224,(R Z4256 u84 84),(R Z4256 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4298 u84 84),(R (R Z7256 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1254,(R (R Z5383 u84 84) u106 106),Z1254,Z1254⟩,⟨Z2204,(R Z5737 u106 106),Z2204,Z2204⟩,⟨Z3018,(R (R Z6504 u28 28) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z244,Z4430,(R (R (R Z7382 u44 44) u64 64) u128 128),Z244⟩,⟨(R (R Z1464 u76 76) u84 84),Z5467,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2409 109),(R Z5849 u106 106),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3259 u128 128),(R (R (R Z6652 u44 44) u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u12 Z567 12),Z4556,(R (R Z7629 u64 64) u128 128),(R u12 Z567 12)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5556,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2612 113),(R Z6058 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3560,(R Z6849 u44 44),Z3560,Z3560⟩⟩,⟨⟨Z1002,Z4708,(R (R (R Z7747 u64 64) u104 104) u128 128),Z1002⟩,⟨Z1860,Z5646,Z1860,Z1860⟩,⟨(R u39 Z2803 39),Z6286,(R u39 Z2803 39),(R u39 Z2803 39)⟩,⟨Z3760,(R (R Z7106 u64 64) u128 128),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4336,(R (R Z7289 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R Z1333 u28 28),(R Z5407 u84 84),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2236,Z5755,Z2236,Z2236⟩,⟨Z3046,(R Z6544 u44 44),Z3046,Z3046⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4462,(R (R (R Z7511 u64 64) u88 88) u128 128),(R u39 (R u15 Z315 15) 39)⟩,⟨(R u93 Z1489 93),Z5498,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2506 113),Z5866,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3339,(R (R Z6712 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4600,(R Z7654 u88 88),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5579,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2653,Z6102,Z2653,Z2653⟩,⟨Z3614,(R Z6905 u88 88),Z3614,Z3614⟩⟩,⟨⟨(R Z1119 u54 54),(R Z5322 u84 84),(R (R Z7786 u64 64) u128 128),(R Z1119 u54 54)⟩,⟨Z1937,Z5667,Z1937,Z1937⟩,⟨Z2846,Z6390,Z2846,Z2846⟩,⟨Z3829,(R Z7148 u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z88,Z4368,(R (R Z7331 u64 64) u128 128),Z88⟩,⟨Z1380,Z5427,Z1380,Z1380⟩,⟨(R u45 Z2300 45),Z5784,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3086,Z6578,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z446 65),Z4495,(R Z7549 u44 44),(R u65 Z446 65)⟩,⟨(R u29 Z1505 29),Z5518,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2522,Z5980,Z2522,Z2522⟩,⟨Z3452,(R Z6794 u88 88),Z3452,Z3452⟩⟩,⟨⟨Z904,(R Z4655 u106 106),(R Z7691 u28 28),Z904⟩,⟨(R u39 Z1770 39),(R Z5601 u106 106),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R Z6166 u64 64) u128 128),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,⟨Z3652,(R Z7016 u44 44),Z3652,Z3652⟩⟩,⟨⟨Z1160,(R Z5342 u84 84),(R (R (R Z7829 u44 44) u64 64) u128 128),Z1160⟩,⟨(R u39 Z1993 39),Z5695,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u113 Z2928 113),Z6426,(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3876,(R (R Z7187 u64 64) u128 128),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4399,Z7353,(R u65 Z126 65)⟩,⟨Z1403,Z5448,Z1403,Z1403⟩,⟨(R u109 Z2326 109),Z5810,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6616 u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4531,(R (R (R Z7587 u28 28) u64 64) u128 128),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5537,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2558 113),Z6016,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3498,(R Z6823 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z962,Z4683,(R (R (R (R Z7717 u28 28) u44 44) u64 64) u128 128),Z962⟩,⟨Z1825,Z5621,Z1825,Z1825⟩,⟨(R u118 Z2777 118),Z6212,(R u118 Z2777 118),(R u118 Z2777 118)⟩,⟨Z3710,(R (R Z7067 u64 64) u128 128),Z3710,Z3710⟩⟩,⟨⟨Z1200,(R Z5364 u84 84),Z1200,Z1200⟩,⟨(R u45 Z2084 45),Z5713,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2983,(R (R Z6462 u88 88) u104 104),Z2983,Z2983⟩,⟨(R Z4266 u84 84),(R (R Z7231 u44 44) u88 88),(R Z4266 u84 84),(R Z4266 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4306 u84 84),Z7262,(R u65 Z28 65)⟩,⟨(R u93 Z1286 93),(R Z5388 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2212 u44 44) u47 47),Z5741,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3029,(R Z6512 u28 28),Z3029,Z3029⟩⟩,⟨⟨(R u14 Z264 14),(R Z4442 u106 106),(R (R Z7396 u64 64) u128 128),(R u14 Z264 14)⟩,⟨(R u29 Z1470 29),Z5472,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2435,Z5854,Z2435,Z2435⟩,⟨Z3317,Z6666,Z3317,Z3317⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4566,(R (R (R Z7636 u28 28) u44 44) u88 88),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5567 u106 106),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2616 113),Z6068,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3568,(R Z6857 u104 104),Z3568,Z3568⟩⟩,⟨⟨(R u29 Z1044 29),Z4720,(R (R Z7758 u64 64) u128 128),(R u29 Z1044 29)⟩,⟨(R Z1867 u104 104),Z5652,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2818,Z6350,Z2818,Z2818⟩,⟨Z3764,(R Z7112 u88 88),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4347,(R Z7309 u28 28),(R u1 Z45 1)⟩,⟨Z1344,(R Z5411 u84 84),Z1344,Z1344⟩,⟨Z2240,(R Z5768 u106 106),Z2240,Z2240⟩,⟨Z3050,Z6556,Z3050,Z3050⟩⟩,⟨⟨(R u72 Z332 72),Z4468,(R Z7516 u28 28),(R u72 Z332 72)⟩,⟨(R u93 Z1493 93),Z5502,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2510 113),Z5870,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3353,(R (R Z6747 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80),Z4608,(R (R Z7663 u88 88) u104 104),(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80)⟩,⟨Z1735,Z5584,Z1735,Z1735⟩,⟨Z2662,(R Z6122 u88 88),Z2662,Z2662⟩,⟨Z3618,(R (R Z6916 u64 64) u128 128),Z3618,Z3618⟩⟩,⟨⟨(R u118 Z1131 118),(R Z5327 u84 84),(R (R Z7801 u44 44) u104 104),(R u118 Z1131 118)⟩,⟨(R Z1949 u54 54),Z5674,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R (R Z2861 u54 54) u64 64),(R Z6402 u88 88),(R (R Z2861 u54 54) u64 64),(R (R Z2861 u54 54) u64 64)⟩,⟨Z3854,(R (R (R Z7157 u44 44) u64 64) u128 128),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4374,(R (R Z7336 u44 44) u88 88),(R u1 Z92 1)⟩,⟨(R Z1385 u28 28),Z5431,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2314 109),(R Z5796 u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3093,Z6590,Z3093,Z3093⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4507,(R (R Z7567 u28 28) u88 88),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u29 Z1509 29),Z5522,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2530 49),(R Z5988 u28 28),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3458,Z6800,Z3458,Z3458⟩⟩,⟨⟨Z926,(R Z4662 u106 106),(R (R Z7697 u28 28) u104 104),Z926⟩,⟨Z1801,Z5605,Z1801,Z1801⟩,⟨(R u118 Z2762 118),Z6178,(R u118 Z2762 118),(R u118 Z2762 118)⟩,⟨Z3674,Z7039,Z3674,Z3674⟩⟩,⟨⟨Z1170,(R Z5347 u84 84),Z1170,Z1170⟩,⟨(R (R u39 Z2001 39) u47 47),Z5699,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z2946,Z6438,Z2946,Z2946⟩,⟨Z3881,(R Z7208 u44 44),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4404,(R (R Z7361 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1408,Z5452,Z1408,Z1408⟩,⟨(R u45 Z2331 45),Z5816,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6624 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4538,Z7599,(R u15 (R u12 Z518 12) 15)⟩,⟨(R u29 Z1566 29),Z5541,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2578 49),(R (R Z6028 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3506,(R (R Z6831 u28 28) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R Z983 u84 84),Z4691,(R (R (R Z7731 u28 28) u64 64) u128 128),(R Z983 u84 84)⟩,⟨Z1834,(R Z5634 u106 106),Z1834,Z1834⟩,⟨(R u118 Z2781 118),(R (R Z6232 u64 64) u128 128),(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3719,Z7085,Z3719,Z3719⟩⟩,⟨⟨Z1206,(R Z5369 u84 84),Z1206,Z1206⟩,⟨(R u109 Z2128 109),(R Z5718 u106 106),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2993 u106 106),(R Z6472 u88 88),(R Z2993 u106 106),(R Z2993 u106 106)⟩,⟨(R Z4272 u84 84),(R (R (R Z7237 u64 64) u88 88) u128 128),(R Z4272 u84 84),(R Z4272 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4314,(R Z7268 u104 104),(R u65 Z32 65)⟩,⟨(R u93 Z1299 93),(R (R Z5399 u84 84) u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2218,Z5745,Z2218,Z2218⟩,⟨Z3033,(R Z6526 u28 28),Z3033,Z3033⟩⟩,⟨⟨(R u72 Z277 72),Z4448,Z7492,(R u72 Z277 72)⟩,⟨(R u29 Z1476 29),(R Z5488 u106 106),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z5858,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3323,Z6690,Z3323,Z3323⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4576,(R (R (R (R Z7642 u28 28) u64 64) u88 88) u128 128),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1659,(R Z5571 u106 106),Z1659,Z1659⟩,⟨Z2645,Z6078,Z2645,Z2645⟩,⟨Z3574,(R (R Z6873 u64 64) u128 128),Z3574,Z3574⟩⟩,⟨⟨(R u93 Z1082 93),Z4730,(R Z7772 u104 104),(R u93 Z1082 93)⟩,⟨Z1871,Z5657,Z1871,Z1871⟩,⟨Z2831,(R Z6358 u28 28),Z2831,Z2831⟩,⟨Z3774,(R (R Z7120 u28 28) u104 104),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4351,(R (R Z7319 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1353,(R Z5415 u84 84),Z1353,Z1353⟩,⟨Z2276,(R Z5772 u106 106),Z2276,Z2276⟩,⟨(R (R Z3074 u28 28) u64 64),Z6564,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4480,(R Z7524 u44 44),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1497 93),Z5509,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2514 113),Z5939,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3373,(R Z6752 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4615,(R (R Z7671 u44 44) u88 88),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1751,Z5589,Z1751,Z1751⟩,⟨Z2671,Z6136,Z2671,Z2671⟩,⟨Z3633,(R (R Z6974 u88 88) u104 104),Z3633,Z3633⟩⟩,⟨⟨(R Z1142 u88 88),(R Z5331 u84 84),(R Z7806 u104 104),(R Z1142 u88 88)⟩,⟨(R u118 Z1967 118),Z5679,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2867 118),Z6410,(R u118 Z2867 118),(R u118 Z2867 118)⟩,⟨Z3860,Z7175,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4380,(R (R (R Z7342 u64 64) u88 88) u128 128),(R u1 Z102 1)⟩,⟨Z1391,Z5437,Z1391,Z1391⟩,⟨(R u109 Z2318 109),(R Z5800 u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3100 u128 128),(R (R Z6598 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4514,(R (R Z7571 u44 44) u88 88),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u93 Z1530 93),Z5527,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2550 113),Z5996,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3464,Z6809,Z3464,Z3464⟩⟩,⟨⟨(R Z932 u84 84),(R Z4668 u106 106),(R (R (R Z7704 u28 28) u64 64) u128 128),(R Z932 u84 84)⟩,⟨(R Z1814 u103 103),(R Z5610 u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u118 Z2769 118),(R Z6190 u28 28),(R u118 Z2769 118),(R u118 Z2769 118)⟩,⟨Z3684,Z7050,Z3684,Z3684⟩⟩,⟨⟨Z1187,(R Z5354 u84 84),Z1187,Z1187⟩,⟨(R u39 Z2035 39),Z5703,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2962,(R (R Z6446 u64 64) u128 128),Z2962,Z2962⟩,⟨Z3885,(R Z7216 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4414,(R (R Z7369 u64 64) u128 128),(R u12 Z161 12)⟩,⟨Z1412,Z5458,Z1412,Z1412⟩,⟨(R u45 Z2335 45),(R Z5841 u106 106),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u118 Z3202 118),(R Z6630 u44 44),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R u15 Z531 15),Z4544,(R Z7608 u104 104),(R u15 Z531 15)⟩,⟨(R u93 Z1580 93),Z5546,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2588 49),Z6035,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3538,(R (R (R Z6838 u28 28) u64 64) u128 128),Z3538,Z3538⟩⟩,⟨⟨Z988,Z4696,Z7735,Z988⟩,⟨Z1846,Z5638,Z1846,Z1846⟩,⟨(R u118 Z2785 118),(R Z6246 u88 88),(R u118 Z2785 118),(R u118 Z2785 118)⟩,⟨Z3735,Z7091,Z3735,Z3735⟩⟩,⟨⟨Z1214,(R Z5373 u84 84),Z1214,Z1214⟩,⟨Z2156,Z5722,Z2156,Z2156⟩,⟨(R Z2997 u106 106),(R Z6486 u88 88),(R Z2997 u106 106),(R Z2997 u106 106)⟩,⟨(R Z4280 u84 84),(R (R Z7241 u28 28) u44 44),(R Z4280 u84 84),(R Z4280 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4293 u84 84),(R Z7249 u104 104),(R u65 Z21 65)⟩,⟨(R Z1224 u8 8),(R Z5379 u84 84),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2161,(R Z5734 u106 106),Z2161,Z2161⟩,⟨Z3006,(R Z6498 u28 28),Z3006,Z3006⟩⟩,⟨⟨(R u1 Z195 1),Z4424,(R Z7377 u44 44),(R u1 Z195 1)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5463,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2357 109),(R Z5846 u106 106),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3237 u47 47),(R Z6646 u44 44),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4551,(R Z7616 u44 44),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1594 93),Z5553,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2603 113),Z6052,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3547,Z6844,Z3547,Z3547⟩⟩,⟨⟨Z996,Z4704,(R Z7744 u104 104),Z996⟩,⟨Z1854,Z5643,Z1854,Z1854⟩,⟨(R u39 Z2797 39),(R Z6262 u104 104),(R u39 Z2797 39),(R u39 Z2797 39)⟩,⟨Z3756,(R Z7099 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4328,(R (R (R Z7277 u44 44) u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R Z1328 u28 28),(R Z5404 u84 84),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2224,Z5751,Z2224,Z2224⟩,⟨Z3042,(R Z6538 u104 104),Z3042,Z3042⟩⟩,⟨⟨(R Z298 u78 78),Z4454,(R Z7503 u88 88),(R Z298 u78 78)⟩,⟨(R u93 Z1486 93),Z5494,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2490 49),Z5863,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3333,Z6704,Z3333,Z3333⟩⟩,⟨⟨(R u15 Z741 15),(R Z4594 u106 106),(R (R (R Z7651 u64 64) u88 88) u128 128),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5576,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2650,Z6092,Z2650,Z2650⟩,⟨Z3595,(R (R Z6900 u64 64) u128 128),Z3595,Z3595⟩⟩,⟨⟨Z1101,(R Z5317 u84 84),(R Z7780 u44 44),Z1101⟩,⟨(R Z1920 u103 103),Z5662,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2838 u103 103),(R Z6374 u44 44),(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3800,(R (R Z7136 u64 64) u128 128),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4362,(R Z7325 u44 44),(R u65 Z70 65)⟩,⟨Z1358,Z5421,Z1358,Z1358⟩,⟨(R Z2293 u76 76),Z5780,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3080,(R Z6572 u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u1 Z420 1),Z4492,(R (R (R Z7545 u64 64) u104 104) u128 128),(R u1 Z420 1)⟩,⟨(R u29 Z1502 29),Z5515,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2519 113),Z5974,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3436,Z6758,Z3436,Z3436⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4651 u106 106),(R Z7688 u28 28),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1762 u106 106),Z5596,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2679 u84 84),Z6154,(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3644,(R (R Z7008 u64 64) u128 128),Z3644,Z3644⟩⟩,⟨⟨Z1154,(R Z5337 u84 84),(R Z7819 u44 44),Z1154⟩,⟨(R u39 Z1984 39),(R Z5692 u106 106),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u49 Z2913 49),(R Z6420 u104 104),(R u49 Z2913 49),(R u49 Z2913 49)⟩,⟨Z3873,(R Z7180 u104 104),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4394 u106 106),(R Z7349 u28 28),(R u65 Z117 65)⟩,⟨Z1396,Z5443,Z1396,Z1396⟩,⟨(R u109 Z2323 109),Z5807,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6606 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R Z4526 u106 106),(R (R Z7580 u28 28) u104 104),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1553,Z5532,Z1553,Z1553⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6006,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3491,(R (R Z6818 u28 28) u88 88),Z3491,Z3491⟩⟩,⟨⟨Z957,Z4676,(R (R Z7712 u28 28) u44 44),Z957⟩,⟨Z1821,(R Z5618 u106 106),Z1821,Z1821⟩,⟨(R u118 Z2774 118),(R Z6202 u104 104),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3706,(R Z7057 u28 28),Z3706,Z3706⟩⟩,⟨⟨(R Z1197 u88 88),(R Z5361 u84 84),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2044,(R Z5710 u106 106),Z2044,Z2044⟩,⟨Z2973,(R Z6456 u88 88),Z2973,Z2973⟩,⟨(R Z4258 u84 84),(R (R Z7227 u28 28) u88 88),(R Z4258 u84 84),(R Z4258 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4300 u84 84),(R Z7257 u104 104),(R u65 Z25 65)⟩,⟨(R u29 Z1255 29),(R Z5384 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2205,Z5738,Z2205,Z2205⟩,⟨Z3023,(R (R Z6506 u28 28) u44 44),Z3023,Z3023⟩⟩,⟨⟨Z247,Z4432,Z7384,Z247⟩,⟨(R (R Z1465 u76 76) u84 84),Z5468,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2411 109),(R Z5851 u106 106),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3260 u128 128),Z6658,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z4562 u106 106),(R (R Z7633 u28 28) u88 88),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5557,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2613 113),(R Z6060 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3563,Z6850,Z3563,Z3563⟩⟩,⟨⟨Z1005,Z4710,(R Z7748 u44 44),Z1005⟩,⟨Z1864,Z5648,Z1864,Z1864⟩,⟨(R u39 Z2807 39),(R (R Z6290 u64 64) u128 128),(R u39 Z2807 39),(R u39 Z2807 39)⟩,⟨Z3761,(R (R Z7107 u28 28) u88 88),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4342 u106 106),(R (R Z7291 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1335,(R Z5408 u84 84),Z1335,Z1335⟩,⟨Z2237,Z5756,Z2237,Z2237⟩,⟨Z3047,Z6546,Z3047,Z3047⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4463,(R Z7512 u28 28),(R u39 (R u15 Z318 15) 39)⟩,⟨(R u93 Z1490 93),Z5499,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2507 113),Z5867,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3341,Z6734,Z3341,Z3341⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z4603,(R (R (R Z7659 u64 64) u88 88) u128 128),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨Z1712,Z5580,Z1712,Z1712⟩,⟨Z2654,Z6106,Z2654,Z2654⟩,⟨Z3615,(R Z6906 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R Z1120 u54 54),(R Z5324 u84 84),(R (R Z7797 u44 44) u104 104),(R Z1120 u54 54)⟩,⟨(R Z1945 u54 54),Z5668,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2847,Z6394,Z2847,Z2847⟩,⟨Z3830,(R (R (R Z7151 u64 64) u104 104) u128 128),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4369,(R (R Z7332 u28 28) u88 88),(R u1 Z89 1)⟩,⟨(R Z1381 u28 28),Z5428,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2306 45),Z5785,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3087,Z6580,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z447 65),Z4496,(R Z7550 u44 44),(R u65 Z447 65)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5519,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2524 49),(R Z5982 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3454,(R Z6795 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z906,(R Z4656 u106 106),(R Z7694 u28 28),Z906⟩,⟨Z1789,Z5602,Z1789,Z1789⟩,⟨(R u118 (R u113 Z2713 113) 118),(R (R Z6168 u64 64) u128 128),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,⟨Z3653,(R (R (R Z7021 u44 44) u64 64) u128 128),Z3653,Z3653⟩⟩,⟨⟨Z1161,(R Z5343 u84 84),(R (R (R Z7831 u44 44) u64 64) u128 128),Z1161⟩,⟨(R u39 Z1996 39),Z5696,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2933 113),Z6428,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3878,Z7202,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4400,(R Z7354 u104 104),(R u65 Z127 65)⟩,⟨Z1404,Z5449,Z1404,Z1404⟩,⟨(R u109 Z2328 109),Z5811,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6618 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z512,Z4532,Z7588,Z512⟩,⟨(R u29 Z1557 29),Z5538,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2575,Z6020,Z2575,Z2575⟩,⟨Z3500,(R (R (R Z6828 u64 64) u88 88) u128 128),Z3500,Z3500⟩⟩,⟨⟨Z979,Z4684,(R Z7719 u28 28),Z979⟩,⟨Z1828,Z5624,Z1828,Z1828⟩,⟨(R u118 Z2778 118),Z6218,(R u118 Z2778 118),(R u118 Z2778 118)⟩,⟨Z3715,Z7082,Z3715,Z3715⟩⟩,⟨⟨Z1202,(R (R Z5366 u84 84) u106 106),Z1202,Z1202⟩,⟨Z2107,Z5714,Z2107,Z2107⟩,⟨Z2985,(R (R Z6464 u88 88) u104 104),Z2985,Z2985⟩,⟨(R Z4268 u84 84),(R Z7232 u88 88),(R Z4268 u84 84),(R Z4268 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4308 u84 84),(R (R Z7264 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u93 Z1287 93),(R Z5389 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2213 u44 44),Z5742,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3030,(R Z6518 u28 28),Z3030,Z3030⟩⟩,⟨⟨(R u14 Z267 14),(R Z4444 u106 106),(R (R Z7397 u64 64) u128 128),(R u14 Z267 14)⟩,⟨(R u29 Z1472 29),(R Z5474 u106 106),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z5855,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,⟨Z3318,Z6668,Z3318,Z3318⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4568,(R (R Z7637 u28 28) u88 88),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u80 Z1638 80),(R Z5568 u106 106),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2617 113),(R Z6070 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3569,(R (R (R Z6862 u64 64) u104 104) u128 128),Z3569,Z3569⟩⟩,⟨⟨(R u93 Z1070 93),Z4722,(R (R Z7765 u64 64) u128 128),(R u93 Z1070 93)⟩,⟨Z1868,Z5653,Z1868,Z1868⟩,⟨Z2820,Z6352,Z2820,Z2820⟩,⟨Z3765,(R Z7116 u88 88),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4348,Z7311,(R u65 Z62 65)⟩,⟨Z1347,(R Z5412 u84 84),Z1347,Z1347⟩,⟨Z2241,(R Z5769 u106 106),Z2241,Z2241⟩,⟨Z3051,Z6558,Z3051,Z3051⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4470,(R Z7518 u28 28),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1494 93),Z5505,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2511 113),Z5871,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3357,Z6748,Z3357,Z3357⟩⟩,⟨⟨Z830,Z4610,(R (R (R (R Z7666 u64 64) u88 88) u104 104) u128 128),Z830⟩,⟨Z1736,Z5585,Z1736,Z1736⟩,⟨Z2665,(R Z6126 u28 28),Z2665,Z2665⟩,⟨Z3619,(R Z6921 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u118 Z1139 118),(R Z5328 u84 84),(R (R (R (R Z7802 u44 44) u64 64) u104 104) u128 128),(R u118 Z1139 118)⟩,⟨(R u118 Z1956 118),Z5675,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R (R Z2862 u54 54) u64 64),(R Z6404 u88 88),(R (R Z2862 u54 54) u64 64),(R (R Z2862 u54 54) u64 64)⟩,⟨Z3855,(R (R Z7162 u64 64) u128 128),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4376,(R Z7337 u88 88),(R u1 Z99 1)⟩,⟨Z1388,Z5433,Z1388,Z1388⟩,⟨(R u109 Z2315 109),(R Z5797 u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3094,Z6592,Z3094,Z3094⟩⟩,⟨⟨(R u14 Z466 14),Z4508,(R Z7568 u88 88),(R u14 Z466 14)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5523,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2531 49),Z5990,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3460,(R (R Z6805 u64 64) u128 128),Z3460,Z3460⟩⟩,⟨⟨Z927,(R Z4663 u106 106),(R (R Z7698 u28 28) u44 44),Z927⟩,⟨Z1811,Z5606,Z1811,Z1811⟩,⟨(R u118 Z2763 118),Z6182,(R u118 Z2763 118),(R u118 Z2763 118)⟩,⟨Z3675,(R Z7041 u88 88),Z3675,Z3675⟩⟩,⟨⟨Z1172,(R Z5349 u84 84),Z1172,Z1172⟩,⟨(R u39 Z2031 39),Z5700,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2947,Z6440,Z2947,Z2947⟩,⟨Z3882,Z7209,Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z139,Z4408,(R Z7362 u104 104),Z139⟩,⟨Z1409,Z5453,Z1409,Z1409⟩,⟨(R u45 Z2332 45),(R Z5838 u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3158,(R (R (R Z6626 u64 64) u104 104) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4539,(R (R Z7604 u64 64) u128 128),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5542,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2579 49),Z6030,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3527,(R (R Z6832 u28 28) u44 44),Z3527,Z3527⟩⟩,⟨⟨(R Z984 u84 84),Z4692,(R (R (R Z7732 u28 28) u64 64) u128 128),(R Z984 u84 84)⟩,⟨Z1837,(R Z5635 u106 106),Z1837,Z1837⟩,⟨(R u118 Z2782 118),Z6238,(R u118 Z2782 118),(R u118 Z2782 118)⟩,⟨Z3722,Z7086,Z3722,Z3722⟩⟩,⟨⟨Z1208,(R Z5370 u84 84),Z1208,Z1208⟩,⟨(R Z2133 u106 106),Z5719,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2994,(R Z6478 u88 88),Z2994,Z2994⟩,⟨(R Z4274 u84 84),(R Z7238 u28 28),(R Z4274 u84 84),(R Z4274 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4318,(R Z7269 u104 104),(R u65 Z34 65)⟩,⟨Z1304,(R (R Z5400 u84 84) u106 106),Z1304,Z1304⟩,⟨Z2219,Z5747,Z2219,Z2219⟩,⟨Z3034,(R Z6528 u28 28),Z3034,Z3034⟩⟩,⟨⟨(R u72 Z285 72),Z4449,(R Z7494 u44 44),(R u72 Z285 72)⟩,⟨(R u29 Z1477 29),(R Z5489 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z5859,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64)⟩,⟨Z3325,Z6694,Z3325,Z3325⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4580,(R Z7643 u88 88),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5572,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2646,Z6080,Z2646,Z2646⟩,⟨Z3575,(R (R Z6880 u64 64) u128 128),Z3575,Z3575⟩⟩,⟨⟨(R u93 Z1083 93),Z4731,(R Z7774 u104 104),(R u93 Z1083 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5658,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2834 u103 103),(R Z6360 u28 28),(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3793,(R (R Z7121 u28 28) u44 44),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4352,(R Z7320 u88 88),(R u65 Z66 65)⟩,⟨Z1354,(R Z5417 u84 84),Z1354,Z1354⟩,⟨Z2285,(R Z5773 u106 106),Z2285,Z2285⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R Z6566 u64 64) u128 128),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4486 u106 106),Z7525,(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1498 93),Z5510,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2515 113),Z5956,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3375,Z6754,Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4616,(R (R (R (R Z7672 u44 44) u64 64) u88 88) u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1754,(R Z5591 u106 106),Z1754,Z1754⟩,⟨Z2675,(R Z6138 u104 104),Z2675,Z2675⟩,⟨Z3635,(R (R (R Z6981 u64 64) u88 88) u128 128),Z3635,Z3635⟩⟩,⟨⟨Z1148,(R (R Z5333 u84 84) u106 106),(R (R (R Z7807 u64 64) u104 104) u128 128),Z1148⟩,⟨(R u118 Z1969 118),(R Z5687 u106 106),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z6412,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩,⟨Z3861,(R Z7176 u88 88),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4381,(R Z7343 u28 28),(R u1 Z103 1)⟩,⟨Z1392,Z5438,Z1392,Z1392⟩,⟨(R u109 Z2319 109),(R Z5801 u106 106),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3101 u128 128),(R (R Z6599 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u12 Z475 12),Z4515,(R Z7572 u88 88),(R u12 Z475 12)⟩,⟨(R u93 Z1531 93),Z5528,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2551 113),(R Z5998 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3465,(R Z6810 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R Z933 u84 84),(R Z4670 u106 106),(R (R (R Z7705 u28 28) u44 44) u104 104),(R Z933 u84 84)⟩,⟨Z1815,Z5612,Z1815,Z1815⟩,⟨(R u118 Z2770 118),(R Z6192 u28 28),(R u118 Z2770 118),(R u118 Z2770 118)⟩,⟨Z3688,(R (R Z7052 u64 64) u128 128),Z3688,Z3688⟩⟩,⟨⟨Z1192,(R (R Z5356 u84 84) u106 106),Z1192,Z1192⟩,⟨(R u39 Z2036 39),Z5704,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2964,(R (R Z6448 u64 64) u128 128),Z2964,Z2964⟩,⟨Z3886,(R Z7219 u104 104),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4416,(R (R Z7370 u44 44) u104 104),(R Z164 u8 8)⟩,⟨Z1440,Z5459,Z1440,Z1440⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z5842 u106 106),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R Z3207 u128 128),(R Z6632 u44 44),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z554,Z4546,(R Z7609 u104 104),Z554⟩,⟨(R u93 Z1581 93),Z5547,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2589 49),Z6036,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3540,Z6839,Z3540,Z3540⟩⟩,⟨⟨Z990,Z4699,Z7739,Z990⟩,⟨Z1847,Z5639,Z1847,Z1847⟩,⟨(R u118 Z2786 118),(R Z6250 u28 28),(R u118 Z2786 118),(R u118 Z2786 118)⟩,⟨Z3737,Z7092,Z3737,Z3737⟩⟩,⟨⟨Z1216,(R (R Z5375 u84 84) u106 106),Z1216,Z1216⟩,⟨(R Z2157 u44 44),Z5723,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2998 u106 106),(R (R (R Z6490 u64 64) u88 88) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩,⟨(R (R Z4287 u84 84) u106 106),(R Z7244 u28 28),(R (R Z4287 u84 84) u106 106),(R (R Z4287 u84 84) u106 106)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35459 ok35459)
