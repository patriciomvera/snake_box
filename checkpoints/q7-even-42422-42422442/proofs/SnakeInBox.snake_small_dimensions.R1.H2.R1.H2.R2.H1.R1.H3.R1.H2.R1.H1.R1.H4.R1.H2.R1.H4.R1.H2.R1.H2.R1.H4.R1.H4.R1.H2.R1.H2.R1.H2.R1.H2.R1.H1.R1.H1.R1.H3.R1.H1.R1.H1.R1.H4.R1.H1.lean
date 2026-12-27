import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s37145 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 118758396592166) (lf 57349)) (node (lf 8191210140077751713934) (lf 783705504831881232) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 864796144030826654) (lf 819750794525327406) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6778560549) (lf 882795697320525860) (lf 6778560549) (lf 6778560549))) (node (node (lf 9740205138888510980100) (lf 107212047974416) (lf 9002893903664964468772) (lf 9740205138888510980100)) (node (lf 11745468587) (lf 7895981168451274506268) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745161) (lf 8265105215404137693238) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080994218402152620) (lf 1130538758749208632) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 87420906365063) (lf 864785690951942188) (lf 9076897063737167347768) (lf 87420906365063)) (node (lf 7717953587) (lf 6715425577628246376478) (lf 7717953587) (lf 7717953587)) (node (lf 102762089264516544363790356) (lf 1044920334828765192) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 135805189939383) (lf 7231790284410349322248) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10256777031044682629126) (lf 1080976068271767619) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115288719541) (lf 12886278208) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321749) (lf 747682760227078164) (lf 6510321749) (lf 6510321749)) (node (lf 3277079) (lf 7969876222341210996748) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597579) (lf 3391835) (lf 118759604551736) (lf 1597579)) (node (lf 99517413531813) (lf 7527091316375616405520) (lf 99517413531813) (lf 99517413531813)) (node (lf 565315) (lf 918829987132964910) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 140748495478820) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476770955) (lf 783715955829489692) (lf 8560181054193896308774) (lf 11476770955)) (node (lf 95119232770189) (lf 7084369465202851627036) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 117660629778496) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943791) (lf 1130538759554515012) (lf 16040943791) (lf 16040943791))) (node (node (lf 26939175854093) (lf 107214061240366) (lf 9003056050843736145988) (lf 26939175854093)) (node (lf 64324987297813) (lf 105563719991326) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441649815) (lf 738675560435449868) (lf 119311441649815) (lf 119311441649815)) (node (lf 7047159865) (lf 17180983304) (lf 7047159865) (lf 7047159865))) (node (node (lf 118209782210711) (lf 16107462768) (lf 118209782210711) (lf 118209782210711)) (node (lf 417835) (lf 6641611587432091074604) (lf 417835) (lf 417835)) (node (lf 778271) (lf 85222217875478) (lf 778271) (lf 778271)) (node (lf 3260709) (lf 1153022669206519822) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074084997) (lf 3228009) (lf 129755660517446) (lf 11074084997)) (node (lf 100617059377319) (lf 1008885487811330064) (lf 100617059377319) (lf 100617059377319)) (node (lf 112163408068740) (lf 7896071253637961613364) (lf 112163408068740) (lf 112163408068740)) (node (lf 15503777959) (lf 1098969578946330662) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321394720907) (lf 13087506460) (lf 972886377069330480) (lf 86321394720907)) (node (lf 61026184060943) (lf 1008892084881096732) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040648847) (lf 117661435084876) (lf 16040648847) (lf 16040648847)) (node (lf 141303419347177) (lf 140754334302278) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731932296) (lf 12080930868) (lf 8781713156148537688168) (lf 9731932296)) (node (lf 9002857884217955877012) (lf 810742502201393196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288983) (lf 1130533258238197772) (lf 6510288983) (lf 6510288983)) (node (lf 141303352131776) (lf 9076680864566774104072) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 118759605059720) (lf 6346391609265000529936) (lf 118759605059720) (lf 118759605059720)) (node (lf 2056347) (lf 7084369473998944649260) (lf 2056347) (lf 2056347)) (node (lf 140752589652184) (lf 16845668388) (lf 140752589652184) (lf 140752589652184)) (node (lf 3211569) (lf 9076843000750429503508) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2617434119) (lf 3219847) (lf 17181802604) (lf 2617434119)) (node (lf 101716168335497) (lf 774711505353801756) (lf 101716168335497) (lf 101716168335497)) (node (lf 40136939708425) (lf 131953475846196) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960491) (lf 130852286480432) (lf 7449960491) (lf 7449960491))) (node (node (lf 6346382602072256233604) (lf 963877533244899358) (lf 7305793459875714990136) (lf 6346382602072256233604)) (node (lf 35737416622125) (lf 11275583518) (lf 35737416622125) (lf 35737416622125)) (node (lf 7583899665) (lf 10402988040) (lf 7583899665) (lf 7583899665)) (node (lf 16443654372) (lf 1130537662727225452) (lf 16443654372) (lf 16443654372))) (node (node (lf 46732801122309) (lf 12885450816) (lf 46732801122309) (lf 46732801122309)) (node (lf 135802102669479) (lf 864790095776448564) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827037) (lf 1130504671069667342) (lf 1827037) (lf 1827037)) (node (lf 3227913) (lf 1153051256106614792) (lf 3227913) (lf 3227913))) (node (node (lf 846763051944411276) (lf 918826692624613392) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592311) (lf 8855355984270085161004) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 16846258284) (lf 1990891) (lf 1990891)) (node (lf 3522875) (lf 140747555078166) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 135251071254566) (lf 77978150488493595035746308)) (node (lf 417827) (lf 8855220860888101011472) (lf 417827) (lf 417827)) (node (lf 1441187619047702584) (lf 8855256906177794457646) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241445) (lf 972867689868099620) (lf 15638241445) (lf 15638241445))) (node (node (lf 1188989885118226436) (lf 79170474893328) (lf 8707836070477622345764) (lf 1188989885118226436)) (node (lf 15771984011) (lf 783712102706954268) (lf 15771984011) (lf 15771984011)) (node (lf 13758980235) (lf 131953610063926) (lf 13758980235) (lf 13758980235)) (node (lf 1080994217999302828) (lf 1130512371275055172) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10671497359) (lf 918828892922937388) (lf 8560181070686570725444) (lf 10671497359)) (node (lf 16308936883) (lf 810734799982854174) (lf 16308936883) (lf 16308936883)) (node (lf 48934106488855) (lf 1071941932593037320) (lf 48934106488855) (lf 48934106488855)) (node (lf 1112522164304265398) (lf 7231799291609604079624) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14429642899) (lf 117653516222531) (lf 14429642899) (lf 14429642899)) (node (lf 12953526455) (lf 123156577386568) (lf 12953526455) (lf 12953526455)) (node (lf 6241820701) (lf 882790749048438804) (lf 6241820701) (lf 6241820701)) (node (lf 3473693) (lf 90169483231246) (lf 3473693) (lf 3473693)))) (node (node (node (lf 872488965) (lf 3318163) (lf 135252279214136) (lf 872488965)) (node (lf 99517413499013) (lf 100065222246416) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 11677630510) (lf 1614019) (lf 1614019)) (node (lf 7986798663) (lf 882796796832153638) (lf 7986798663) (lf 7986798663))) (node (node (lf 7453250302387237781643) (lf 864776894657355804) (lf 972878680487821360) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 7527136358968959959068) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 1080976068271767624) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211053) (lf 1130522267014070342) (lf 7584211053) (lf 7584211053))) (node (node (lf 3288473615) (lf 963865988708352046) (lf 1153040265150922822) (lf 3288473615)) (node (lf 134702322573477) (lf 1080950779504295966) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116066455) (lf 85221546786828) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693418338057388088) (lf 882780298319101960) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 14563860629) (lf 756690508969115664) (lf 14563860629) (lf 14563860629)) (node (lf 1548459) (lf 783720898799976492) (lf 1548459) (lf 1548459)) (node (lf 1827031) (lf 1130511268676403222) (lf 1827031) (lf 1827031)) (node (lf 3211559) (lf 108861583835156) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221601413) (lf 3244397) (lf 127557845188696) (lf 13221601413)) (node (lf 127004935774343) (lf 123154966773776) (lf 127004935774343) (lf 127004935774343)) (node (lf 1630279) (lf 98961684234292) (lf 1630279) (lf 1630279)) (node (lf 7584161865) (lf 140748629696550) (lf 7584161865) (lf 7584161865))) (node (node (lf 112710479093899) (lf 810737553727979550) (lf 1107994367903711280) (lf 112710479093899)) (node (lf 61026049777679) (lf 117658213859356) (lf 61026049777679) (lf 61026049777679)) (node (lf 130855441318030) (lf 14362001492) (lf 130855441318030) (lf 130855441318030)) (node (lf 140753663525096) (lf 1071975468972752984) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10134659219) (lf 107214598111286) (lf 1153055660595642472) (lf 10134659219)) (node (lf 65424767508531) (lf 918828893258481708) (lf 65424767508531) (lf 65424767508531)) (node (lf 5973385289) (lf 1130537656284774412) (lf 5973385289) (lf 5973385289)) (node (lf 3187075) (lf 8707754990291166740488) (lf 3187075) (lf 3187075))) (node (node (lf 253979) (lf 7084261372214724771856) (lf 253979) (lf 253979)) (node (lf 4362575917) (lf 8264961094718503436332) (lf 4362575917) (lf 4362575917)) (node (lf 843843) (lf 2056240) (lf 843843) (lf 843843)) (node (lf 3277107) (lf 135249997512726) (lf 3277107) (lf 3277107)))) (node (node (node (lf 10134560903) (lf 3408255) (lf 135256305746036) (lf 10134560903)) (node (lf 128105521160357) (lf 92369446305820) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333745223) (lf 7896071254737473241142) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941613) (lf 135250333057072) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980775231620) (lf 94569275613228) (lf 7969885253729721565240) (lf 7527046286980775231620)) (node (lf 62126769446959) (lf 774706002158518302) (lf 62126769446959) (lf 62126769446959)) (node (lf 1513271053890715664) (lf 747682759421771784) (lf 1513271053890715664) (lf 1513271053890715664)) (node (lf 134706416615604) (lf 1130538762373087342) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 12147925139) (lf 112155286896707) (lf 12147925139) (lf 12147925139)) (node (lf 135801968320663) (lf 12080971828) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810587) (lf 1044920335231418382) (lf 1810587) (lf 1810587)) (node (lf 3195149) (lf 9395634188) (lf 3195149) (lf 3195149))) (node (node (lf 8117414155484147122316) (lf 1080956279210246160) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309039) (lf 1080958476085788716) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 16846323828) (lf 1990819) (lf 1990819)) (node (lf 3473729) (lf 101166076067876) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 15570108464) (lf 1335429)) (node (lf 1466531) (lf 810727102596153360) (lf 1466531) (lf 1466531)) (node (lf 141300197744825) (lf 7896071250339426730030) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443547845) (lf 1062939682415673380) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731907717) (lf 1080971122617221136) (lf 140748628820006) (lf 9731907717)) (node (lf 59926672416811) (lf 6715425576528734748700) (lf 59926672416811) (lf 59926672416811)) (node (lf 1679437) (lf 918839882737614912) (lf 1679437) (lf 1679437)) (node (lf 7449960495) (lf 1130531062973005892) (lf 7449960495) (lf 7449960495))) (node (node (lf 11745222795) (lf 11544059948) (lf 1153030369411907652) (lf 11745222795)) (node (lf 8929043885775664726162) (lf 7084369466302363254814) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215151174) (lf 1107970729612066824) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913369) (lf 101164197019656) (lf 7986913369) (lf 7986913369))) (node (node (lf 12282159239) (lf 688195) (lf 12282159239) (lf 12282159239)) (node (lf 12416622761) (lf 131952670539860) (lf 12416622761) (lf 12416622761)) (node (lf 14832738461) (lf 1071941933398343700) (lf 14832738461) (lf 14832738461)) (node (lf 3408159) (lf 107761669537806) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 127556503011396) (lf 1409392645)) (node (lf 8412526037914533249156) (lf 918813493921644560) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 819754093060210740) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 972868789379727398) (lf 16577798375) (lf 16577798375))) (node (node (lf 24740957921293) (lf 89620667334684) (lf 140749836845104) (lf 24740957921293)) (node (lf 1062944631225090188) (lf 105563585773596) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062962225558880396) (lf 688200) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584210993) (lf 1130533262130511942) (lf 7584210993) (lf 7584210993))) (node (node (lf 3288473609) (lf 13087653934) (lf 1153049061244076102) (lf 3288473609)) (node (lf 134702591025317) (lf 112160789856286) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076770979996205891734) (lf 1130511268005314572) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 210014640652382) (lf 140746615554056) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12416360585) (lf 6715317483540607893520) (lf 12416360585) (lf 12416360585)) (node (lf 1564843) (lf 6715425585324827770924) (lf 1564843) (lf 1564843)) (node (lf 1585320401457348696) (lf 1044920335768289302) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244331) (lf 17181081620) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1105927) (lf 3309935) (lf 17181638744) (lf 1105927)) (node (lf 6715398561535624495238) (lf 6641539521041959993372) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12027736550504384708614) (lf 7896125296833490157620) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131957033582820) (lf 108862053597232) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 112709673787525) (lf 864777994370547742) (lf 1062977062656868400) (lf 112709673787525)) (node (lf 131403384938639) (lf 783718704742776862) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510190665) (lf 131955757547606) (lf 6510190665) (lf 6510190665)) (node (lf 16443662547) (lf 1062977065811017832) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161436819) (lf 12215148598) (lf 14161436819) (lf 14161436819)) (node (lf 30239992635415) (lf 11544100908) (lf 30239992635415) (lf 30239992635415)) (node (lf 778333) (lf 1130485979371716622) (lf 778333) (lf 778333)) (node (lf 3260675) (lf 8707836055084459556872) (lf 3260675) (lf 3260675))) (node (node (lf 1269899) (lf 8264852992934283558928) (lf 1269899) (lf 1269899)) (node (lf 4094009373) (lf 8265006130714777223212) (lf 4094009373) (lf 4094009373)) (node (lf 1925349) (lf 16845930564) (lf 1925349) (lf 1925349)) (node (lf 3522869) (lf 6789140491931134230550) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11208351879) (lf 3539327) (lf 140748494602276) (lf 11208351879)) (node (lf 1044936279962468516) (lf 11275567132) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7047028805) (lf 1080963973643829302) (lf 7047028805) (lf 7047028805)) (node (lf 132507057873101) (lf 1130512370469748792) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 25840603766799) (lf 112161461657676) (lf 9002983986652628320312) (lf 25840603766799)) (node (lf 62125695672337) (lf 8855211861385427648542) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134419) (lf 828747552714588168) (lf 14430134419) (lf 14430134419)) (node (lf 974951) (lf 140754334679156) (lf 974951) (lf 974951))) (node (node (lf 12147925125) (lf 117660831105096) (lf 12147925125) (lf 12147925125)) (node (lf 9076626847213796245654) (lf 1080963977402253366) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826971) (lf 1130534357884059662) (lf 1826971) (lf 1826971)) (node (lf 3260687) (lf 118756651761676) (lf 3260687) (lf 3260687))) (node (node (lf 10551960982613777399830) (lf 6715389541134645952528) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 516143) (lf 123156845821996) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 2097307) (lf 7852597349) (lf 7852597349)) (node (lf 3178821) (lf 127554355527716) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 16509747248) (lf 1335431)) (node (lf 10773132750418740527108) (lf 8855247882485865283600) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1153027620231151800) (lf 918829986596061230) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892455) (lf 1098968479434702884) (lf 1892455) (lf 1892455))) (node (node (lf 756683911430455428) (lf 734173611149213724) (lf 9076626837863919976486) (lf 756683911430455428)) (node (lf 59926403915789) (lf 810733700471226396) (lf 59926403915789) (lf 59926403915789)) (node (lf 5167947789) (lf 1008911876090396736) (lf 5167947789) (lf 5167947789)) (node (lf 132507192090799) (lf 1130534361507938372) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11745353871) (lf 819750800632234030) (lf 9002983993249698086980) (lf 11745353871)) (node (lf 29140480991253) (lf 100066161770526) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441748119) (lf 698136016963354636) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986683961) (lf 127552476479496) (lf 7986683961) (lf 7986683961))) (node (node (lf 118208171532435) (lf 14362001475) (lf 118208171532435) (lf 118208171532435)) (node (lf 499763) (lf 14362673238) (lf 499763) (lf 499763)) (node (lf 794719) (lf 16845553686) (lf 794719) (lf 794719)) (node (lf 3522847) (lf 134149948997646) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630683653) (lf 3309923) (lf 135253084520516) (lf 4630683653)) (node (lf 10847144912193109418018) (lf 1080943082922901520) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 97926681079912863791333380) (lf 100067638165556) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 1062940781927301158) (lf 16040911047) (lf 16040911047))) (node (node (lf 42333143932933) (lf 1008895937198424092) (lf 1062957271447273520) (lf 42333143932933)) (node (lf 1433647) (lf 918820091528314908) (lf 1433647) (lf 1433647)) (node (lf 16040681671) (lf 15033172040) (lf 16040681671) (lf 16040681671)) (node (lf 7584161841) (lf 1130537660177088582) (lf 7584161841) (lf 7584161841))) (node (node (lf 79724123619464) (lf 98960878764067) (lf 9003074076237361938520) (lf 79724123619464)) (node (lf 6936804533563976614036) (lf 117658348077086) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348821) (lf 1130522263121756172) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303419248833) (lf 7969876220142187741192) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 101165137297544) (lf 702640712344371216) (lf 101165137297544) (lf 101165137297544)) (node (lf 1466523) (lf 810742496564248620) (lf 1466523) (lf 1466523)) (node (lf 123709958095064) (lf 1130534358420930582) (lf 123709958095064) (lf 123709958095064)) (node (lf 3408175) (lf 7305793440084505690132) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4764803079) (lf 3375481) (lf 135255500439656) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 7526983236581629083676) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575395639430) (lf 12080283700) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131957033582760) (lf 127553751547952) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 95118293049477) (lf 89620801552414) (lf 140753326932016) (lf 95118293049477)) (node (lf 1071952929991475342) (lf 92369580523550) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510190609) (lf 698136016694919176) (lf 6510190609) (lf 6510190609)) (node (lf 16309182643) (lf 1130537662458789992) (lf 16309182643) (lf 16309182643))) (node (node (lf 46731190509587) (lf 963875879145463872) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730989123407855638) (lf 95668786593838) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778323) (lf 747682759824424974) (lf 778323) (lf 778323)) (node (lf 3514795) (lf 8781695088973470040072) (lf 3514795) (lf 3514795))) (node (node (lf 10478164998020038606868) (lf 810740301567524880) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12685058221) (lf 94563637723180) (lf 12685058221) (lf 12685058221)) (node (lf 1925351) (lf 16846094424) (lf 1925351) (lf 1925351)) (node (lf 3359035) (lf 882787994900496406) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 864780748316999696) (lf 9076626836764408348708) (lf 13356032135)) (node (lf 1044936279962452104) (lf 7084324429206577840156) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729259970569) (lf 112162400469046) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507057823917) (lf 1071957876786708536) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9961448974183116652550) (lf 810742501865848876) (lf 1153049060304551992) (lf 9961448974183116652550)) (node (lf 11216124835161333661712) (lf 783713201413275678) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 48933972254741) (lf 891797947497889800) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986896983) (lf 7231754255613330292744) (lf 7986896983) (lf 7986896983))) (node (node (lf 30238650327059) (lf 589891) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953558581) (lf 105564391243840) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056395) (lf 140747891392526) (lf 2056395) (lf 2056395)) (node (lf 3195157) (lf 17181016076) (lf 3195157) (lf 3195157))) (node (node (lf 855771350710796430) (lf 774698306382430224) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575583) (lf 7896017207143898185774) (lf 12953575583) (lf 12953575583)) (node (lf 7315693637) (lf 90170355744804) (lf 7315693637) (lf 7315693637)) (node (lf 3293509) (lf 17181212708) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90117) (lf 3293511) (lf 129753513033766) (lf 90117)) (node (lf 303139) (lf 7527055287578597376016) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 7527091332868290822190) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 1130511269615927332) (lf 15906709733) (lf 15906709733))) (node (node (lf 9740205138888510980100) (lf 918813493921341456) (lf 7969885242734605287460) (lf 9740205138888510980100)) (node (lf 11611234443) (lf 8855211860285916020764) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 8855401025763917086774) (lf 1663051) (lf 1663051)) (node (lf 8855504637150434525356) (lf 140749837656120) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 96216999387271) (lf 94568939323436) (lf 1153055657374416952) (lf 96216999387271)) (node (lf 92487031301390908245950482) (lf 7084360459103108497438) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974726248130400632852) (lf 1130531058946473992) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 135805928259798) (lf 7305577260705321746440) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10256777044238822162438) (lf 1080976073842098252) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101717107974313) (lf 112161460944968) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510321741) (lf 1130494775867523092) (lf 6510321741) (lf 6510321741)) (node (lf 3375389) (lf 8560172032700990390284) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335443) (lf 3440987) (lf 127555697705016) (lf 1335443)) (node (lf 95119098552453) (lf 819734302656217104) (lf 95119098552453) (lf 95119098552453)) (node (lf 581699) (lf 112161863598126) (lf 581699) (lf 581699)) (node (lf 7986864231) (lf 91269867372582) (lf 7986864231) (lf 7986864231))) (node (node (lf 13624254603) (lf 878297595318222876) (lf 9076689888258703278118) (lf 13624254603)) (node (lf 130303739125925) (lf 819740899725983772) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871693) (lf 123158187999296) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911023) (lf 140750642962500) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140973581) (lf 918829992434565166) (lf 9076843027138708570180) (lf 1140973581)) (node (lf 93091568025198314593337380) (lf 918821190503039006) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415255) (lf 1130493675819008012) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693418338862825560) (lf 7305649318299359805448) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 7896026205551422750854) (lf 16107044931) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11584834534455200006170) (lf 7084333445201925619756) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101321431) (lf 137998776008726) (lf 15101321431) (lf 15101321431)) (node (lf 3309861) (lf 675621311187435540) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221568645) (lf 3309929) (lf 134153707094086) (lf 13221568645)) (node (lf 96218610196615) (lf 1080943082922999824) (lf 96218610196615) (lf 96218610196615)) (node (lf 1026932878448541828) (lf 8265006135112823734324) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870068535266164902) (lf 1130537658029604902) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95117487743115) (lf 92369916772382) (lf 1044943972181000240) (lf 95117487743115)) (node (lf 25841409253391) (lf 1080949679992766492) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040845455) (lf 123158993305676) (lf 16040845455) (lf 16040845455)) (node (lf 132507124990184) (lf 1044953871208480856) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1204243) (lf 12080144436) (lf 9003074085033454960744) (lf 1204243)) (node (lf 9002857885867424645268) (lf 819749701456150572) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401673) (lf 1071941932861472780) (lf 5973401673) (lf 5973401673)) (node (lf 141303352131776) (lf 1153029265873731592) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 118759605043336) (lf 6420178585559972954128) (lf 118759605043336) (lf 118759605043336)) (node (lf 9224227824150015983770) (lf 7527091331768779194412) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843877) (lf 11141341222) (lf 843877) (lf 843877)) (node (lf 3244337) (lf 90170020102166) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4764917767) (lf 3416479) (lf 134156391448686) (lf 4764917767)) (node (lf 128105521160359) (lf 810740302372831260) (lf 128105521160359) (lf 128105521160359)) (node (lf 5973286983) (lf 864791188845625398) (lf 5973286983) (lf 5973286983)) (node (lf 16040960235) (lf 138004682096688) (lf 16040960235) (lf 16040960235))) (node (node (lf 7526974222789667537028) (lf 10940039198) (lf 7969876246530466807864) (lf 7526974222789667537028)) (node (lf 26941189365777) (lf 6420241643651337650206) (lf 26941189365777) (lf 26941189365777)) (node (lf 7584096273) (lf 16845438984) (lf 7584096273) (lf 7584096273)) (node (lf 134706416615604) (lf 1099009161364930670) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10182836931262867980292) (lf 13087801408) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802102669463) (lf 98967321378868) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810643) (lf 882790748645785614) (lf 1810643) (lf 1810643)) (node (lf 3260681) (lf 78074720927756) (lf 3260681) (lf 3260681))) (node (node (lf 990878240020267148) (lf 92368641097744) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592303) (lf 112161729380396) (lf 4362592303) (lf 4362592303)) (node (lf 1925315) (lf 15973179502) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 9076770944255903072278) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 17181229094) (lf 1106053)) (node (lf 1351843) (lf 95667175669776) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702576) (lf 100067235512366) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443613413) (lf 1130522264732368932) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731907719) (lf 107212048072720) (lf 8707908128071660404772) (lf 9731907719)) (node (lf 1417261) (lf 7895990175650529263644) (lf 1417261) (lf 1417261)) (node (lf 1925323) (lf 105558754000960) (lf 1925323) (lf 1925323)) (node (lf 1957999) (lf 972885282054144068) (lf 1957999) (lf 1957999))) (node (node (lf 11745239183) (lf 918841537910636588) (lf 8707755023276515573828) (lf 11745239183)) (node (lf 12282388627) (lf 8264952079822667284510) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254295) (lf 1130534357481406472) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805122822326) (lf 7305586267904576503816) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 10671546503) (lf 123156241842260) (lf 10671546503) (lf 10671546503)) (node (lf 12416639145) (lf 131952670539848) (lf 12416639145) (lf 12416639145)) (node (lf 6241755165) (lf 1130511268542185492) (lf 6241755165) (lf 6241755165)) (node (lf 3490077) (lf 91268994875406) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3375457) (lf 17181376568) (lf 1409359877)) (node (lf 125906229502117) (lf 864770298930003984) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 117659421818926) (lf 1630403) (lf 1630403)) (node (lf 7986798631) (lf 1130511269750145062) (lf 7986798631) (lf 7986798631))) (node (node (lf 1155085) (lf 864780749122306076) (lf 1044936275599491120) (lf 1155085)) (node (lf 130304812884109) (lf 864776895999770652) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960629901) (lf 13690830920) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129856946225) (lf 1044943975603830854) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 26939175837705) (lf 1008901984982138926) (lf 8707908146763358076998) (lf 26939175837705)) (node (lf 134702322573461) (lf 10603790366) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061571270) (lf 137998104920076) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693417238545760312) (lf 972852292208689160) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 12416376969) (lf 6346382602065745772560) (lf 12416376969) (lf 12416376969)) (node (lf 1548443) (lf 8264925065921484406828) (lf 1548443) (lf 1548443)) (node (lf 14967038111) (lf 891797948437413910) (lf 14967038111) (lf 14967038111)) (node (lf 3227943) (lf 118757188632596) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074183301) (lf 3309933) (lf 129756868477016) (lf 11074183301)) (node (lf 100617059360903) (lf 131951059927056) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027664485213765386246) (lf 1080962874132201524) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 13282160193960349040712) (lf 138001057775664) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112711552835723) (lf 819744752982736926) (lf 1044953867785797680) (lf 112711552835723)) (node (lf 91276186993368266130636814) (lf 123155772080156) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130856783528078) (lf 15033172052) (lf 130856783528078) (lf 130856783528078)) (node (lf 1990771) (lf 1130534362850115672) (lf 1990771) (lf 1990771))) (node (node (lf 12013707411) (lf 963870381587324982) (lf 1153056760107286632) (lf 12013707411)) (node (lf 31339772698647) (lf 94569274966060) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288969) (lf 1107970729880502284) (lf 6510288969) (lf 6510288969)) (node (lf 3195139) (lf 9002902895471056437256) (lf 3195139) (lf 3195139))) (node (node (lf 1286299) (lf 711647910793822224) (lf 1286299) (lf 1286299)) (node (lf 4362575901) (lf 100067101294636) (lf 4362575901) (lf 4362575901)) (node (lf 876611) (lf 12349300792) (lf 876611) (lf 876611)) (node (lf 3375413) (lf 17181098006) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208302727) (lf 3441023) (lf 17181868148) (lf 11208302727)) (node (lf 128104447385737) (lf 92369446404124) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933166964745) (lf 8265006136212335362102) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129722466349) (lf 138005219033136) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7527046286980976582788) (lf 107213927809068) (lf 9076689898154307928120) (lf 7527046286980976582788)) (node (lf 62125695688721) (lf 7527046288075924013086) (lf 62125695688721) (lf 62125695688721)) (node (lf 1513271053890682896) (lf 1130494775062216712) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 16443539636) (lf 140753461534830) (lf 16443539636) (lf 16443539636))) (node (node (lf 99516339626131) (lf 112163272884296) (lf 99516339626131) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 100066833006646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827027) (lf 1130531059349127182) (lf 1827027) (lf 1827027)) (node (lf 3244301) (lf 101164465455116) (lf 3244301) (lf 3244301))) (node (node (lf 1302559) (lf 11275468816) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 11543412780) (lf 4228309023) (lf 4228309023)) (node (lf 8929278100447367282850) (lf 16510050422) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506497) (lf 107763145932836) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 15838576688) (lf 1597573)) (node (lf 1351717) (lf 7527082309176361648144) (lf 1351717) (lf 1351717)) (node (lf 141300197728441) (lf 8265006131814288850990) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547813) (lf 1130533259848810532) (lf 16443547813) (lf 16443547813))) (node (node (lf 92918464454789) (lf 10939924496) (lf 7305739406784581795878) (lf 92918464454789)) (node (lf 26941055082509) (lf 7084360458003596869660) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996997) (lf 7896125303430559924288) (lf 5167996997) (lf 5167996997)) (node (lf 7449927727) (lf 1062957274601717828) (lf 7449927727) (lf 7449927727))) (node (node (lf 96217938911367) (lf 11543273516) (lf 8560262135479863541828) (lf 96217938911367)) (node (lf 1482805) (lf 7527091324072197799966) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 1130538755527983112) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913337) (lf 107761266884616) (lf 7986913337) (lf 7986913337))) (node (node (lf 14429642887) (lf 1597524) (lf 14429642887) (lf 14429642887)) (node (lf 12953526441) (lf 1376340) (lf 12953526441) (lf 12953526441)) (node (lf 123160135041180) (lf 1130534358286712852) (lf 123160135041180) (lf 123160135041180)) (node (lf 3440927) (lf 118756785979406) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483134469) (lf 3539297) (lf 129755526299716) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 79170474934288) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 7527091336166825705524) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257863) (lf 1130522264866586662) (lf 15638257863) (lf 15638257863))) (node (node (lf 42333143965709) (lf 85767544659996) (lf 891820483057057840) (lf 42333143965709)) (node (lf 1062952877763674252) (lf 918820090991411228) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472097464460) (lf 1008923970718318664) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584194665) (lf 1071965573368102982) (lf 7584194665) (lf 7584194665))) (node (node (lf 10035244958226898321416) (lf 819754099167117364) (lf 8707908156658962727000) (lf 10035244958226898321416)) (node (lf 134702591025301) (lf 963857187447930910) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061472918) (lf 891797947766325260) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 210014640652350) (lf 7305739390291907379208) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14563844233) (lf 7084252365015470014480) (lf 14563844233) (lf 14563844233)) (node (lf 1564827) (lf 7084360466799689891884) (lf 1564827) (lf 1564827)) (node (lf 141302345490649) (lf 1130531059885998102) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375405) (lf 891794094777827348) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1006706695) (lf 3342703) (lf 129757942218856) (lf 1006706695)) (node (lf 8486322024707362447522) (lf 6715326497336932417564) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15503909063) (lf 112162266251316) (lf 15503909063) (lf 15503909063)) (node (lf 1080992019110461608) (lf 138001997414448) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 95118293082253) (lf 89620801454110) (lf 1071984262045827120) (lf 95118293082253)) (node (lf 131404458745999) (lf 810740302507048990) (lf 131404458745999) (lf 131404458745999)) (node (lf 7583932489) (lf 131956428636256) (lf 7583932489) (lf 7583932489)) (node (lf 16443662515) (lf 1130533264412213352) (lf 16443662515) (lf 16443662515))) (node (node (lf 7748434236364146507923) (lf 12214362166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633258007) (lf 819750800967778350) (lf 65424633258007) (lf 65424633258007)) (node (lf 761939) (lf 10403037198) (lf 761939) (lf 761939)) (node (lf 3293443) (lf 9002983960264349253640) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 86871082516496) (lf 1286173) (lf 1286173)) (node (lf 12953559221) (lf 8855301941074556616748) (lf 12953559221) (lf 12953559221)) (node (lf 1990885) (lf 13288824902) (lf 1990885) (lf 1990885)) (node (lf 3359031) (lf 8560027923010472411158) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355835527) (lf 878288798419763216) (lf 7969822192339821985828) (lf 13355835527)) (node (lf 1044928033423917192) (lf 6420241642551826022428) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 4899512329) (lf 12214403126) (lf 4899512329) (lf 4899512329)) (node (lf 132507057873069) (lf 972878684984377400) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 25840603750411) (lf 1376419) (lf 9076770962947600744504) (lf 25840603750411)) (node (lf 62126769446929) (lf 94568603549726) (lf 62126769446929) (lf 62126769446929)) (node (lf 16309182611) (lf 1130504670667014152) (lf 16309182611) (lf 16309182611)) (node (lf 974935) (lf 140753998405750) (lf 974935) (lf 974935))) (node (node (lf 99516339626117) (lf 131952334995528) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651826838) (lf 12215189558) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728715) (lf 1098963530759962638) (lf 1728715) (lf 1728715)) (node (lf 3293455) (lf 129751768203276) (lf 3293455) (lf 3293455))) (node (node (lf 10551960982613777399822) (lf 7084324422609508073488) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 516127) (lf 131952938975276) (lf 516127) (lf 516127)) (node (lf 7047258181) (lf 2097403) (lf 7047258181) (lf 7047258181)) (node (lf 3195205) (lf 129753378816036) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 2097200) (lf 1597575)) (node (lf 10773348927599370608674) (lf 98965710602256) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 140750441922748) (lf 95663149350958) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449944167) (lf 1130537657895387172) (lf 7449944167) (lf 7449944167))) (node (node (lf 1138699) (lf 711654507528044572) (lf 1153022670817132582) (lf 1138699)) (node (lf 90671650296583557193433100) (lf 7896017197248293535772) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7315496973) (lf 1080969471202066496) (lf 7315496973) (lf 7315496973)) (node (lf 16175194343) (lf 1098986071620747332) (lf 16175194343) (lf 16175194343))) (node (node (lf 6420178585566483398790) (lf 819750794189783086) (lf 1153040265016705092) (lf 6420178585566483398790)) (node (lf 31339638464533) (lf 864777994706092062) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881991) (lf 698139315498287116) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852597337) (lf 129751499767816) (lf 7852597337) (lf 7852597337))) (node (node (lf 118209782145171) (lf 15033720928) (lf 118209782145171) (lf 118209782145171)) (node (lf 516147) (lf 1080987067146436704) (lf 516147) (lf 516147)) (node (lf 6510338079) (lf 1130493676490096662) (lf 6510338079) (lf 6510338079)) (node (lf 3178789) (lf 135249460641806) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630814725) (lf 3342691) (lf 17181474884) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 9664266256) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681115941660810297348) (lf 864790089333997620) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 1130533259983028262) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217674757) (lf 1008892084880957468) (lf 1071964470836232240) (lf 42334217674757)) (node (lf 26941189349415) (lf 8855355975473992138780) (lf 26941189349415) (lf 26941189349415)) (node (lf 13624729743) (lf 16107044936) (lf 13624729743) (lf 13624729743)) (node (lf 132507192107241) (lf 1107994370387132486) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 79724123619464) (lf 98960878886964) (lf 9076870059731589120088) (lf 79724123619464)) (node (lf 9002857885867424759972) (lf 123155906297886) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106603593) (lf 1044920335097200652) (lf 48934106603593) (lf 48934106603593)) (node (lf 17248944352) (lf 8560172030501967134728) (lf 17248944352) (lf 17248944352))) (node (node (lf 118757323341960) (lf 8855139796094808195088) (lf 118757323341960) (lf 118757323341960)) (node (lf 2056371) (lf 8264952087519248678956) (lf 2056371) (lf 2056371)) (node (lf 1153045214564942040) (lf 1130537656955863062) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3457327) (lf 8560172037099036901396) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1543626759) (lf 3424633) (lf 17181769832) (lf 1543626759)) (node (lf 101716168335525) (lf 711654508668895260) (lf 101716168335525) (lf 101716168335525)) (node (lf 4899528773) (lf 8265105214304626065460) (lf 4899528773) (lf 4899528773)) (node (lf 131957033566376) (lf 138004279394352) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 112710479093893) (lf 86867056287774) (lf 1108019656671526960) (lf 112710479093893)) (node (lf 1071961176664260750) (lf 92369580621854) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7583932433) (lf 698139315229851656) (lf 7583932433) (lf 7583932433)) (node (lf 9224480056519836713138) (lf 1130538761970434152) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29139004465157) (lf 1080969474624847936) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107957927) (lf 1008901985317683246) (lf 101717107957927) (lf 101717107957927)) (node (lf 778267) (lf 85221681004558) (lf 778267) (lf 778267)) (node (lf 3547567) (lf 9003056017858387312648) (lf 3547567) (lf 3547567))) (node (node (lf 10478164998020038606860) (lf 819747500822282256) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685058205) (lf 1080958476085690412) (lf 12685058205) (lf 12685058205)) (node (lf 1990887) (lf 15570526312) (lf 1990887) (lf 1990887)) (node (lf 3391803) (lf 891795194289455126) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7305658333200028598407) (lf 864770297789153296) (lf 7305793448880598712356) (lf 7305658333200028598407)) (node (lf 1400875) (lf 774704902646890524) (lf 1400875) (lf 1400875)) (node (lf 7047159881) (lf 963870381587464246) (lf 7047159881) (lf 7047159881)) (node (lf 132507057627309) (lf 1130534360702631992) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 87420906365067) (lf 810742495423397932) (lf 8781713129760258621496) (lf 87420906365067)) (node (lf 1466419) (lf 783713202218582046) (lf 1466419) (lf 1466419)) (node (lf 64327403610133) (lf 1130512367248523272) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986798679) (lf 7969624018563054534664) (lf 7986798679) (lf 7986798679))) (node (node (lf 47830836371475) (lf 1597512) (lf 47830836371475) (lf 47830836371475)) (node (lf 3825655861) (lf 963875884648546368) (lf 3825655861) (lf 3825655861)) (node (lf 1663131) (lf 10403086356) (lf 1663131) (lf 1663131)) (node (lf 3277077) (lf 7969732107153134878732) (lf 3277077) (lf 3277077))) (node (node (lf 999886538786652302) (lf 8855211853688846254096) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819292335) (lf 8264952088618760306734) (lf 12819292335) (lf 12819292335)) (node (lf 7315693605) (lf 137999715532836) (lf 7315693605) (lf 7315693605)) (node (lf 3342661) (lf 11140464678) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90119) (lf 3342663) (lf 130853024677926) (lf 90119)) (node (lf 319523) (lf 783705505637187600) (lf 319523) (lf 319523)) (node (lf 11806208975238779568176) (lf 819750795330633774) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443580645) (lf 891802896575283236) (lf 16443580645) (lf 16443580645))) (node (node (lf 1188989884648439812) (lf 918841536031588368) (lf 8560181053094384680996) (lf 1188989884648439812)) (node (lf 15772000427) (lf 94568469331996) (lf 15772000427) (lf 15772000427)) (node (lf 12175328511995280900106) (lf 117659958689846) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1080994218401956012) (lf 140754334187576) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 9731956871) (lf 94562832375852) (lf 1153056756886061112) (lf 9731956871)) (node (lf 12282405043) (lf 810734799177547806) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 1062934733338279944) (lf 1761367) (lf 1761367)) (node (lf 135805928259766) (lf 8559955857719852957704) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 10671546515) (lf 13691543628) (lf 10671546515) (lf 10671546515)) (node (lf 12416639157) (lf 11274977352) (lf 12416639157) (lf 12416639157)) (node (lf 6510321693) (lf 137998641790996) (lf 6510321693) (lf 6510321693)) (node (lf 3391773) (lf 9002893890470824935436) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 129754720993336) (lf 7158066364012550996100)) (node (lf 125905692598437) (lf 8264961079325340647440) (lf 125905692598437) (lf 125905692598437)) (node (lf 614467) (lf 963865983540953134) (lf 614467) (lf 614467)) (node (lf 7449927751) (lf 137999849750566) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476787339) (lf 810737553593761820) (lf 9076770953051996094502) (lf 11476787339)) (node (lf 103915460010125) (lf 7896026204447548293148) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629957) (lf 131954281152576) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080995317913796782) (lf 140754334285892) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 26939175854089) (lf 918841538044854318) (lf 8560262136579375169606) (lf 26939175854089)) (node (lf 93091568025198314593337364) (lf 86867056328734) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116164807) (lf 747682759690207244) (lf 135804116164807) (lf 135804116164807)) (node (lf 1693418338862825528) (lf 7305658325498614562824) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10134659209) (lf 16107724912) (lf 10134659209) (lf 10134659209)) (node (lf 1564861) (lf 783720897994670124) (lf 1564861) (lf 1564861)) (node (lf 1843423) (lf 1130504671606538262) (lf 1843423) (lf 1843423)) (node (lf 3326245) (lf 90169885884436) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000375941) (lf 3342697) (lf 135253218738246) (lf 10000375941)) (node (lf 127005338443943) (lf 9664364560) (lf 127005338443943) (lf 127005338443943)) (node (lf 125357547602052) (lf 105565196386356) (lf 125357547602052) (lf 125357547602052)) (node (lf 1908841) (lf 1107976778201088038) (lf 1908841) (lf 1908841))) (node (node (lf 112709673787531) (lf 774708756708950046) (lf 1062958370958917680) (lf 112709673787531)) (node (lf 61026049810471) (lf 10469670940) (lf 61026049810471) (lf 61026049810471)) (node (lf 130856783528134) (lf 131955086458956) (lf 130856783528134) (lf 130856783528134)) (node (lf 140753663541484) (lf 1130531064315183192) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1543675923) (lf 864791194952532022) (lf 1153051262549065832) (lf 1543675923)) (node (lf 1499191) (lf 864785697729937452) (lf 1499191) (lf 1499191)) (node (lf 53332287332425) (lf 1130534357749841932) (lf 53332287332425) (lf 53332287332425)) (node (lf 141303352131776) (lf 7969885227341442498568) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1269787) (lf 6641539514444890226704) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 819749695819005996) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 16845684774) (lf 876645) (lf 876645)) (node (lf 3309873) (lf 108861718052886) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4765048839) (lf 3359103) (lf 135255903092846) (lf 4765048839)) (node (lf 128104447402121) (lf 819747501627588636) (lf 128104447402121) (lf 128104447402121)) (node (lf 7047028807) (lf 7527136373262611120182) (lf 7047028807) (lf 7047028807)) (node (lf 15906726059) (lf 134150821412912) (lf 15906726059) (lf 15906726059))) (node (node (lf 7527046280383705464964) (lf 10603749406) (lf 9002893914660080746552) (lf 7527046280383705464964)) (node (lf 62125695688749) (lf 6641602572536254922782) (lf 62125695688749) (lf 62125695688749)) (node (lf 1513271053890715720) (lf 738675560167014408) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 16443654324) (lf 1130537662861443182) (lf 16443654324) (lf 16443654324))) (node (node (lf 10182981059645083369476) (lf 112155286896675) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135801968418983) (lf 1008905283852566580) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810635) (lf 891797947900542990) (lf 1810635) (lf 1810635)) (node (lf 3293449) (lf 7969633027961332547596) (lf 3293449) (lf 3293449))) (node (node (lf 990895282651873428) (lf 963862688898400272) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592287) (lf 963864884029325356) (lf 4362592287) (lf 4362592287)) (node (lf 1925283) (lf 16846274670) (lf 1925283) (lf 1925283)) (node (lf 3375425) (lf 91270471270436) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 13153894448) (lf 1138821)) (node (lf 1368227) (lf 6715425569931664982032) (lf 1368227) (lf 1368227)) (node (lf 1441187619047669808) (lf 864786790799114286) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906676933) (lf 1044925283906158628) (lf 15906676933) (lf 15906676933))) (node (node (lf 92918464454791) (lf 963877532305375248) (lf 8781695104366632828964) (lf 92918464454791)) (node (lf 26941055131685) (lf 8855220867485170778140) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663115) (lf 1008911876090298432) (lf 1663115) (lf 1663115)) (node (lf 7584211051) (lf 1130522266879852612) (lf 7584211051) (lf 7584211051))) (node (node (lf 96217938911371) (lf 963864889196724268) (lf 9002902928456405270596) (lf 96217938911371)) (node (lf 16308953267) (lf 8855247890182446678046) (lf 16308953267) (lf 16308953267)) (node (lf 65426781003799) (lf 1098963530357309448) (lf 65426781003799) (lf 65426781003799)) (node (lf 1112522164304265398) (lf 8559964864919107715080) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12282224791) (lf 131948912214051) (lf 12282224791) (lf 12282224791)) (node (lf 106115288703145) (lf 1376328) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101305037) (lf 891797948303196180) (lf 15101305037) (lf 15101305037)) (node (lf 3522845) (lf 9529851918) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3408225) (lf 108864805060676) (lf 2483101701)) (node (lf 6641602578041397330052) (lf 8855301925681393827856) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663171) (lf 123156980039726) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 891803996086911014) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957888523) (lf 89620667236380) (lf 1098979471933243440) (lf 24740957888523)) (node (lf 846771849111306380) (lf 7896071240443822080028) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062970472097464516) (lf 117653516222536) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584211049) (lf 1130531063107223622) (lf 7584211049) (lf 7584211049))) (node (node (lf 1140957193) (lf 1080959579020197934) (lf 9003056051943247773766) (lf 1140957193)) (node (lf 103916265447573) (lf 918821191039942686) (lf 103916265447573) (lf 103916265447573)) (node (lf 8191327264458147414166) (lf 828747552983023628) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056435) (lf 1044909887320358920) (lf 2056435) (lf 2056435))) (node (node (lf 14563860617) (lf 6420169578360718196752) (lf 14563860617) (lf 14563860617)) (node (lf 2056381) (lf 8855220876281263800364) (lf 2056381) (lf 2056381)) (node (lf 1826975) (lf 1130512368188047382) (lf 1826975) (lf 1826975)) (node (lf 3309863) (lf 134150351650836) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3162479) (lf 134154915053656) (lf 13221666949)) (node (lf 127005875364007) (lf 756691609286066204) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736542807803314182) (lf 12080185396) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132506789404841) (lf 107762541953072) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 86321394720901) (lf 878301993499017246) (lf 1062968266563715120) (lf 86321394720901)) (node (lf 91277957943850287122169870) (lf 131951865233436) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130856783495310) (lf 16107044948) (lf 130856783495310) (lf 130856783495310)) (node (lf 7986913395) (lf 1130537661385048152) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161191059) (lf 963877534855512118) (lf 9003083094431732973676) (lf 14161191059)) (node (lf 65424767508519) (lf 1008900885806055468) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101272279) (lf 140747891376140) (lf 15101272279) (lf 15101272279)) (node (lf 3219847) (lf 9076689871766028861448) (lf 3219847) (lf 3219847))) (node (node (lf 1302683) (lf 7526983229984559317008) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 864785692092792876) (lf 4094074925) (lf 4094074925)) (node (lf 106994141370981130044981282) (lf 16845832248) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391797) (lf 6125057705276382412822) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355786375) (lf 3473791) (lf 17181884534) (lf 13355786375)) (node (lf 128105521160329) (lf 1008898685977493532) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259986953) (lf 105565330604086) (lf 57729259986953) (lf 57729259986953)) (node (lf 59930162339885) (lf 882806692436803640) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1171471) (lf 105564391891008) (lf 8560262128882793775160) (lf 1171471)) (node (lf 35737416605713) (lf 774706002963824670) (lf 35737416605713) (lf 35737416605713)) (node (lf 5839167571) (lf 85221278351368) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 1130538762775740532) (lf 2023543) (lf 2023543))) (node (node (lf 10537312389) (lf 5637734467) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925158) (lf 963870387090407478) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827019) (lf 1130533258372415502) (lf 1827019) (lf 1827019)) (node (lf 3162383) (lf 107761535320076) (lf 3162383) (lf 3162383))) (node (node (lf 10551816850382935736334) (lf 6420241635954756255760) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516151) (lf 117659287601196) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 16846340214) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 108862657576996) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 15972810800) (lf 1138823)) (node (lf 29140078338053) (lf 810727103401459728) (lf 29140078338053) (lf 29140078338053)) (node (lf 106115624304824) (lf 8855301942174068244526) (lf 106115624304824) (lf 106115624304824)) (node (lf 15369543845) (lf 1071946881670430756) (lf 15369543845) (lf 15369543845))) (node (node (lf 11342520453) (lf 9664225296) (lf 7969822193439333613606) (lf 11342520453)) (node (lf 59926672416805) (lf 810733699665920028) (lf 59926672416805) (lf 59926672416805)) (node (lf 6241755205) (lf 112163071557696) (lf 6241755205) (lf 6241755205)) (node (lf 13503521126143666995246) (lf 1130533261996294212) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10671480967) (lf 13087637548) (lf 8707836088069808390212) (lf 10671480967)) (node (lf 31339638579237) (lf 819741999237611550) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441748167) (lf 140747891343368) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986815065) (lf 108860778528776) (lf 7986815065) (lf 7986815065))) (node (node (lf 14429905047) (lf 14362001443) (lf 14429905047) (lf 14429905047)) (node (lf 864792845495992488) (lf 1008923975550238806) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1826911) (lf 1130537656821645332) (lf 1826911) (lf 1826911)) (node (lf 3473695) (lf 129751902421006) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630618117) (lf 3162467) (lf 130855037943876) (lf 4630618117)) (node (lf 1368103) (lf 963849490866438160) (lf 1368103) (lf 1368103)) (node (lf 97926681115943860034904130) (lf 8264961099116549947444) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638257831) (lf 1044926383417786406) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217707533) (lf 963859940924637212) (lf 972885277557686320) (lf 42334217707533)) (node (lf 8707709974640019669132) (lf 85767544700956) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 1080981565829988424) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722695729) (lf 1130534361642156102) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 79724190736521) (lf 864790088797028387) (lf 9003056061838852423768) (lf 79724190736521)) (node (lf 134702859460757) (lf 1080950779504394270) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798001593970114710) (lf 1130512367516958732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 210014640521278) (lf 9076626821371245559816) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 14564139157) (lf 702640711539064848) (lf 14564139157) (lf 14564139157)) (node (lf 2056383) (lf 810742495758942252) (lf 2056383) (lf 2056383)) (node (lf 141302345474265) (lf 1130533258909286422) (lf 141302345474265) (lf 141302345474265)) (node (lf 3391789) (lf 972858889278455828) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1543577607) (lf 3482023) (lf 130857453863016) (lf 1543577607)) (node (lf 8486285992611741450374) (lf 7084261378811794538524) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14430036103) (lf 1008905279020630068) (lf 14430036103) (lf 14430036103)) (node (lf 1080992019110461608) (lf 118757658394672) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 112710479126669) (lf 86866250981406) (lf 1108013059601662000) (lf 112710479126669)) (node (lf 855780147877691534) (lf 819747501761806366) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5167980561) (lf 698134917183275016) (lf 5167980561) (lf 5167980561)) (node (lf 16577880275) (lf 1071984265065775208) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220629) (lf 105557948653632) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 864786797241565230) (lf 65424633159703) (lf 65424633159703)) (node (lf 761931) (lf 738675560569667598) (lf 761931) (lf 761931)) (node (lf 3350935) (lf 1153040260990173192) (lf 3350935) (lf 3350935))) (node (node (lf 10478020865789331144716) (lf 774711504548495376) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953559213) (lf 105564659515436) (lf 12953559213) (lf 12953559213)) (node (lf 1876163) (lf 16845946950) (lf 1876163) (lf 1876163)) (node (lf 3424567) (lf 9076536757075279380502) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208417415) (lf 774708755769425936) (lf 8560118002699601379364) (lf 11208417415)) (node (lf 8560118005452542083208) (lf 6641602571436743295004) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57730333745221) (lf 918834385179476022) (lf 57730333745221) (lf 57730333745221)) (node (lf 130307900154029) (lf 1130522266074546232) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 25840603750407) (lf 783720904101576748) (lf 9003056044246666379320) (lf 25840603750407)) (node (lf 11216124826914795126800) (lf 6715398556030482104350) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1089988771729391762) (lf 882790748243132424) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 974903) (lf 140754334695542) (lf 974903) (lf 974903))) (node (node (lf 810733704834072708) (lf 131954482479176) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653868811560468630) (lf 105564391145536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056403) (lf 1107970730014720014) (lf 2056403) (lf 2056403)) (node (lf 3457297) (lf 134149814779916) (lf 3457297) (lf 3457297))) (node (node (lf 10551960982613777367054) (lf 774698305577123856) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575607) (lf 7084360467899201519662) (lf 12953575607) (lf 12953575607)) (node (lf 7047258149) (lf 747687708499165220) (lf 7047258149) (lf 7047258149)) (node (lf 3227973) (lf 134151425392676) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204363) (lf 3490135) (lf 107764488110136) (lf 1204363)) (node (lf 10773348923200854310916) (lf 7084369458605781860368) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 140750441922744) (lf 963865983540854830) (lf 140750441922744) (lf 140750441922744)) (node (lf 7986815079) (lf 1107975678689460260) (lf 7986815079) (lf 7986815079))) (node (node (lf 1006739467) (lf 878288799225069596) (lf 7969876236634862157862) (lf 1006739467)) (node (lf 90673421238059478307651620) (lf 8855247889082935050268) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928551661581) (lf 12885590080) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192058031) (lf 1130537660042870852) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1187857) (lf 864786796906020910) (lf 8707908145663846449220) (lf 1187857)) (node (lf 64325255864357) (lf 864777995511398430) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804653084887) (lf 698140415009931276) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852597305) (lf 134149546344456) (lf 7852597305) (lf 7852597305))) (node (node (lf 100615985488007) (lf 15033172035) (lf 100615985488007) (lf 100615985488007)) (node (lf 516139) (lf 15033761888) (lf 516139) (lf 516139)) (node (lf 778327) (lf 747682760361295894) (lf 778327) (lf 778327)) (node (lf 3195173) (lf 17181032462) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9463472261) (lf 3178857) (lf 118760544075846) (lf 9463472261)) (node (lf 10847144912192639614982) (lf 8855355968876922372112) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681115943859833552900) (lf 7527136372163099492404) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781959) (lf 1071947981182058534) (lf 16577781959) (lf 16577781959))) (node (node (lf 42334217805837) (lf 10940022812) (lf 1107993268392067120) (lf 42334217805837)) (node (lf 26941189316623) (lf 112160655638556) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040681615) (lf 1080976068271833164) (lf 16040681615) (lf 16040681615)) (node (lf 141303419363565) (lf 1130538759688732742) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9731948684) (lf 963869287243235380) (lf 9076897081329353392216) (lf 9731948684)) (node (lf 9002857885867424759956) (lf 131951999451166) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973401685) (lf 1130531059214909452) (lf 5973401685) (lf 5973401685)) (node (lf 17248944320) (lf 8707745983091911983112) (lf 17248944320) (lf 17248944320))) (node (node (lf 118759605059732) (lf 85771570872336) (lf 118759605059732) (lf 118759605059732)) (node (lf 1400987) (lf 8855247897879028072492) (lf 1400987) (lf 1400987)) (node (lf 140752589668572) (lf 1130538756467507222) (lf 140752589668572) (lf 140752589668572)) (node (lf 3506479) (lf 9002893894868871446548) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2617368583) (lf 3449251) (lf 134156257230956) (lf 2617368583)) (node (lf 92919941079177) (lf 8855148809891132719132) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933166964805) (lf 117659824472116) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449976939) (lf 129752774836272) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552835717) (lf 963859941058854942) (lf 140753863868464) (lf 112711552835717)) (node (lf 1071961176664227982) (lf 1008898686111711262) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7584096329) (lf 698140414741495816) (lf 7584096329) (lf 7584096329)) (node (lf 2007157) (lf 1071986464089030764) (lf 2007157) (lf 2007157))) (node (node (lf 46731190509573) (lf 12885426211) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015777091751) (lf 1080959579355742254) (lf 105015777091751) (lf 105015777091751)) (node (lf 680011) (lf 137998239137806) (lf 680011) (lf 680011)) (node (lf 3178761) (lf 9076842994153359736840) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663780156267462668) (lf 864783497096069136) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12684992669) (lf 11543314476) (lf 12684992669) (lf 12684992669)) (node (lf 1892547) (lf 16846225512) (lf 1892547) (lf 1892547)) (node (lf 3473723) (lf 972859988790083606) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1122313) (lf 89619861930000) (lf 7969876235535350530084) (lf 1122313)) (node (lf 3154485291) (lf 7527046286976412385308) (lf 3154485291) (lf 3154485291)) (node (lf 5973286921) (lf 1080963973643927606) (lf 5973286921) (lf 5973286921)) (node (lf 130307497500845) (lf 1098979474550980664) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96216999387275) (lf 819749701120606252) (lf 9003074058645175894072) (lf 96216999387275)) (node (lf 3691421747) (lf 7895990176750040891422) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 972862740790706184) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 78074452492296) (lf 7986667575) (lf 7986667575))) (node (node (lf 47830836371463) (lf 112155823800387) (lf 47830836371463) (lf 47830836371463)) (node (lf 4362543159) (lf 1008911880922333248) (lf 4362543159) (lf 4362543159)) (node (lf 9224371956932425629850) (lf 738675560972320788) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162391) (lf 972854491231944716) (lf 3162391) (lf 3162391))) (node (node (lf 999903581552459926) (lf 94567664025616) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292319) (lf 98967723868206) (lf 12819292319) (lf 12819292319)) (node (lf 7852564549) (lf 828752501791981604) (lf 7852564549) (lf 7852564549)) (node (lf 3162439) (lf 101166210285606) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155659) (lf 3293515) (lf 134151559610406) (lf 155659)) (node (lf 352291) (lf 8264925050528321617936) (lf 352291) (lf 352291)) (node (lf 11806208975238779568176) (lf 7896026214343152943150) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241477) (lf 1130512369127571492) (lf 15638241477) (lf 15638241477))) (node (node (lf 1188989885118226438) (lf 89619862028304) (lf 8560262117887677497380) (lf 1188989885118226438)) (node (lf 11745452171) (lf 7084333436405832597532) (lf 11745452171) (lf 11745452171)) (node (lf 1679563) (lf 123157516910646) (lf 1679563) (lf 1679563)) (node (lf 1067481769849749676) (lf 891820488761327684) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 96217938927759) (lf 107213927022636) (lf 7969885260326791331908) (lf 96217938927759)) (node (lf 12148170899) (lf 7527082316872943042590) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254343) (lf 1130533257969762312) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805928128694) (lf 6124994647185017716744) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 12282159251) (lf 13690830915) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719529) (lf 117659019165768) (lf 106115288719529) (lf 106115288719529)) (node (lf 6241820749) (lf 1130504671472320532) (lf 6241820749) (lf 6241820749)) (node (lf 3440925) (lf 8707836057283482812428) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3539291) (lf 134152767569976) (lf 1089541)) (node (lf 99517145063557) (lf 8855256889685120040976) (lf 99517145063557) (lf 99517145063557)) (node (lf 680003) (lf 1080959575597416494) (lf 680003) (lf 680003)) (node (lf 7449927719) (lf 1130504672680280102) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624270987) (lf 819740898585133084) (lf 8707908129171172032550) (lf 13624270987)) (node (lf 130304812884133) (lf 100066027552796) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793800333) (lf 112155823800392) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974385) (lf 972886381565771846) (lf 1974385) (lf 1974385))) (node (node (lf 1140973577) (lf 95668451049518) (lf 9002983994349209714758) (lf 1140973577)) (node (lf 101716973740181) (lf 963857187447832606) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653068487) (lf 1130494775330652172) (lf 135804653068487) (lf 135804653068487)) (node (lf 1693418338862694456) (lf 8560036922513145774088) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 12416376981) (lf 5829873768000938803216) (lf 12416376981) (lf 12416376981)) (node (lf 1548467) (lf 7527055302971760164908) (lf 1548467) (lf 1548467)) (node (lf 15101321375) (lf 882790749182656534) (lf 15101321375) (lf 15101321375)) (node (lf 3162407) (lf 107762072190996) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074117765) (lf 3195245) (lf 17181491270) (lf 11074117765)) (node (lf 100616656707719) (lf 117657408552976) (lf 100616656707719) (lf 100616656707719)) (node (lf 1026932878448541828) (lf 918833285130944564) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584161895) (lf 1130538757541249062) (lf 7584161895) (lf 7584161895))) (node (node (lf 95118293049483) (lf 878297595452440606) (lf 1071965570347876400) (lf 95118293049483)) (node (lf 34637770711055) (lf 8855401011470265925660) (lf 34637770711055) (lf 34637770711055)) (node (lf 122059348295822) (lf 1080981565829988436) (lf 122059348295822) (lf 122059348295822)) (node (lf 140753663541480) (lf 1130533263338471512) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3422740499) (lf 100060390514742) (lf 9076897090125446414440) (lf 3422740499)) (node (lf 31339772796951) (lf 94569274867756) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510288981) (lf 1098963530625744908) (lf 6510288981) (lf 6510288981)) (node (lf 3162371) (lf 8560181037701221892104) (lf 3162371) (lf 3162371))) (node (node (lf 237595) (lf 6715326490739862650896) (lf 237595) (lf 237595)) (node (lf 4362575925) (lf 7896026213243641315372) (lf 4362575925) (lf 4362575925)) (node (lf 876647) (lf 1269808) (lf 876647) (lf 876647)) (node (lf 3195187) (lf 118757322850326) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 17181818990) (lf 9597689991)) (node (lf 101716168319113) (lf 864783497901375516) (lf 101716168319113) (lf 101716168319113)) (node (lf 4899528713) (lf 864791189650931766) (lf 4899528713) (lf 4899528713)) (node (lf 9224444023324234301610) (lf 138005084799024) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7527046286980976582794) (lf 13087522846) (lf 9076680890955053170744) (lf 7527046286980976582794)) (node (lf 35737416622097) (lf 7084324430306089467934) (lf 35737416622097) (lf 35737416622097)) (node (lf 1513271052548505616) (lf 1130493675550572552) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 134706416615604) (lf 1108016360619688046) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10537312403) (lf 112161125400648) (lf 10537312403) (lf 10537312403)) (node (lf 135802505322663) (lf 1080962877890625588) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056413) (lf 972862741193359374) (lf 2056413) (lf 2056413)) (node (lf 3326217) (lf 90169349013516) (lf 3326217) (lf 3326217))) (node (node (lf 990895282651873420) (lf 1008898685172187152) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 532543) (lf 1008900880974118956) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 16375832692) (lf 1990851) (lf 1990851)) (node (lf 3408193) (lf 11006246948) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3293521) (lf 14496235568) (lf 1204357)) (node (lf 1400995) (lf 7084360451406527102992) (lf 1400995) (lf 1400995)) (node (lf 1441187618913452080) (lf 864786791604420654) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15906676901) (lf 1130531060825522212) (lf 15906676901) (lf 15906676901))) (node (node (lf 11342520455) (lf 1080953530431176720) (lf 9076843009546522525732) (lf 11342520455)) (node (lf 26941055131661) (lf 95667980976156) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772246155) (lf 12885491776) (lf 15772246155) (lf 15772246155)) (node (lf 7584210991) (lf 1044942876092203076) (lf 7584210991) (lf 7584210991))) (node (node (lf 10671480971) (lf 1080958479508570156) (lf 9076689904751377694788) (lf 10671480971)) (node (lf 16308920467) (lf 98966650126366) (lf 16308920467) (lf 16308920467)) (node (lf 65426780905495) (lf 1130537656016338952) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913385) (lf 9127198728) (lf 7986913385) (lf 7986913385))) (node (node (lf 14429708439) (lf 1335380) (lf 14429708439) (lf 14429708439)) (node (lf 12953526453) (lf 13691584588) (lf 12953526453) (lf 12953526453)) (node (lf 15101304989) (lf 1044920335634071572) (lf 15101304989) (lf 15101304989)) (node (lf 3359007) (lf 101164599672846) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3490145) (lf 118760409858116) (lf 4630585349)) (node (lf 8412490009117514285188) (lf 105562780467216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1728707) (lf 131953073193006) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 1130512369261789222) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143932939) (lf 85766739353628) (lf 1107986671322202160) (lf 42333143932939)) (node (lf 1062952877763674276) (lf 8855301932278463594524) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 990904631520952460) (lf 131948912214088) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856913457) (lf 1062958374113345606) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288473613) (lf 11678277678) (lf 9076843028238220197958) (lf 3288473613)) (node (lf 101716973625493) (lf 8855355976573503766558) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571222) (lf 882790748511567884) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056427) (lf 1071931485487235080) (lf 2056427) (lf 2056427))) (node (node (lf 14564139159) (lf 6641530507245635469328) (lf 14564139159) (lf 14564139159)) (node (lf 1564851) (lf 95669054717996) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 1130522263792844822) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 135249863294996) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221798021) (lf 3285391) (lf 135254426697816) (lf 13221798021)) (node (lf 127005875298439) (lf 6346391615862070296604) (lf 127005875298439) (lf 127005875298439)) (node (lf 98531217821732469624815622) (lf 918833285667848244) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789388457) (lf 138001863180336) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 95117487743109) (lf 864780749256523806) (lf 1108004263508508720) (lf 95117487743109)) (node (lf 96218744414351) (lf 774711505488019486) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071978770662473870) (lf 123159664394326) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16577896691) (lf 1130538760896692312) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161207443) (lf 12214255651) (lf 1153056760912593012) (lf 14161207443)) (node (lf 65424767508503) (lf 1080958479844114476) (lf 65424767508503) (lf 65424767508503)) (node (lf 15034163414) (lf 698140415144149006) (lf 15034163414) (lf 15034163414)) (node (lf 3227907) (lf 8560262102494514708488) (lf 3227907) (lf 3227907))) (node (node (lf 1269907) (lf 711647911599128592) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 7896071249239915102252) (lf 4094074909) (lf 4094074909)) (node (lf 1892581) (lf 13154607172) (lf 1892581) (lf 1892581)) (node (lf 3424565) (lf 738672805482364950) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10134610055) (lf 3506559) (lf 972867685371478052) (lf 10134610055)) (node (lf 828755251310133384) (lf 1080956280015552540) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5973286981) (lf 963870381587365942) (lf 5973286981) (lf 5973286981)) (node (lf 110016382146554406048989228) (lf 1130511270958104632) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 17043571204107) (lf 11275624520) (lf 8707836081472738623544) (lf 17043571204107)) (node (lf 62126769446957) (lf 8264916051025648255006) (lf 62126769446957) (lf 62126769446957)) (node (lf 16309215443) (lf 137997836484616) (lf 16309215443) (lf 16309215443)) (node (lf 974963) (lf 140753864188020) (lf 974963) (lf 974963))) (node (node (lf 12147990677) (lf 117653516124227) (lf 12147990677) (lf 12147990677)) (node (lf 9076653869361651925142) (lf 1008906383364194358) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056415) (lf 1071941932995690510) (lf 2056415) (lf 2056415)) (node (lf 3244303) (lf 108861046964236) (lf 3244303) (lf 3244303))) (node (node (lf 10551960965571011592206) (lf 6641602564839673528336) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228243487) (lf 8855446056262632734764) (lf 4228243487) (lf 4228243487)) (node (lf 7315726437) (lf 2097179) (lf 7315726437) (lf 7315726437)) (node (lf 3547567) (lf 118758262374436) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3539285) (lf 16375513136) (lf 1204359)) (node (lf 55528894341157) (lf 8264952072126085890064) (lf 55528894341157) (lf 55528894341157)) (node (lf 1153027620231151800) (lf 105564793733166) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9003074085041038983332) (lf 1130534359360454692) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11342585993) (lf 13087408144) (lf 9002839861568947552294) (lf 11342585993)) (node (lf 59926672416781) (lf 7527082315773431414812) (lf 59926672416781) (lf 59926672416781)) (node (lf 7315497029) (lf 963875879145603136) (lf 7315497029) (lf 7315497029)) (node (lf 16175194347) (lf 1071964473856475204) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222791) (lf 810743601377476654) (lf 8781623064364780814404) (lf 11745222791)) (node (lf 31339638579221) (lf 8855256897381701435422) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804250415315) (lf 140754333794312) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986815033) (lf 118756383326216) (lf 7986815033) (lf 7986815033))) (node (node (lf 100615985488019) (lf 14362632278) (lf 100615985488019) (lf 100615985488019)) (node (lf 516157) (lf 1080981569588297814) (lf 516157) (lf 516157)) (node (lf 6510338135) (lf 10403102742) (lf 6510338135) (lf 6510338135)) (node (lf 3490079) (lf 130851414065166) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483200005) (lf 3195235) (lf 134153572876356) (lf 2483200005)) (node (lf 10846928735012479320070) (lf 1008885487811231760) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926090784102505085681668) (lf 8855256909476329340980) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577847527) (lf 1130531060959739942) (lf 16577847527) (lf 16577847527))) (node (node (lf 24740957888517) (lf 963856087936163868) (lf 1044942872669356080) (lf 24740957888517)) (node (lf 1062952877763625100) (lf 10469572636) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062970472097415308) (lf 14362001480) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584194609) (lf 1098987171132375110) (lf 7584194609) (lf 7584194609))) (node (node (lf 79724123619464) (lf 864790095440904244) (lf 9076843038133824847960) (lf 79724123619464)) (node (lf 134702322458773) (lf 10603888670) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777753) (lf 972862741059141644) (lf 1777753) (lf 1777753)) (node (lf 210014103650366) (lf 7305793433487435923464) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 14564139145) (lf 7526974222785304559632) (lf 14564139145) (lf 14564139145)) (node (lf 1466539) (lf 7527082324569524437036) (lf 1466539) (lf 1466539)) (node (lf 1153045214564942040) (lf 1071941933532561430) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3457325) (lf 140747420860436) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617319431) (lf 3252619) (lf 134155988795496) (lf 2617319431)) (node (lf 8486322021408760414342) (lf 711654507863588892) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127008023044231) (lf 1080962874132299828) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108541542568) (lf 138003205521456) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 112711552868493) (lf 107212987498526) (lf 140753058463792) (lf 112711552868493)) (node (lf 1071961176664260774) (lf 864783498035593246) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7584096333) (lf 1130480481410842632) (lf 7584096333) (lf 7584096333)) (node (lf 16577880243) (lf 1130534363923857512) (lf 16577880243) (lf 16577880243))) (node (node (lf 29139004465171) (lf 105558753960000) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730989123407855654) (lf 95668786495534) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 761883) (lf 1130493675953225742) (lf 761883) (lf 761883)) (node (lf 3449251) (lf 8707908112678497615880) (lf 3449251) (lf 3449251))) (node (node (lf 10478164980977407000588) (lf 783718703803252752) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559197) (lf 918828887084433452) (lf 12953559197) (lf 12953559197)) (node (lf 1876131) (lf 14496784472) (lf 1876131) (lf 1876131)) (node (lf 3506487) (lf 7305658333195195957270) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355901063) (lf 783715955024183312) (lf 9002839860469435924516) (lf 13355901063)) (node (lf 1044936279962468488) (lf 6715389547731715719196) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48933166948361) (lf 7896125297933001785398) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507057823949) (lf 1130531062167699512) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 81604190059559036492267526) (lf 878297596391964716) (lf 9076843020541638803512) (lf 81604190059559036492267526)) (node (lf 11216124835161333678096) (lf 7084333437505344225310) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 64327403610181) (lf 1130511267736879112) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986667575) (lf 76974940848136) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 1335368) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 918839888374759488) (lf 1515577) (lf 1515577)) (node (lf 1728667) (lf 1130538755930636302) (lf 1728667) (lf 1728667)) (node (lf 3178773) (lf 135249326424076) (lf 3178773) (lf 3178773))) (node (node (lf 86441664369572064459407374) (lf 7527046280379342618640) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575599) (lf 7527082325669036064814) (lf 12953575599) (lf 12953575599)) (node (lf 7852630117) (lf 1130494776941264932) (lf 7852630117) (lf 7852630117)) (node (lf 3260741) (lf 135250937036836) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335435) (lf 3359067) (lf 108863999754296) (lf 1335435)) (node (lf 10773348927598900822020) (lf 819734301850910736) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 140750441906360) (lf 11677532206) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047274567) (lf 1130538757407031332) (lf 7047274567) (lf 7047274567))) (node (node (lf 9597722763) (lf 92369916755996) (lf 8560172046994641551398) (lf 9597722763)) (node (lf 90673421238059478307651596) (lf 98966515908636) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886871749) (lf 8855401031261475225664) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194287) (lf 1107993270875504708) (lf 16175194287) (lf 16175194287))) (node (node (lf 9346855575561) (lf 95668450951214) (lf 8781695121958818873412) (lf 9346855575561)) (node (lf 64325255864341) (lf 8855301933377975222302) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804250415303) (lf 10403020812) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852466233) (lf 135249057988616) (lf 7852466233) (lf 7852466233))) (node (node (lf 118208171532423) (lf 15033983072) (lf 118208171532423) (lf 118208171532423)) (node (lf 516123) (lf 16107503728) (lf 516123) (lf 516123)) (node (lf 6376054815) (lf 1130494776001740822) (lf 6376054815) (lf 6376054815)) (node (lf 3227941) (lf 972855590743572494) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000343173) (lf 3211625) (lf 127556637229126) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 112159850332176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125358017388738) (lf 864790090139303988) (lf 125358017388738) (lf 125358017388738)) (node (lf 16577781927) (lf 1130534359494672422) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017446539126980612) (lf 10469531676) (lf 140750642249776) (lf 81000834017446539126980612)) (node (lf 61026184060967) (lf 963856087936303132) (lf 61026184060967) (lf 61026184060967)) (node (lf 14966907023) (lf 13690896460) (lf 14966907023) (lf 14966907023)) (node (lf 141303419363561) (lf 140750777180230) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9731948680) (lf 1008905283517022260) (lf 1153055659521900632) (lf 9731948680)) (node (lf 9002839869819446395028) (lf 783720904437121068) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348809) (lf 1062934733606715404) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248813248) (lf 9002893888271801679880) (lf 17248813248) (lf 17248813248))) (node (node (lf 972878684649324680) (lf 756691608480759824) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 2056363) (lf 98967589650476) (lf 2056363) (lf 2056363)) (node (lf 140752589668568) (lf 11007123492) (lf 140752589668568) (lf 140752589668568)) (node (lf 3178801) (lf 9076689878363098628116) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4764852231) (lf 3187075) (lf 135255768875116) (lf 4764852231)) (node (lf 128104447402149) (lf 86871887822876) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259987013) (lf 123157382692916) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960523) (lf 138004547862576) (lf 7449960523) (lf 7449960523))) (node (node (lf 112711552966797) (lf 963857187447791646) (lf 140753998102576) (lf 112711552966797)) (node (lf 8781505959233624260750) (lf 1080956280149770270) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510157841) (lf 1130485978969063432) (lf 6510157841) (lf 6510157841)) (node (lf 7852433461) (lf 1130534364192292972) (lf 7852433461) (lf 7852433461))) (node (node (lf 46732801187861) (lf 12886237248) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107859607) (lf 819754099502661684) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287955020955674) (lf 828747553117241358) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3211529) (lf 1153049057083326472) (lf 3211529) (lf 3211529))) (node (node (lf 103914386137229) (lf 92368640999440) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 918828887621337132) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 15838961772) (lf 1892515) (lf 1892515)) (node (lf 3506491) (lf 1107967979624464406) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1188959098322862084) (lf 79169669586960) (lf 8560172045895129923620) (lf 1188959098322862084)) (node (lf 90068884478223274941366282) (lf 774704903452196892) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7047028745) (lf 12214501430) (lf 7047028745) (lf 7047028745)) (node (lf 1080994218402152652) (lf 1130537659237564472) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9731956875) (lf 864785697394393132) (lf 9003083065844430651448) (lf 9731956875)) (node (lf 3557187603) (lf 95668115193886) (lf 3557187603) (lf 3557187603)) (node (lf 102762974726248130400632900) (lf 1130522262853320712) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 135805995245751) (lf 7969633025762309292040) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 47832447049751) (lf 112163272949836) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543157) (lf 1080969474960392256) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 1130493676355878932) (lf 1810525) (lf 1810525)) (node (lf 3211543) (lf 7305793435686459179020) (lf 3211543) (lf 3211543))) (node (node (lf 999903581552459918) (lf 7084333429808762830864) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819226783) (lf 7084369475098456277038) (lf 12819226783) (lf 12819226783)) (node (lf 7852564517) (lf 1130504672546062372) (lf 7852564517) (lf 7852564517)) (node (lf 3211591) (lf 107763280150566) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p37145 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a42951c6290a1e113a950c843010a1d96414876486e718f4036845886e30dc41d78372a53f00f409a9270a53b181432b520b8406482a948c20525214a6e3d5876f90ae1dba94cc5e70bb64a5e2908458a52b081411d9293a48e0212948c62100c208f21a1c84f0f010cfe1a183a7067d471603c91c4a51f16942de528d988a4a2e1e383c9177d4a268358ff906423ec2943c20b008e08b2375c3e50b36481a372c487098d1a2637585d30dc91a1634485d10d091ede42a87b6a50b1b7c64e5283899a1314053811aa503198c352527f813e038293ec10f004949ee1fd836aa4f317a401252778b9e174435252758ade131a8b8d171059921163f188448e931d2441e421d840600cc14c821ca4e7027c08d5271813e0392385c6cf0dcd1c1e38385db0e1546460e691910af949be214860d088f12a42234259841a18fc12c526d8b1a483a935c3f723a917062b085c0a4d316942dc85c18aca13120fec5ad03f916fe2e085610b7d499e2c7920e8fc321c41d187ef0fc149961ac886b0fab21743ea52638852184422341ff87fe07fa0f3c1cb03cd49861fb86a4a4bf169c2dc525d813e038a855c1d10396038a854d0a92155496e1078283004948ce02c9232a4b30d3411e525787ee105292ac105027d1ff63ae87498e921ff4226513d803217aa880c62d089b108c226443f885210fa879d1010e3a1c6c8795101a2021c8489e52538846019422752518852010c223524f860a0f0a876c7130e2243b2926c3ab077a0ab2925c20d0c7617aa850d0a11e8e019479350a180ae01648505249847a491e8bb875c8a33053c28c84f4a48b1694263524384c218ec0358254a483286c36f8a44a47f020c3cec79d247b21843af47c390ae1f0a91dc64b047648e68bb883c901f20a4407523790be1efa91ac12f1ee948ce211844d01061ff442f875c90cb21944338810a46311fc2328cfaa45f0a0416a4d959cfe0c6c6ca522d80ce131a40ac85d1029485e214921180861112906c5eb0e5a1b542be46d18c161af433f9217094a127c2548681245a1cf490885b30dd61b8436883b3077a4832916c6bd0e7548361ea920d23491b4e36986e0a4570f8c203485b879610223abc75710b510e62108438a4531e6c913c85f0ff948962b4857b095d488e00280bea4430d345b5521f8406087290ec06700da131a90dc62f0ca1485e90b86bd0c161a0433f873b0b6616d490d81cf03a20ecc1de857b095e037437085db0bce17a43528025022e0b5403c84c6a4371af439d85b50b66479430584a324331b84368c72d0da1485e35e860b0cfe1cec2c69210a42b10842f984710871484e3b5879ea4231cec907c5a50b71483619882ac8da31b442be520b863617d401b821ea4130a04052811a81d704bc0948f6281cf039c00680eaa2f70ff48bd5207a40e16c2398c6f30e61481e2059205905e20c43f55203839a07f2900c51323ff47043c9441f84160104309833104ce08c220ec41f074a10723a6c04d08811d2e004874d0e9547f639b90cba2ca20aa855d0cb21561c6486a50a9a3fa42a438b90cea3fb1c8438a90aea3f7181c21f51f9841a0d7c1318256a3ef17d410e51f58a3e11628f9c30d0785425684a8715213142963908717214947c6182836ca3df10a4105804f004935c630684a5088d1de64308778909b217c4264d6f9ae235bc2be51eda3d220fa8f5c615009e110a3fcc8290ff147a6430879ca3cf1b3c38447a58a3e1c223aac7550f4902a60e880a8a3cb16348f1c487095d476611180248f1f47643c751e18d160b6a8efc63f04ad477610682588eb3163c3ac51db82320b6a8ecc8671055475e2f086e2a3ab0a0416d51d3872646920ffc5ad039a04640ff51bf839646fa8e8c20d0c8209628e7c3d708351dae42b876aa37b072c8de51cd8fee1dee427877a9093215c42451cb8d9e1b828e4ccd30cf62fc23e8c58d095d1d6e3ad87d0a38f21843f951c58c82095a40cc8671031470e3c2882c8f6b218c3da481d906220728e0c757103546fe2c891bd87ae079a8ddc7f910521e8a8dcc3d5233d455e2c891568f9f1f3c42e8786a36f063c0e051b58fe6218441f4c0d87ce0fc460651b38cc61a028d8c28105ad46be3188650a35b181437185db0ca146ae2e787048cb7196c38d871d2041196e811871f2091196632c85cf0cb546a6813904d0e42415a8d3c6370e0946961ea8414a3470e4c20a515f871e457a8d0c20f04220f0a8cfc2810565467638987112041466e1d482d6a3331c443879048a32f1f9c3c2c8630f09465611083d90559464e1e48bdca323053c0fe47cd90c61f328c7c42d085e15f28c6c53d09da140a8c5c4ed0a25462606e82290569461e1829182a30b0f2c55b518385020f641e1518187b605bc0f2517f85fa0d628bec38b038145ee0e6818d03f945e63088444a2ef217c3d3517581e23e328b9c871080e1fb63ad87ec906b1d2441a85cca2e31cdc43687bb90aa1eea8b7c149004945b60e681fea2d71f948b4c8670f1d459e437879790621e5a8b2c86710c9458e1d3836ca2c30e348afc3d3082945761ec82aea2b7102c8acc86510ce1f928abc1cb01be1d661ee81e6881f0f8c1e581c705c2102c05887eb03b610363ac878a83cb072c0f24397881e0e5c2065155838e16141e581d8a2a707242cd83e503e1454633383bd0af9) (ReplayFast.packedGroup 6 0x4c4e0d69312a67715ac2b984c6a65b1234012531386ee01a49898863262b3fbc2318feca62709c44339082a5fb4aa432c52ab81820092954c73908394a8e2d3916ca537163c0f1508581f24a6c11d5083a10a420c2329086a52b440431682bd247720143d7823aa3ef1afc32c51a9a41e16949a251518c76095283dd07b2106116c83e507b88de118c83d50ed8b4a1b92852c5ad22d942563018650a10b11ec231908490cf190422c48638c661162430d20f0b4a4cea42fc0572529215e310923a90ab17bc98a484f8c6e4cb2368c6630da120ee852909490731cbc8a8465b8cb646a2418c053264120be35593129053015c960482788524aaa412c0652545208603292fc903f1c3c876480d840647da398c59d0e6107660e381d883db07240f641f3839207ca10dc203043508661018218843f080c10f41db838e076a0eec1c703b907560e381d483af071c0eb4435884210d221bc421086d10f6210843c83ef07240fb41f1839207c20f7c1c903dd08fe102823e846f081411b444f8846113a11dc205047508e6102823888a3108c22847ef88ea4aa23ccc7ef0f311e363f7878c8fb720c43ed47e3906220ba3b3c7e30ecd121641484848ea720a43a948039052200a3b9c8290ee51dd642a87748f93218c3e447b190c61ec23eec8670fb91f4e43387d28ea3213c3a8427f90ae09fa403c85710190c0e43083028ed321843b4474790be1d1a2e6c83b0b991f7e41c85cc8abf209c2af47dd903e157a3edc8250abd1f26410855e890b201c24243a38fbe0e8a3e3c7dd07451ec63ed83a286071f1c18147518f920c0a13fc7b104fd00263a880088e9f1d3c00447478e8e00223a9c75300114abe30592aea69b1784340436780be0d9a9a5c58f24bd4a6603b9298a58b0194962437388560dca921c20d248508762fd821c8a3310bc28c510180ca44023a6c4290e9946961fb91a49ae310a46b851fb885247ea3acc1cb0eb1054e0e781528db71cb436d4255841a0952129c20d04a507860e581e083c7072c0f141e9839607a2119c20b046508c61058230845f082c1174251841a0942220c4290881199e397866688b310ac22c431184220c4227ac42f09e908b6105822c83f707340fd4201839a08020fcc1cd03f1110e214844286d301d41b448478c7a211a8fcc07523f1474603c91d0a3d710a48f55349876e0ec41b65347830a00922e2c5c50d290cae13091c4856f0cac1e142b185620ea415b53458aca132a9a1c6110a654d0634f86c28f0305540de47718f0203e44278770a55300e4954533f8856147c1b9533d8ac24cee2b284c6865b1834196518787f6461a3c5c78b074620c43ef533980d6098496747af8fc61eba1adc35b07854cde24384b2a477081415f86af2475484691c864aa3bf187c9084369841a0da48ef5335a566192a999c5730a694cc624384c4a59f0834967481390c6204a954c4210be64aa242ec42310b9479e31f836123cd4cbe0a6857ca65b4ad4381532b840a0b2411d443b884210ea11ec2050479111e1028621088d1ff630f87fca653047c04153278c16472a992c61f0899471610691c4a64700ac04252b18222009242ec509089d208e10292b0903714442af881b10ba208a8e2c35f23894c8631092c0a63f028c2be531d8be6186c357864aa63704ac04152d38d9e184496952cf8c7e4b3a98cc6630cfd21163b388450c954c5e4228766a62b1ad432552dda48e01fa293c52725b94a5e03b9296897f12fc2be4847885601dc2948458800f001c07c44cd90c2211a264c4c90ada13323b6c85f0ed94c4e14b85f9093a4baa988c7a705e94c3e3168065040a0afc32e823b261b1a54429c7af0fc6214a985c607258d1116214804908894c2604d80f8a60f0a5c24e80be8fb3219c3ec83a28ec71e044278762a5bf18cc96f52c1840a4b02982c6cf0e054c0e30186630d761a0a980c31f09fa059297fc5c30899112e3b387e3100a108c22552fd86964b1295fc065257e4b1297dc20d238918a60328628a57f4afc3d752f98852111297bc44d246f03e43b788008f4f48dc3d352f587520b52979c3f506d60e9c20a52f18c6a099496b52ef807213e40a2843b03061fc43bec85f0ef9111e1a5823c865b10a42234327865a0c9c1e146298c524aec04452ed890e132a044c20501114bae32e866ea5d3141438341fd83fa49ca973c14503054a5e319842b252d4b962ee85df00494a8e211835525464b1495dd2bb10054b8e2158603088f012422352e1894e12842be52df8c0e194296ec5250af947d6215863123e90d9e312844c86cb0d941b383c2a5b7170c919483790c220dc2e64257841a095a96cc63325af181c32b52d5800603e2969c3330dcd4b4600e80e8a4b3081402b80898c564962043c08700020222967c36104ad4b1e21492c6a59b18b491952cb821604fa91ec4c1027d1fce91e87f2a593077c0ba52c7809a1112962c2050c5a08f28fcc63523f14b0e214860708894926102834b2492021a960c2bd04754afe3f18805220118a621186290a0e113a95ed1c70ffd484690887aea57720a43d652b98ada12b295bc637234e4ad62f086a4a567489c41e52b1857e08ea957c681255b178437052118fc62014226453388564842298c5310ad614ca955c6cf0c2217aa954c4f908754a9e3089216a2f310a48bc52a586aa)) (q (ReplayFast.packedGroup 6 0x1884029875f0eba47a48bb880d043e20c49ad823d05fa0f3416182c70fb21ecc14f53cf805611dc9e75443808e08baa20c31b043150fe2ff832100fe1e7410f541180965042a1ec25f04614b2602292c8a87709548c38256a873012c30983370461129e253943780921102a1ac5f527e150ce1fa915ea8631f9c204542f8c3e11b4016942d8bea2112a15c02f010950a62fa861b0d5e4f5c9f853298052014c99454278a42219aa12c0290c3604b43568845908a020aa11c615009e4be2a10c51b0a2a15f23d0c7a1043d507e2488438a66b186c99a541d8c024f3aa0dc6010872487c248828b24e150660269178a82f0a4c17a54158bfe4fc29e1c25f278512fe25d84be9047189c411541389ce201c3b0541184d218241978230a8130c74a04540f8c0a1942a06c4912817180421c54098bfe087aa03c31b16c54d963009364a80b1894014812d2465500e182836e8f431e840b24b6b86962daaa00c62700ae049c16493ff81064ff6923823aa7f718d432b53f98c8209529fbc6b908ca192a9fac80709cd4fce24c8b82a57b124422692bd087146d621c91b50c954fc60198293243d4fbe01c831b043d4fb62828450a7d701841a5823ca7d3184c11853e7860a0fec1b753e58ac214ba9f1c3d9233d4f8630493df8c66195a9eec18902a54f6e135804100d64f0a9ecc3f722c14f5e8f4883f0c954f563038532a7a700ec30093cf06361fec3aa821ea7a301943168822a79f13e421d53cda6261e6a9e5d3510c954f1623a93c4a7931a9c328507d8c5e41f29e3c04105614f16300921f237610ea9e1c6350c124f0612b82550462461c11753bf8c2a08c29dec3d5082a4eee1d882b2a773185411753b7808611029dac5a925d94ece0368098a76316b490147a18ef61e829d7c04301314eb60b783db0b2207929d5c03b0bea192c41f91c723d210e490f849105164a7a91cc62124714ea62d78742896f015c99144b18962159425b53a78c5a019415f923aa6b300e49ac53a58c82042c12a53a38cf61b0a9d0d1e3090e15842624c1d8c3e11942268801244e201c41e8c1ca73f0b4431d91dca73b0b448a8535fa6be41e29cdc3fd06dd4e6627986d702a52176031885ca72f0e2420a5395892219fa9c9c3f5082d4e4601a849925fd4e3e2d887c910594bfe273880b1012471c91392fea46f017c1b382c1246d4e361828338a71718fc12a538985b60edc143802502a64e1e2b5857309954e160a98024a70715c42bd84c6a7030b0434a537f8bb219fa9b0d07909324d829bed35126a94de61fc841aa14b0fe485253638c5e4d8a9bbc49724294dd690a93619faa139a9acc4f9086d111e0308446a4734c8435c9238a66b11343569334a6a320f4989d227220142162c684ac995b13f46565079806a4c4a7f8c5fd08753f9611e92bb089d3f468bb823c983b139c325849118391dbe3b780f89f9f010c7e6c607088532ce2b685bc98930af48424b278b9e485a51bc6310cad21867c4886120f23f4451b803d18923f345938097011632cc9ac4b27836e3f4c7f68b271fd242347f24b27964e3fb27e6c03d1fda017c7f88fe70c3e04a435c844d1002489c403883d09ce4d543258491183a3faa7e1c3d703c932ce31a825520e61322593c05f164e3f32430c8611f1130762f6844290c331247e8907910c2025c7e18fed26fa3fba593d2951f9d2186264886126ce4de459380f126ee3074659869f09c632d29a7c3fd03f12c9e9bb8b26a11b0d2c95f507980da0dcc4319079036e4d447f450878996121c841c0a301c541fe1838152a0f301b4431837320f141ce34f86589fa33f44839507d8d7e19427e9c26500d602627e8cfd31fa228dc01e84410dca16942a7507b8616054a7e9cfd1146e00f496190829fa328dc01e908c946f3d9c9ba8a37269e31240db90731fa23fac24c934f267a478c09e8a309fa301b41b9886310ce0dc47e88fe91fa63f92839d0731fda116c7f5507380da218c7f584711fe11dbe3b7874e946f28dc7c44fa58ada16e251bca3726ea41ec9bf4a37a6ea3e949a7907b027a28da7eac8070fe93e969ba8c4900da0dcc4338fa49fa70d2c5b58097143d3f467e98fd10e2e3f527d2cfa5036241ca7d2cfc31fde016c7f88fa51fd63d9c7f287ef028a00c4210809d040a4d8283dd07b00da218c83f907d08e2421a9bfd34f26de312409e9378a6fb14245c3537b8b4e07ea9bcca3526ef3fb47f785091f854dd69b88043267a4be422093738c1a4cda9b8c043211b01b4846536f80da218a9b6c04325854dae24480a8a6d33814703857ca6cf16b40fd5365893210e297fd2ff08714d8e30186bb0ca94d863a387f0a69f3e240918f66946f28d44308a37146614e47f75073a69e41ca9afd1b526a948e691c9354a0ff11ec237907ea6bb4d542f98039107e471c21d532180ba4c829adc62104754d562f9864aa62b18e422c508d88b2173c97c4c49989206ac7f450799fe23fbc38a8ff6a0eb1ae4358908ca0e741cc83c871520e94c4e24c9214989301a498981ad034a4d3c43184c9262a18bc62486550d7e3fe2624cfa51fde0ddc30386051fd60cfc7fa84f9063e3122989c06926264d54132886326b33e247f68fe51fce4d5e02f9294a47748ec8805355835a4d3a9a9c60d08854d467f887171fed422e35c86b721154d3e7f787211fe1) (q (ReplayFast.packedGroup 6 0x10ac263558d839e0744ac65591aaf60eac1de82b30af615a42599590ab27126c4855591839e0744ac882972b2556460e781d12b22348414a9593921655f421480250bae110aac8c4c11a66073c0e8820b23de0094697957d2b1f116c4b5558d845e082c2ea8024ab0f0f94204490b839e0744484890b004955ee0e781d12af60094ac38e930bae5622ac5c57b0ad212caac4c57b0ad212cc221558787560ef4159820b1c2234fc149857b0ad210c425a8499121155ee1d583bd056655fc69f857b0ad210a425a8e932b0e55ec70855879c7210ac757862d08523a4c01a85d5045e561c768826b1a0a04ac2309232ab0f38e42158eaf00ca18b42148e9308be17ccac388030899561e316884327ed560e8e38ff0aaff15ec0e7856903a2083401284290856175425a957f1a7e3a4c75780352b063844117825d04be3414768812b08f2561630f9232ab0710a4749957b8526126448548eb88523a4c3008293006a10ac75788eb04ca3414230957a920f10ac75784291d26117c483557f8ad215ec21484b52afe55e2ac0d3d7101955fe2b4857b085212d414a890b2afb126c24b8d2eaaf70164a2655798baa10ac2149579052e126c48555799a5e34cc69085f9045e097412f8cd51a7600bc23c80590d6a187c950864aaaef350c69f85ef07560ef41598d29039e0ecc0e88d2505ae0afc47b82951a42082c8f780251a5e10ac699806508be215a47bc1cf03a223dc47a8024aaeb0a546905573817a076aab8c2412adf0e2c13b46778a8e290a338c6710cee17aaab6c20f041a0b52ab5c199033e0092ab4c599038e16143e45567850e0b6aab2c429085a12b2ab1c59929b6432c2d8556187fa16ac0d09202aabf176c2e786e6aabb0ff40c681f8aab716ac0c781faaab316ac0c79202aaaf0ff40ce81f8aaab1614aa455538b0a55248e1d1c30b61554606d81e8aa9f15cc2b6852eaa9b07cc3c7c78f0b61552e8b2916907e654440f9868b01da133a999c5a92666133aaa4c3d10162076aaa3c45b08e63ccaaa2c6bd05ad550e12082d8aa83173c2ec86870d850236046813eaa7f491c11e550587e65412a9ec7e7080d54ee2b0856529ed54d61e482e12a6954e604b81408abb090c13744938716091c13742dd8aba124c28042d985ba0ec416c550d87b65432a9bc10b0d3e0b6aa9ac27d053d21962cf83f309da161c36f8864aa6709041b84c3186fe0df4618549d84824d269a482d6a4cf153493354798e6a51e41bf949ca9e71bcca7955318b1e4602a97c40722b21cd2a96c0d503c554ae39c85beaa530fdc16b55278c7e094aa92c1672a4713c40a9552187ee468aa8fc4550dc9547601f809888330f4c1c78418aa3701c4128551985ca09f433580bd053d545e97d84c8aa2b211c433836caa271a3ca88c3f30b421cdaa87c48d015154360b781e0aa170fdc8af51d7a3ae1a0a95ac5db2569542637a82fd0fc21cd2a25c6d72895541e39394790e6954168b381f6a3c303b48f047bd8f2e1ef2a81c58f251d540629b81c2a9ff03548df54fd8a8e140aa7dc27d05ca0a7aa7cc48709590c8e1d0828d064553de34f810b099553d604b8391038553ce276853d0a2553c62d185bca98b1234a6254ef849649ea89fc689227d53b633c86730bd553ae0488140a95b1674a5654e98de6539e1f38734a72f0fd49cb54e58502538e08582d4a9c30e1c20a54df84420c1c19c54dda2ca536e2cc946ca9b30f7406981e102ce05b4045809724b6529aa6bc4ed10cb14f4379850310ca1cd2a6ac0770381534e2c685b8a98f033ca6354d1a73a0dc2a67c305299b088419c54cb8c6a1942a64c68f0e6d531e0618024a98b03fc05454c3860a0cf2a60c73d0b7d52fe24984fe902f183497c475b8eb6205aa5ec6ed02ee0dc2a5dc5a128d952e606b81408eb3163c3ac81e5008a031c0b38024a96f08d41ab47938faa1e4aa5ac63b04a552ce2c781e48e4b1bd439a94790e4951861ee9460a9631a7c16b54af8f1a205aa56c6f30e6951862c79460a957151c55a54a781a6078415982ad02da529aa54c2ad294f183c11854a58726023c0e054a382de0cf2a50c2210675527e1ea9474a93b1b7c393549b8dea31baa4cc6df1961525e2b1920ea92b3e94259549382aa0cfaa48c54d241d523e2a6948d88aa064c298548b85760d5aa43c58f290d522633d80d705650cce1998688a90f1ce494754858b4e45ea57cc3f107e62be2a33c3ff28cd520e1f987352903459c0f9547f868251f61db82aea8f71c9ca3cc75710d551de3ed886ea8eb0fdc20d547387ee0b6aa38c58f1f8551be37e8734a8db0fb437a8734a8d70f342c380bd28d3057c0ee5467820e4a8aa32c3930839518e40e886ea8c3034c0f3545f8c161b8c2f0867ea8bb05dc376836e9faf090416a4f258b1e079a3cac3f5071210623bac7750f293c1e7eb8f2500ca018c7834f259fae3c940308f0a9faf015402b80591fad516e30093f0a8b31824a2bc041045d51560ca936ea8a7014c092807ea8a34fbc3ce8086a2df01bc8b7544f8c5a08eaa26d3f1025648faa25c14b06215126038939ea88f00b4095923f28691f1e0968086859b188402b935b047a0bf41f482cd0f761f1aa22c6210bea1ae43254ff189fa3fc27f2c505068a3f929cec07127391ece02292c902ea468495542c782f21d2a161c5f5005a) (ReplayFast.packedGroup 6 0x1642274d4d8f8e35326e5c02f0fde372c3e38d1b034e021402a8d1ca60f182c99393191dcd4b96331924aa52b3aec9938eb6a4f317cc2fa8e4d009e37e276ec1cf03a2179c93c4ed1839e074497245d98bb21a1a757c6031d271aec3284b5f869a2d7a72ec1cf07660ee40e681a3035e0db271cc60727f534fe3ce807e896b12d46e348a3825e12644fb44b5896a377a365c05500fd133604e8121017d12d61d583bd0566228c2668d3f19c21b2c0218dcf0ad215ec02184b5052e1274475cb49012623aa365c02719aa010c020803f1a5e55d46908e391a7618bc365809525391b2e68d8d211a5e0eac1dc86ca9c7320343d187f926ed34fe69f8d1e908b016435a85ef08da187c4224e1188fe13047554d3f8af615a4259812b052e01f41d583bd0566126c0a089f692171fcc041484b90961fe421c48eb825e27da365cd47068213f41908bb8899b0ef436582b91146009c1d582b311d613344858925052a17ec90f879f109234fc68480431d2d34fe49285fb052a1974355866f1c22010cabe490b87560ef415982b9099a15ec2b48431096a242c69f8e11825e335269fc0411b7d242e2fc8027052a487c3cf88491216350c684849d012a2d22485c5f9086219743558d3e899b009c48586ab099a335402180411a5e55d469085f905ea487c676d1e90f811336355829705ea1f0426691e9105e0874492c925009e010c672492599ea0104700490b8af615a46a18d09052e010c25a8e97093a2d2404989f691d71b2c15c88a3004e242caba88eb0bf6487c3cf87c302621adc17a490b877a0ecc36582d711460eac159857b039e15a40e891ef096a04c40e881cf23de0ae4013890b1c221aac6768925052e0bd43e2876500fd33b635581d1039e47bc041875f0ec2471c3e18cec9c23350c74b8297093a2d24113824104b62edc5e1837b1cf1242e0e881cf23de001448580870ebe1d848e387690f8638446a193071d2d38463558ced85ea0a5c69785f92afa10e2485c005124a242c5d0c4731d2d24962398d2e92171aac14b82f50f821da4abe80be91d7009caba8d211c2a04ac35582f50f821f143b4876500fe001424d80be8d9723ac3658dbe91f74c5c04146cb8d9623ac6f1865d2aea1aac2fd821d0f3e212424d866e9073166caa646cb924a0eac1de82b3114623ac6f186ab2aea15a42b8857b0aee20e40138d2119aa17ec90f879b22ee242c3658d25106b015c41146cb8cba1aac69085fb004e487c3cf88490cde47a441f879b0efa33b469d863504c655f46968d210406004400983ab077201343038d1b067217ac18d86cb11f62e84349883499db186c325847908da12046978d331a6e0134a13886723a2346c68e8505068a0154973490b87560ef4159890b169e33b469249259a3e15a42bd88a3008612d41d583bd056623ac6f186ab0cba55d449285fb043a1e7c4248d3faafa19ba682c2c102420bd2492c04303a20734700849d174e2d24160809302363552475c8eb1bc5241e31a825491d715a42bd81d1039e47bc25a88a30082009c1d583bd056619743558907124a34bc66a85f911d6349412a86410c6a34cc69d846100b24cd2492c6ab052e249424e85f9105e2e9c5f0884b057e1fe421c8ced08e633a2676c2550c6a1b0a492c29719ea242c71482550c8218d47438e8f00b211b42f7942492170afc59f49078d56012c02081d1039e47bc0138227120e0a5c4858cf50256249471487a7857e189c02b82f50f4e08ea492c1d1039e47bc12f8e8f0c3611fc42a8921a62e1f1a485c297039612742fc882f174e29f45db884b057e1fe421c843d02be360466d825f08f2363a483c6ab0cba01040e881cf23de009c6978cd511d6349412f8d3b08f2186c42a883f238e4dda475c2bf0c4e015c986823a91470eac1de82b30af6073c1d9856903a24a54475820b042647bcac68ced004a12d4215890711460a5cabc8d431a5e34cc692957705ae0afc69d826b19aa118449048a3885615a42bd84b5077a072c1d98d3f1dba3a4c757890b05ae38e415f8925017a228a485c625006a097412f8d051da204ac230805901061abc98b9354920f377c1d583bd056615a42bd81d1039e23ac8f784b51216082c0128ced04264a541d9957905ae564cabd48eba52a0eac1de82b3039e0ecc0e88e5d2b1655d448588eb05ae083401284292afa10a469f84991d2523aeaba890b039e074447b957b2b263b7470882bf1c720834012890711d63b42abdc8f7039e074469f8d43057e34941068025085255f2abad57b2aea34faabdc293052e38426b7cd6f05820af471e4d6f8af615c42b485771ab20afc6b74e5d87560ef4159857b0ad23974abd8d28a52b0eac1de82b30af615a494a8e5d1a5233b4abdc4b31bf20a64ac94ced9a5239741d583bd056615ec0e7856903a2082c8f7958d004a12d4726842b093a39444b5845f08c239641358ceca52b0eac1de82b30af6073c1d9856903a255fcabd959105aa562410591ef2b1a009425a842b2b2e349468c8d2f1a66017494a845f08c234ec1358cd4ab2f0a5cacd88f6ab130ecc1d583bd056655fcac882d52af615ec0e7856903a2565c14b958911ee009421484b52b37242c24e95999c520af46b155979a4a346469082bd052a23daac4d57b052e0eac1de82b32af6175c2bd85690966242cac4957cab2b)))) (q (q (ReplayFast.packedGroup 6 0x180c32086b1124a0a4c7108ba58d821942492c60313f61b0432b83ab07660ee413182410672105c4f889ef13e60de4741490583a2073c215820d004a01348f7843119aa342449286b105264b6466d83ab0772098c678833906362ef4426c6c11a2917166e383bd039e0ecc0e89295120a3354674812f174a306416b8d09057e189c3588cdd23de3394019829305ea1f043df91e9109a171490f4cdd99d233542bd83b30ad20ee42578cf508de126467e91f5252e34441ba8cdd06aa300a60cd2950c6610aca09959324492e9694a8633085615ec0e7856903a22e9460c91ef095e504a60cc4b5252a2e9435d86630c0615ec1de83ab0ad20ab4abe84af0d052e964828ce919aa371c1de81cf07560ecc0e882d71a120afc60c91ef055a33941498ba4983333542bd8569095e33d424c8c18920b371c0989295096a180c215857b077a073c1d5856903a2241469280571a9a4bdc257957b01061d748bb88232afe350a97bcd4d120a349402b8dc70262073c0e891ef2b264bdc6a18fd18106491c4114d4d920a34946e38131039e07442398d2f23de564c97b92dd1a8524166e38131252a18cc21581cf03a200a4482959123de35346fa847d052638c498592971b02367402a86cb287e1d7c72091e9043236de18986889a9b371c098890508564a5431995912b2600a402b8d4d08fa3b248fa929700fe3b9c6db875d0c560d547e85593a52a55f425a4d4d877a07442bd8571076607343458d4cab2315ec1de8571076615a40e881cd095e504c6a6c2d71a9a132aa0bce010d62505aac5c4731c514b7602b92dd1045504e25a8603077a073c1d581d10cc61aec3418655055a088c1058024920b371c0989295096a180c215857b077a073c1d5856903a2241425794132aff198c35d8683055a082c012822326c5504e01486330856073c0e8957f04160094025941300ae020c3af875d0ec2471c8bb880710463a5c6c884991fe23b8ca0786a709cd504e71e8e290d621264a098086aaff00a4abf8e291bea5626a2d91bb26c955fe014805701061d7c3ae91e922ee208c70a945b1d2d24166e38131252a18cc21584b5077a073c1d581d123de0ab4abe890500ae55fa482c1d1039e47bc30189052aff38f46fa86b105262f6c3608e48920b00a40418761100e1d748bb875f23d207440e791ef039608144118e1505260864482890314f600940268d910ca2055c353874b015e139aabec6bb25bd4a563238dc7077a073c1d581d11a76340471a812b2afa3b5494a8e8f23de0ab470682730526372c4ea5295aafa3b5402b812b0052126423980830ebe1d748e391770872170c4149294aafb015c0958029039e074435882bf10461eac3d687c30eca0bd4041829308e638348f78e8e9cfb349471e8e2d1cfa3562abdc029005e34baabcc3ab07661052abbc57b0ae2133a4ffc9ff2aea27cc1728a2caaeb0b8417489fa93ff27b450482ef13fd4c1e3129232a427484c05f52f7805a00a46905295898235a2682c09d25ed33e616a86a499b333e422f8cf48c8f12d468286471b8e073c0e891d70c1a47bc94a8cd519ca0a4c019943508ca1e7c67c876b098233642668491087d4a5623f86469a0b191c0e781d11a0a47bc8ebc47f08e233d2682c6471b8e07440e6847f19aa342467286af052650d4097879f0f86341417a8cd9057235360a0811a924302f44f648fb9d924c7474546479b8e338432384b50262248469b86b911f524866e38ce1252a4c1c2bd856903a2073c94a91ef095e12d43078d4d2632371c6708131252a1ae40e881cf041610ac012857b0ad247bc2578d4d096a4d8474b89210c36192c2f88e9b23ae05044f451d78c1e089c11191d6a52b371c67092951b7d511e1688df4a85f0d7c13c539f9d0e48dc7005307805204c40e781d123de4c1cac28e86a60f41e43fd87670f8d353625a8dc70c8e33846a692951b7e12d46e38ce10c8e353498386a70262073c0e891ef26c23a5c30d89210c9617c49cf8e9aa84b1784343539f896a07440e791ef264e3a7c38b8e6d06621a22983d295039e074435e87c70ebe471c71091ef20f23a8a94ad4350f461d943e34d4d82621a9c69b88fb91f64a5469085f51a1a1d94421864b0c3618746a18d4d0a3e4c5294ac8fb0856073c0e8820b0c1e47bc0128d2f004e012c68d8d0d0ebe1d948e388431fe24c749aa8d471a86187431086631a963494367924a91f7073c0e88d33252a187c02c91ef1a5e00bc47d9354a52b3484699923780b250ba8f3c08300b2374a779c57b0ae21312777c06510ad39f604e8121246d372e260813a8feb147c8f346479b8e12d41de81cf0756074432387f519aa33d430691ef055a3394a148d090cc6345435e86808feb371c25a81cf03a21c8438d87150fea47bc6a693271a8e39f470c94472852015c0298ee31c8235cc1b0939e9a9b352c70e9447285201640298ee71d7613046ba4d0d8262021a3face9b264e3a7a323c4b50e361c543238d0d264e3442323c4b51b8e1c847778dcb238e20fc32386778d724d52323cdc7096a1c847778dcb238e20fc98e87f5100e1c5438d861f0c8e371c25a9425252a35342608131027619dc2754d4d8d7a3532777c7150e361d7c3b291c710864c74a1293070d7a3bcc9938eeea60f00bc2f9843909224c1c83c8d46a84b3b9c9938ee2a66b) (q (ReplayFast.packedGroup 6 0x1314097825d041a4df42bd81cf039615c40e881cd0856009404992950996046c15c91c5114611c469b4d1183ea1334106857b039e15c40e88d11008235e2688cdc703ea133447b8d150af615a4106937d095e0ef41d583b3055a41d4013803f1de64fe415c82db1a2204bc8e2810b114547167478e011d2e505c67694349a2334ec69784711a2141d62bd81cf0ae207446bcc0251a9b10ac2624d1585163454020958c9a2b08349be87731a2a11c469d8d378526383268ac20d26fa1dcc0e781d10c8e35e42158025004e00fc688812f05261264706907526e934460e58d211a76350c68d86010d72186c9ae931d107e47a410f815f14d123de0fa84cd096a180c13293fa8ee735346974005893200123b4c6c10ca513360fa8dc7077a0eac1d981d1039a34dc15684cd1a221da416b811b023a1dcc8f78d1e8ee74f2447b4769899a12d46e381f51a6e0eac1de82ad1a2a1da43b94d798af615c42b485771a660a4c9b44d11899a34541d583bd1a6e0ab40fa8dc7096a34443b489231b8d34463b989239b860afc6f147738af615c42b48577098234cc9b48eab052650d435c87a30ff241e47438ebf26fa1af448744cd87560ef469b82ad03ea371c25a83b305aa47143b98d6f124634440198293243650d43cf87a30ed61fe426690792b31133630680430886124426680431da24a0435e8d78a43735a415e8e349a2337d415e8d54924715ec2b893030d76489496f84c68ee7371c8e2812f07660ef416a8d15075634dc15684b50af6072c2b88d1111ea228414980bd015a38146fa8d551246017491284cb01f21dcc3d6957d1bea4c847064d119b8e471409783b3077a0b5468a83ab1a6e0ab40fa84b50af6073c2b481d126fa12bc90d8d11004a4e449e482931c0211c470653c993da024c59f53918af615c497b537d839e074421480430049486e6e391c5025e0ecc1de82d51a2a0eac69b82ad03ea15ec0e781cb0ad207442578d112436009297bd3030995486e94a809316ad47161de8d15075634dc15681f51b8e12d42bd81cf0ae215a40e88d331a4a346421584cb2436009402184af1a5e471498192391a75486e1d983bd05aa371c6928d1902520af409e8876a38b15ec2b484af1a5e4c0c2388d3a9a2b345422483ab077a34dc15681f51b8e12d42bd8569238a3bcc3b49251095e486c23292db88b63a3a90dc12f0396486c94a809327e6373a94aca31136a02f44fa521b839e074490d8024a4a3010c40b521b920647be1498dbea38b11242bd85711a4a34848e28d3b0e9613128e2c4651d074d44a224d8f8c1a494268ac3ab077a34dc1568dc7096a15ec2b484290baa178c25786830d4e34546978d2508b618b49d38d4326064df469d4d1587560ef469b82ad096a15ec2b48429095e34526a6c2931c0134562f185d50d0610a4224857b0ae2131435e8d151d4534de0e881cf23de15ec2b484af041607d402080251a22347c0e881cf0416010401291ef1b9e345624c958e9a2310ac6e94d09841601040124cfd877a0ecc0e881cd0236130416b464788923bca21bc31d168107d60fa857b0ae213140fa8dc70c8e10dc3b4c74b096902fe9668e28800b116c01a84e72722202c0028769017d33d61c8826e99d3180c33186bb0d011d2e301874a99cb020c3af91c725b610e266ece971ac64e747144cd58c6a194a4b2c6b109cd1d2e35d921a886f15ec0e781cb0ad2074469d8d011d5600a409884670846016466e8cd50526383410591ef095e3a3c559896512d602b4012804b1b1e10dc3af8080886f471c3a58159086d335669d8d011d5604c466e805908ce00a42bd81cf039615a40e88cd51c1a082c8f784af1d1e2acc5eb896b004a012c1148d8f188e057c04087f3086d335602c84670052335266ec05908ce00a40e781d109323a3c8f78e0d19ab4b6ca2641f58c8e07d46ed45c588e656220fac5c5096a0ef41d5860303ea198c35d936304be0ab434192df24492e961319362909b098c9ef41f5896a180c2e28641174a07d44268d1508e63a8a492c47d08e63a2a482c2ad0d0921362bd856903ea12bc6e384b5120a33546848cf50d6212644268ca8920b15c42bd84cb0b8a371c098890504be33f2482cdc703ea347c686875f23d2373ca2d8dbe851b1684a4141f5896a180c0e881cf0856171410680251b8e15ec1de83ab0ae247bc02682ad10ce132c4828131124a339467481f5108e06fa0faccfd07560ee419c88670ae215dc297817719ba073407681c50396042c12089cb136a27d45088a1f079e0bf41f985a1051a07d267ed3f919e3042c4ef4ce98ae215dc13191c5146e14ba672c1d1039e10ac1068025009a47bc3208ce504c6195a672c1cd01da19040e283ab03960ee419c8c1923ba042c4e589b513ea284450f83cf05fa0fcc2d081f3051b1e443d8828d051e3482492cdc7096a17141d583bd03a2073c8f782ad120a04c4433850508560834012804d004e19044928d211a3611f469b91f5252e352c68e8055028a1b2ca1f875d1a8e1df494e818304c60d3c69649258ae215ec49284ca99bb06548e8492590ce07440e7842b041a0094026892523a24fe41318c1919b706540df4c1987660ee48fa929706dd24960e881cf08560834012804d23de180c320810b1832385414993c9124930660e881cf08560834012804d23de) (ReplayFast.packedGroup 6 0x1b9e37381311a761d7c8f34d3b8262377c2bd81cb0ae215a42bb81d1238e47a469d8dcf242a1244074828b05522034ac293689a7749bc6ef48258952110a373cddf0cc6002c02480471a761b9c24880d1104a471c6ba8e871c0204c46a3c6b9246d34ee023800b0516033c41291e9101a36fa412c8250ffe4c946e9482583a2073402c805700a638b46b282d102351b9e02380450092072c073811d0dce1d7c04346e79bbe47a43738d89273e380435385f5043e1a0c190860b1d351b9e8f491c71bbe17ccac28d8d1c0a3fc410f8eb70626182c04386e70d061d9436786a710863aec30e93548eab377c0e581d11ca2016430f8755104a020c3af8765238e47a44218d291a6e03a493c864b0d4e1a1269bc491095248547264d299bbe0a2c154880d1bf120960e581d110491d5602c8ddf0396074408e8755004e00bc07184a91c991d5608e8ddf0396074469480e301c21244254828b0552393490a8df90ff61d544064d29823a187c0e580471bf234a40248e4d24f2187c95e4d2981ce0a2c40692290899209e14580e89003072c0e88d6310023552412c027005e00b47268df9100312a415480e881ef07d407b882700e2200469b88251a4a38b4a028e3c904b07d44138071100203dc69b8d3b00de014462486211a9655ec014802b1a5234cc68e88251a86346c77792490be234b49698d469a9718840fa80511892020c3ae917726b6352c15f92331ca1352e3108c4924663aca69dc1f500a2312472c8d3b1c6a3b540148fd0900307d4413807101ee312470888011d5634ec71a8029259920064138e11189220043d68d1f8eca021a400c8271b6238446ef866303ea01446248d1f0c3e48cc226957b005220043068d29100e1ae49ca84e69a3f03dc4138db11c22347c6ef81f500de01c47168dab254a3aec31b8d731d7d347e0fa807100a20ae40818d4b1d5638b468f935a9a9707d40288c491a9634ec71a80290c5a4ffa6a5c1f500a2312468f935b1c461ae451c4d1f83ea014462487ad0eca347c04148259a7634746928d4b08da20926d8cdb11a3f00a468f4db1989207d407b882700e2377c35e8ebf1b62119c9668e349b63187c2368c49246535d62f984389ae7198c35e86a49a6f119c23f8eaa86cf35541b38e14904f4e0c07bcc4903ea01f46ef83bd076601e403982d501ee4934139813b104e34bc4eb8d3713aa0b944f44d699c6a38f498e8e2881ef07d403c807300ee01440058c49104e35cc07b847f1ad103de03e8ddf01ee205c8eb40f79a7636c471a921b0052027407b875d0d9535ce039807700f201446b98d3b1b6235a471a921b272135ce039857b0ae2132c00c8ddf0cc6183c00d86390bd601cc03b807900a21ae47328d591a9e3464310802901061d743b2917710864a943258d750be21b3c6b94e6580f239943ae91772642370a732d3291a3d209e1d981f500e60ef403c82d500ee00646ef8e231ab639646948da10c4200a423f9401265239843af875d0eca198c31c91c722ee210c83c92a51c9a39a44138e650be2192c35386a49cfb39f4711545b8b721ceaa09c04728251da63018768800f001c0c154539d561184747542d8c1a10faa0bc1950379504e30782a9045d4fee09a81f4a5b74b6c75553f9801600f40fa4773839e07443b953f380ce4e0a9ebc57b0ae248729e4c7f326451e862ff83210f414e460149329013a03dc3ae537d84d24f7a9bac2bd0696514c9238236a6c30ef41d581cb03a2038c0738047055d4d7601e8098a623073c0e8820d00f2009291fc6010076342691f921e8e8f03b426345c9839e074468440f7840a1db48bb823b046e03dc2e481790e8d4a0623f8621285947be15e8a02a38b16840f94e1188ce384283ad16b081135e603c93f88fd31edc3f44d378d7a37c2697c57b0ae2132a690c2bd13ad3456a1a8ced99da0bd2682c4672809340615f93111045337666c8d00989307d46e38d1f024204ac6a9806719c123ae01d860111d6516a25acc49096a117c23a8ea698933a1c74784691d1512d625a8eaa8ee717542eb8024899b017462444b588ba3b0a0fac1f5099a08349be8dc7039e074468f84b504ca09743b9842b012a00923b9c7731d1e38347558499006a0a4c300921f08b623ae8dd84388ee715ec2b885690aee1ae447b877320f24d7c3fd861f0eaa50d49b447739d0e380430f94350bea4f5a25ac1f5099a08349be84b511d61dcc47bc46508e23a1a3b9c8eb096a133447b863b04aa0ae46e38d1f025e1a2c0fa820d26fa08d43b98e8719ba187c02f8d048ee707440e784cd041a1dcc0128dc711ee4e7468f812f0af615a40fa937d095e126409e88848ee7371c25a86b9099a07d4106937d1a3e04bc1de83ab00820ab49b0877291d7371c25a84cd03ea08349be88f70c76095468f83bd039e0eac0e8842b004a010415688eb0ee641e43fd8755286a36fa3b9c0410ee62d1a475c6b908e21a7c3b98b4e896b12d4266857b0ad207d4106937d095e23dc9b1939d1b8e347c1de81cf075607447478499270610ac0128041055a383414988ea9a23565401248f783ea1334106937d1b8e073c0e588f71a22098412e8d151a4234ec6a18d2f1a5a00ec2fa8471263a20fc8f4821f24160c4c68d803f02e934566e381f5099a08349be88f71a2209741d583bd055a15ec2b484af0ae2))) (q (ReplayFast.packedGroup 6 0x3aca163c0131b8e07d4624864700a2006c6ef80f70c0601f41de83b3262201dc039844305aa04ecabd80830ebe23ec1638d251a3a34649ba8d2c858f0ee41d9836b039a1d847148d9d1ab2108424c809d110627341638a208ec3209c3b08da7104a353a47dcddf04d24d8c69748279cda357c412c49923dd1d861d983b906ee0d2c9ba836b1ac612645104647a44a12440fa801b1892371c0098ddf01ee01f41de83b30c8e4c4403982d502762804abe8d6e8c8f07d40288c49017e371c07b8ddf1a661d2c01480830ec2201c4b28eb2817f03dc05f80290056191cabd930b1a35191e6ef80f7002602fc016802f0c06191c4128e008c8f377c00980bf005e072c0e882a91a9603a205fc0bf0c8d0d9e12f9412817f0d9c2248dc71bbe03dc30185710cc61aec33f8681092212a414582a901ae209c37288fb0262016491f80be91f707440e682d100e2046a413c0591c0204c46724755803644f21b3c4491bbe03dc0fa83670c4b198c35d862f0ea90d9e02c8c4901061d7491391771b8e377c07b8603104e23ec31a92330b8618946a1944d06ce097c32986c11dd523ee2248e7d1ade513a413c0591892020c3ae917703ea01c46f188231b851d562bd85710eaa1a92400cddf0396074407180e109220a2c1548df90c021fd621c91bb243d1d5608b84c6838b124441340139b8e071477980f7002618d40e28ddf0af615c43fa82d1098d004e00981c5001607d40238049004e377c07b83bd03960ecc7148df51c5a01642308ef30c5e1fd416a810b0262020c91f875f0516471ca0680e68027015c0e280271bbe03dc3aa8ef30c5e1fd415c80130ff63aec315813127fd1fee316923a8027377c0e280f70eaa3bcc31780110c06004c33185eb001607d40228049004e1b3c098805701064b343af8e871b1a560c75b4755801607d4024847308ce3a1a0e2c00b03ea012407b8ddf077a0ecc31981c5046a1d548fa92971d5e0b5c3fd84731b9d1fee1dc83b3046a0dd44918deb1b2e0d54600475580ae18cc02380450092009c00880131bbe180c49287550ff635f40988083247e1d7c3ae828b238e45dca05882309224c0c6c847fb8092249402b8047004e377c991875f0eba471c8bb882302621fec9e784391c123b24248923f05164c0a3fdc0471bbe170c300823b1c2a0ae43fac6630d761a923aac92500ae377c6c48e0102624c8c96e943f0eba3a5c74d91770cc617ac3678e9f0c5620a42608d62838b04c46ef80f7001607d40558045008e07146e187550092009c3fa87fb11f6021c3af91c723d22004736941d1bf9200600581f50092011402383ab07720ce40138ddf100238047f893591c32124471086c128bd20066ef8801288250241458e9b1d4626a636092ae91f73a2c7048e73109b1804a2848018c024fba3fdc00b1bbe0ef40e583b304c62e9497d8d7905b64e944f189a902be0e144ec47f5801607d40228d7a8eab18cc00586030af60eac2b883b91d5e21342658339183203b48e8810b026207340e589b5139628442d083f3079e07cc3c8878503b6162451941c588e6002c0fa80491c5204c400581f5008e012470080451b1203dc013892510c6141431991f5252e3a7c6d380550d960514a1f875d1d361df494e818304c60d3c73640f780fa377c07b81c5065a475c6ed46e78416011c01241c5838a376a166d1c7283e03a2161c1250105071637380f70eaa20040248045008e07141618dc70d720b342608d290be6347c98e93551c2a364430e94511dce39e43fd931d1fe21fbc77187f511f534a670085f51d2e186c3258d1f9a3e210a166c6b900920b0c02380450856377c6948e011b12358c2fa805301061d7c3b291e91086087c32583210c3a186c74d8e9f059a3a5a694c6b900920b0c0238045085601f46ef81cb0ff64854248813f01ce0a2c69b875f0eca47a4421880d263a4d546be861d1fe234a269bc08300a6354a3fdc7fb0ece021a694ce151c3a3864166c6630d9e182c92542c39bbe072c08e8131024e39346ad84c11cc2186c3569355107e471c8f48d371a52039a0e2c80100161b9c0e2811d0262049c67e8d5a838b021c07b8801008e011402480110eaa1b9c0558765108636ac161805703890b0e3b288430ebe471c2158ddf1c4638a46b48d810d72198c31c8ff126aa390430e860b1c8a1b3c2f541c58bea1d7c8f4821f101a0f343b288430eba45dc0e2944525024d6c356827d05860b326d5ce011bf237d469dc5f310631ae4310864a90031d54373842b01ee377c0e781d1262234ec24884a91c0a36ac6d880830ebe1d748e391771a6e48547008e29041620c40128073100136c60e781d100a2015c012820b1be936ae07b87551a763814373842b262236c46d54e059bbe072c0e8811d0262038469491bb1a6d36c66ef84a909221d7c3b291c7108634dc90a94451c5134ee373842b26221d5407b81cb03a203a4855828b023a34ec40687a30eca36ae0418d6580ae370a69dd0ab023a377c0e881cb01d20aa4145842b262237e46fa86b900ae188468080831c2a1d743b29177108620c49aa8d3a8eab1b9c21580f700fa377c013802f005a00ac988926f0ea934ee26088008eab38046c4860f28260aa4119832f04ed1b9e07b8ddf1de61d543738027005e00b469d8d4b8952373a69dc1cb03a203a415493531c01) (q (ReplayFast.packedGroup 6 0xad234bc6970d3617aa702c3db03c9380611082789bfb16a42654df987b208ac6fac281055d1a6634c869d0bd51c961f687249baf3444a6c455580ae4dd216ec55505b9370e2c094fc86470f341914db180764f126d5c61f27ed369e238935e9b4311c491c4d9d87e2532268cc4871a3124ae2cb892a9b2f181c83e4cd985ce55d247bc8f725b5171601685c48927023c24946cb80561b2a2e4c5c919b136461ed94a29b1b0f64a5044b7890212da03cc0792749362601993649b030174960475184121d42181c209060509fe103827e890b10942424d7d87a2352a699c5a11a6534b61f68d2c9af7169497645b78b4a16da6b9c58d266d35be01d940a9ad318dc6b94d6780723fc26b2c6092879358e03b94269abf0fe49514d5ba1e61c3c38b871521e108062d682008feb183c3fa4d59809e4ee26aac26b28b1219e03c88669a9f0fcc8b491651a9d354e1fc95589a9f168469981f10dda05dc2974d4b8b1655ca6a1c58b0812465cab94d37a3d60cb41564d3387e61cd2697c24124f534b62ce946e9a530f2417684049a4b1624aa44d1d8b4245a48b281f1069e1cd2413c58b104d08061ff81190401149631e852508b1346e2cc85b09a334dcc257475987ba1d6267eccfd0bd61cb418491829a23034ca864cfd848a1a748d84ce5905616c260cc5970b0a16c25d2c1a1269d16de2c685b6974348040f84a35876228461d282ae8273042409c4a018b5a272e084916c92cb16c48658734925714e48c5492587f63f5a491c18d07fa0daa485c3b7074e088415748ef87b251f419d48019002132a441c07324e52186a1184b0904f02cc0ed48258a8e322a400d27300e613123fac047055208ca252c49f094a15f23b0c60b25c91d2e02281df25a24b22373c05726b50a9e30782a7045d191e0e781d10dcd189628f87068b9311b423c8e868af701dc42385211cb915c6908823a81ef17cc23a88568027004c07b8ce0838b0e4c13740f781ee071403393fa838b377c2e481c50ae201b49c14571a7f215ec0e785710ad207440fa832d0b7218942159311004a132c6e783b3077a0b54238846f1d8639546b38e310d760af449584dd125918966e78dd708ba374a0e2c0f727f215ec0e7857103a2022c6888dc71aa60ecc106956d123e0af46e140f78b9215c42bb80f703ea312403680690a5a07143128e591ca2368472a86470a1228d2312c5c901ee07d462483b300d60ef403382d50c4a0714036921b0c8e023c4ef464788ca11ec7534625811e275a0e2c0f703ea377c3a5806d038903de9fc85c91bbe15c42bb8827065a03dc768806d00d6019c034852d10c2189425a862f2aed18960e881cb01c20a2c85584911bbe209c40087f50ec103de6ef93f903a2072c07090ab0cfa0cb441385c90c4a4f5c76e809901ee10ac988827107221b8c6f38ddb0e36375a07bd0ab1bbe07440e580e10516124441380f70b9212d440086471c1a3a3c3fac6010fe918969fc90ab1bbe07440e580e10cfa220a2e4cddf104a10ac31293f900da4c443b98ed103ea172447780f70ca22242477c625104a01b421593f9262207440e780250b9207d46ef832d11de15ec2b8813509961d2c6ed48fb81ae19fa477d3f90c8a22446e7809708e223ba448c099036e09c2441c0f70ca120960098ce1104a377c9fc93f303ea0cb46e3888311ee07d46ef857b0ae21314263810b0d3e209c3234883839a15ec2b881d1098e4fec08d4825904a376a413c1cb03a20aa407047619d0e38a49ab8d628c8f072c0e880e309220384145857b039e15c42b48577039a209c01287610be61fd49b4861f27ee1ae441e88910c8e49cc989944709891d862bd8571039a3a1c700861f0d7217d43258891107a1d8498992731c520b442624827839a08349c192730572209c2fa87f51d0e1fec71448278af615c42b4857726d237d43fdc0650ff51fd601d87f4900337e4726803b100120966ef874b1de51d860948d628c8f04a46aa462580263382163c03b0c02487a0e2c57b0ae2019c26740f78396074407080bf8cf6038a009cddf01ee1d2c77980f71bbe15ec2b8801303ea01cc41284ca802702fc6ef832d0856004c98880f71b8e0ef40e783b3077207440e280730982562c4928ba1004a0b5c15f929723ea0dd448c86f51bd507166ef80f70c66180c7498d2e817f071405f8dd2838b0b1c6e3801301ee377c215931125c6209c3128cfd023a35946e7842b262207440e780250416071401780830eba45dc41184c10ec107160e28e288c4b10ac00993110c4a015c0298d588c4b10ac00993111b8e07440e78827004a082c16380f71bbe4b8c31286bb01ee377c3199094838b072c0e88df50c8e071491f4827858e03dc6ef92e30856004c9888dc703960744028807700e604c44128d6f0c4a504c154826901d21244441802f01061d7c3ae91c722ee10e441385c3135208ec72448839b4e38a474b8e6d0c4e4922413c02f0872170c2fe823b1c8120963198eae8c4b04c431287618396074470a8e97005a48fc041828b0ebe03a48e3940c8c4b072c0e886b10c4a0a2c07484910c8e208c9fa87aa8c8f37d4714802d1216502a312cd011bea48fc71442c79bbe03dc2bd857103ea191c3128073058e493497b46259b8e02fc0fa8c4900a2377c07b8d330052020c3ae9177270601c471688230c4a) (ReplayFast.packedGroup 6 0x4fa2994d32916b5545e00f801101c553f602380450671320637a8c809e1f049c78754ef8fa61f92a6cc3c90539533e37a947a81cb005400580e4a9931c1c8825183844e460aa49c5a107e607c268ec3f31a3947161f991c49a4b0f6ca4947bd8f7a3492a51c22f00820ce23dec38f0f79528677987e4a92705bca06950c8ca7181437085db0ca51ef63de948387a6495aa40c68520c151f634f92eca8df0a1c064936aa8bf1b74a49545d8c12181419f52298b5248a29bac11926e9516634580ed05b15146a8b82d8a89f384439b5447850e543a9d2c20f041a0b5a351ce9f27491a86a8883f30b425202117c339237608ba122c24505b1067635086a30bd5065e0ce819700494fbe6c8807505a94e9616c9567049600921a9c3ed0b4234cc1a981f09c431cb47104fd5808a011c19f4f9f969a0bc45cd4d91a74a0b6a3decf9f0f7a3644879838f0f7913967ea84e49b234fbc1c68d908fd31fa4a1347b78b220f6c3db54438d9e46ac37054418dea40a2a1fd4630a2150f6278857ca3af0f6c0b991d6a4930c141fe9248a84f0f24205541f846a0daaa0ec33d23764862a06d1bb28860ce2a05c0ed280b1a2c9da4ef38b420fcc8b491651de546ee19c8613067938f6376853487470e8c70e4d919c7a46ec60943a38f2e0e8a20ccd91075e10623bac0f1051904ce3ba8132a3770b9c1718bd08fa74594699429f8f120a7a1f4c17123750b161f491650fa60b143ec53fb809249fa9fcd273001649fa3dec7bd1a4b349465153f7892e35ba9f9c63d0e094e462d6917aa5831bdc276853d02fe144a3dec3d325821ef2206c40d10dd1ef661683f127e64fdc1fa93f905c609f459d93911c3a08d43de53f99f3e2fc29fbcc2d190e4fcc97b8b3aa7eb0fe48af53f381e22cea3dec7bd05954fbe5ad82e316994f5e8cb840897431bdc276859f17414f16939800b24b9385670a8b7ca773062c9b353a58d46095c16a539f832253ba194c3b706520aba925c3d90452492a9cdc3d9045249ba9cac63b0d494e462d083f3060a0db49ad8fd78dda05dc7eb52c98c624b24382456d8ada4e0e06380a8a6eb1a7c16c53739d4e4d9a9b4c6f305194d960b781b89c9b19ec362474fa9da39342f5427f84fe1d3a9afc73b083932063798c8091df0fcc477535b860a0daa05fc0bf05594d3e1ec817301b207827fdcffb1f1a0b2480a53479e1e04b47b4533b9d4e07e2994c2eb17354c8e32685eaa623482493982b2a5ef1bd414652e38b521312722c5a91c894b6e4348d2ca5a718c438252d189ea15f27e8c59f07e634b40bf8fd0a59f0fc4a5652c98ba6194a940c18d2502248a8fac5ad240647d48b6528186de18fc12a807103f149e61f792789f3f4a04651838f1f3d49be01e82ac9f3f3e7c5ce48ef85020b548d880ed0d1649bc8e2422b845623ba960c3f908294af616d82d50c764ac603582569f3f4a0465194331f3e2cec9408ca3190e4ac439d86f5051a03b40788c2d07ee1a7c8ea52b1a50210746514f9fa502328c1fc9160823f3df4795811f1f3d4abe13c827100d60962940c4031a4949f666982f31d7d49e63478e1d24df459ca88524d8502476a6fcc6791bf1476e1ff91daa4970364156524983420dba91dc075266548e606f92338b224cda914d33b0a594896a9391d104a201d429841d582aa075290dc73f1be548562ad8734a3b71a7c8ed513d8d1644f20eac0ab03a90b1616287329a4b34945f882ed21e54846a2484c4a403063c0de4d259a4a0e445ce4d259a4a1cfc1ed816f20560df45ce94cf190d47262d48866856b0f6415a83389d8708841584d2595960f2c1f38ec317e20bb420587e70f0a34946654ec38e7e37c456583cb239230b49008ec3190d48061f3837d0dea10243f29165295a34cc6678ed5167547261e583e705ce102c3f287e722d245943c28e1d295a209c59d8ccf1986063c8e486ed0dea321c18283852735472614587330d161a3c66991c90d8947d60c28ea6a3df19ec1584e459c8a14b28f3c27d05951fa63f49534a3c339e441351d7844e0ce28ddc227067d462e96c84b0a30705c419c513d81da4bb2879c73f203541e6033806f03753fc60d792029c2338444384fd79a663f468b381f09de734cca2e81f09dcf16b434f8ee69ddf1e141768eeb8fce102a773c11925d93b8e1088e489dbb54448f091c49dab063c1004ec99be23b0e6f991869d7f1d0480d4ebb8afe460270ec5a11c393ade68e8e109d67062c9a34eab80ce0262753c11524f90b161d082c506ad3a8e1f781f29d3f045c9584113839e0c1c8c1410d8226043274dc22902e20cfa3dbc1732aa11e263db87889d2f49cc00592709d271b8419d4e8f80ea0952745c6e106793a1e0b58173004939f61be8b6e9cf3465c2054e73831a0802736d16b081539a630986e09ccb45ac0f94e61876e0ea419d410d821a009272ec1690049395618486da9ca30cec19e804b045d393624586669c930c1c0124e458ae61312720c2d71c5a0b6a71ec2e705da2eaa71ac04724fd38c603892ce9c5b01c412b4e29a32e0e5a075c0eb1ed2048c7c64e23a41249cc8ca4e2186120f0a70ec0f103e507b60bf81ec8e13174c2e787089a9b10b46a646d58daa17aa70cc06b04a138561798b9a9c231fb42044e0d87ba037c159490b87b2088448583409c130a1c49242b5876e))))) (q (q (q (ReplayFast.packedGroup 6 0x13642a38ca6ad1f13cc745568da3d610fc3a68611067d39463708e50ad1750b43614fd59faa49fab44c4d12d0f558c51052ad8c164ab434356859faa49c2b41c6050c120ceab40c5812ac559fe36092c3095959f62c08c9ca2d745aca134fe38dee3f8ab3dc3f507ee4742b3cc5410a8e2cca529c5b1105620b48b48785238a075cab18a5286530f64194497f8b0616044bf48cd9072558c4665677aac626c2b3ad56313b559ce2cc896482e70f6c0b9804903c14d1eb199346ace316142c089b8a5a30c1c96854258ba65092b37c5af0e7d4b461dd830925a13a1e1ed8ee3067a0cec1058e86acdb1644256566b87e620e2b34cf632b0d599e1f09206ac8f082cb2356658166293ab31c91d05c623fab30d66110ee0b8443a566185da0b9c47a565f8a9632dab2ec0d10049596e2c28a70a8af183ca2b53dd860e4f722ecc5cf0bb159660948f0eacaf16142c18abcacab160c51f5653801a002c08d565194761364655564f87b20cf28c5d18b0d8559360e181c102d2068ab25c5850b022b12a55c54b295559262a08ac89cbb011472e5647841a09baa3fc3d928fd59161d783a50681590e01f8e5cac830c1c1a0563f95ae0df456a560dac1a2b5a7b1c3cb07922a1277bcef71ec54e160d881ab27093bde09181271ded3e36036804101313d8e7b1812d1df93c3e7878f8c8f1f166c3c781f0ac7b02d40588a58ac770104755563997822874aa98aa0ac6f05c40b48ea6ac6b18443705633825e04c477b5631876e0ea41a0562f8d82193c97c84b0ac5b11642ed84f4ac5705a40b88e9ea0970c1c0b481529147412c8078f71205e0a5c451562980de01c49ad562785da2b3a501ca0305c227dab12c58316612d56b018b54ac47137c6554e49a34239241e15617838606e4290854ea00b0b0415e9004ac17151c5224b5596aa585c5a24fd5a9fa3f54369860b0c0a1b0ab01d60b2c0558862ed961f8b9e1b82837c20b15c708445714e938a8e2cda67ac22119e92b8e2f485d71d25270e4e18ae305ce27024e1c2e105da270a7becf7d053241bab0ec547139d586e83a81f2ac330fbc41c48258a962092b0bc2e313b958562a389f8ac27160c2c08cbeac23151c596560f8ac6054ab06cad105c22b3aaa6c59b07ca5532267c573099d1b3e19e86cf1d15580eb0189d6ac170bb41738b3eac130f244fe56078a82152c5c34e8ba3763a2ab02c5970a21580e17089d49dbb45948b4828107f63b72b00c1092ab557fe00b800b02e957f66be9197284d45ce1f39173295957ee04b813eabf30ff45004789817a19ac3c455f7a8ca2e72afac4530a691c9e36f8726939716b41fc89caa48f0904a7150dd85fa578a373c6892bb2437225bc6e7248e12daaf9c6130dc55766aec8c5e80430e8401085eaab7356e462f55f181b257be0b681e0abdb06ac9014755803a005c08d46d5a31e1b542be40218eaa008408d42278722089c04a826e86b30fac1ac55e9822e0b62a34c3cf0b1251a270cc2511c3201d40dc42018b2205b4100558f830e563a994d1731a5948560bf92649f3f064c03381c09c2b3e7c90a8e1520353e7e7cf92152036527c99453b1879e52da93ec3f9276138761f88e1c9f3f48547cf901aa42b57a4201927c8403036c0f141a183420802162d165242a0b1203dc45500f556a624b8ca88ab74594ad4855b28d94ee675393b9004957ae2788153077615f2906c63d241957a6a328ca2abcf1a2483555e589da10cc27f55e384fa0f343d84e0d8cf638327ebc3fb04820fcc2d08d2f1fae0db2af0d1b30cc656c29bcc3d726f1577e6618bf10cd6334aaeec15f1f59507e1128270a647193c99147cf855a198c307867e8e4f0f3c3e795508743007c00c811a85f71bdc29e872685970e8417d941f0595576e3449016abb31b7c66555d78db213c418855d586f24efa6a5d159297531ae6358d4b188531ae1bf837b18d5574e12083fb11dd4d162b09344aba309041fd91b0a89f0f9ca2755cf89e61b6aae6d5590e0d572e1ff81192ad9572680d81311e41571e0928f20ab8b1cb418783c2ab87007400780e2ab8345a48b28edcab7f1ceca4f55bd878e569aa70c3f529c156a617e95a8ab770b9c8f0c3cb23c156e61bc8c86ab6f088c04a8278ab6b082c10682708f9f057c3e755b3807a038aad8c5cf0d4956be1ea91a387f2468aad6c30b06dd56ae1fc841b87aa106aad4c6f5058955f6abe87e4ab4f0f9cac855a58fca568e8b294aca96f1bd4a5b42dfa2d245948e2951101da1a2c16f54b787da0dec17e81c90b4234cc146950910d603b413d87d5296e0b52ad0c0ed0519567e43494acab3b1b3c382559b82be1b7c19254fb8c6617aa6a5c37d18691e26a7d87891a955666367955f0e094d261fd8241070e56643cb886f1a665444376868b269156661c383f30b4247140f880ed02ee5656aca8924ab2f0b5c1c59595876e34baac9c69f2a8555de1fd9576ab230dfc204558f861634baac6c3a1062a0a6a932c3ed0dfa4994696558b855a55ee307957aab13092c16a55858502467cac1c2af008e55fe3048230aafb45a48e2557b808208c2abbd16922ca3bcc1db8edcaaeb182415855738d3e1b12aa8c3cf0b12057c0ec53bf87c2102276ec3f31db91e4e3c281d8809f013c9df435982fe167c1ac879303e154d630286e28f9f1f3c19253e9808e) (ReplayFast.packedGroup 6 0xdfc8b9564d87e652b2ac8c3c72b211f8613e87e11b3958662cb85410b61585e1e781d8ab9f01c44834f0f9e1e1322ae2c3f12ce54b062cf92c088330e3c20c49d78796275a0f6c3eb03d9563e1c5958e87d30e441f454478222511aaa5c30f2b9d54561de80130cd20eac1595389aada4e22a0dc03b283554262d0954aa9af1674a6b54a787da5422a3cc3dd294d4bfe22d92fea5df1084977541d80ee5452a06c3e728f12ffe1f68bfe919b0f2c46653dd839e57129ebc82d1a354cb6084813e8457181411551fd8b3247f42d84efd8a4259b2728c42b041a5a6a6a6cf3908e23d3a56ad11908e63d4a529c54b13cb151c65849db8676506419c49c7aac62a9a2f3c585118108be1e881da823f08bc35f85af138e047c1c88277289250cc39f44c3874a0dba08fc5af1dfa271c11784c3097a047c07f81050d7a16bc2f3873f07b22934688915f277a0ebc1d983b501ae164c8c78e5d2839179e4e3811f01fe04142d7873f07a6457c0a083af29fa50340b4906f004a179c2ea8e5093af0f445ea49c7827e047a4dfc54714b508be2d7822f0e7d23369eb81da84a705a49ee422f823e0f4c1c789cb028250cc09f809f020a08bc0e1964d20de5a8c72e422f87a6047c0a0838f027e041404f85af045e121c837854f0b5235342628e5d2c2d08be2d796930a6e0f4c08f8141071e10541d794fd027e04141ef809f2866272cb2b80e920de03b404f88cd1cba0ce4110883915a9047e2d7873f138e05bc129869f0d7e047c529822f071e4604a1981b9267a474429082770cce16644ed89bf13c627944eb94632581271e129869b0d3e1afc345811f0a6e294c11785af138e4cb42d486e50e7e592c22a838f2866477413b8ad52c0f166c2d8882b22ca5442996c5af0e7e294ca1996a5045e199a8b0c0f12c31271e2d7873f04a61afc08f8a53045e50ccb2b838f0a6e199c4e38e012ce9271eb3f89c722c2166c8e142538b5e3bf4129485b87ca216a129c5af04a61cfa4b2c59b07e625928b0d1612cee35f4b43425384a64cb413b822f07a61054b3d84c8a65b16bc39f811f0a6e08bca1993452302596c33396749d47219c2644d2181e23a8a129c11f045e16bc4518633252e5aac0dc817102d2153c12985d710fb591c32b4253885637f422a932c823f08bc08f96ab2cde50cca41887d0d7e1a6c70082531a4140062b7857909953486333960b1f26403c69090009dfb0e3c39f48a38d7e13222b5c5a90a59047eb5581c302d205c40e08a53045e15ac43e869f2cde0f4c9cb906f1146047c2d481932d4e4cb4263411f838605bc0e0964d00ea596413b9607023d228e8e882770cce582c77e487dad56070c0b481710382294c11784c9085601dcb3783d320de00942468dfd286659322b5c22f0d7e132431996ab038201dc21586c1038605bc0b481710cce11642d48dfd25da1234b4680e7004a21f445144cf8ad6133ab36c07708b1596600a800b01c1047e08f89ea9ecb19042f54eff8b361e0c8b4812903e53bee024844281cb03940f3411f823e3bec77f812b1ec93c3e6fe84589dfb412478b847f13bd0da61b4852a8ccf3c3cb2c81311df90a2614486668e9f17ac142874eac4f2b5c79c96271e9d4d962e784589df704840928efaa4731664a73521996a20bb44f54e23875e0e9419d4acf82de070a529c5ad045e16bc8b683f90e7d08be11783d91c461a7c35e80ed2cde2b3cb25838f286610549de83f901564c4403781b90382055429b859914a52b3e1ec9239071e10541fc9364949b082cb4f422fad56388c26184bd0d3e1afc35e80ed2cde0f4ca19841528920ebc1d983f904ee594c1178155159e4864b2593f9149a4d1cb4b5219acda16446ac833b0c224862567ce97159d5aae1c7966e95ab558c56a569980e25a62b54c56f0af21312b52c9d3148e3f4451456a38b523532b44c4d909be2aca4e3d563138d50a623f9428acff16142c189b6a3175a24ab18a1ea2c3558c4f84d4387a2350a7eac5c12ac9221644284d11101388e7ea83d92cde5a948b08e23022e59fa8b0d3a30cf6121c2d6810f022a0fe49018d4d098a4584b5180dd231559fe9d1867b090e594c988967f00e617029b2c3d9071e46949de9311278a01bc9b256a7885e179c2ee87050a555a96b528e2300e6170403881171faa59bc2d7838f2d4e1b0413b9693278a2b3ab53c38f277a46049e24e239faa59bc711838f2349388e7ea8e2324e62b3ab52d3f52cdd5a8e43186332ad6175c32b432987b208a474d832906715a861e581da95af2b5c889846122495a7e10782aeaca31e143f3962f87ce1022b13c45f1e892b5e2368479220d275e4eb92cf13c9221e56b9627137d21f643e8545110d468e38d90109fab16bc7ea83912ca21cfc1e991a32a424eb48b093f92ca658bc3618277102e59ec9d0569d8cd2004a9eec4f127b91d8e3b18180ad0b0f241f382e1081559aeb358a7905ce29cab35c2ed05c62a1ab28c5af0e7e0f4c7ea91a3072203b4b4293472c26582cb3584d12ca159aeb3589cc9fab16bc39f96931fa92b3e9a389ea949b16642d8882b105a45a43c28a4d238a07641e88ace9fab592c1c783d301da457c7ea83df07f24d1cb058839137d5a6e3208670ad33546c9c59402949b471452656978a8e278ab4ac19526b55a4e1c7918102de585c2e0569189be)) (q (ReplayFast.packedGroup 6 0xb5c1dd836b1c96389c6d28e711cf60d54287885c929b3a942308d168cef082c1dd83b506d608dc13b860904721cbc39685f70bd615bc2ba842b0a6a0eec1da836b0cee35dc4a68d131d7a1184750494d929a0d341aa8da49aef33ac71784611c552536379894c9a770eb41da84150e7919de2b78575085614d41dd83b506d625244b886fd1d02391c1a58dbc886b10d467f8ea908c23a3221ac43519ee11ac744443588ba11dc67d42398e5a4b4a11bc72d076a0eec12e8267046e08e421a836b0cee4fcc69d4d6188f611c47464d3b9a760eec1da836b0ade15d46a8c52d0e0d34ee99f942307760ed41b58d3b08be39bc396871d0e0a587c74e4d3b87760ed41b5872d1ce21c74382961f1d7130066008e810e3a3bb2600c7172d79217615f8c069077185429948219d421c3638b8e6e8cef08e41338dcd0e2e37b221ac1ad04ce19dc4238239086a19dc13388472d7e08e233bc2370472508c314c46508e23a2221ad6bb1ce908e61358ddc846f099c12e826b076a0eecb5b9177086a39dc71b8e5b0c5236cc11c8ead046e4cfc76d836d18023bf211cc43504d65adc12e93131c6d08de21a826b2d6e45dc1338e7704ba38dc72d86291b661cb411c8d6b057a01746c08237011218641a296c11db508e6135825d04ce10d472d8d3b08565adc8bb8e771c6e1cbc1df8579078215bc1da85670416130416b8ed70c4e0afc11c8677069a483476d46779dae3a447628e5b0c1e184c7698ed909ee1aac3618c268c530184410834b10463ab411b96b51dad10d6b5b922722ee099c12e83b5077644a433b883f238e20ec1b58d770c424c846c1843500c24fac4118d611cf639d442e84c11ce110d6396856f0aea36946a88daf0c5236f421a8dad0a5a019438688230c6e36e221ac72f0af20f042b78567041610ac31e920d0bee183c3098da91b6a10d46dd46299b5e0d343148ece9b074c843108d831b4a35447218dbd069a4b14767c2391b5a0afc2608db89c874cfc8808dac9b0718849f592a51d024cfc8808e709aef09746e2483b84ba099cb5b91290cee20fc8e3883b0c3218846c196c89077097413396b7225245dc396883b1c864c8411e83451aee3b3c31e96c18a521c32767d22722ee208c11e83451d9e1cb4b60870d0c6e440475a56c18a0a148c22787211d513b3e3968e7b0c6e1c342828529089e39c26bbd6b722ee208c1338d771ac239ec26093131ce135deb5b91771046489c0448d771dd213048808ebc9c8720ec12e96b7244e390c2268e2e9c8709741338e272d6e44a433b883f238e3b3cb604d8384ba10ac397872d041617dc2f58e2b0c26390c6b381a51b053b3e215872f0af20f042b78567041618f499f920d0bee38cc30786131c5638ec21a8e42907720ec423825d2d8520ee12e826710763b3cb6080650e2e3af2b61cdd500ca3712767ce7100ca389a41dc25d04ce5b0c0d6883b035a3b3cb628e809d9f06b41a687211d9d5b0e12e82672d6e44a48bb96c72d864c846bb87171ac15b1e12e96b722ee5b1c11c8dc4ad8f097413396b722525b1c72382bf09823ba2b63c267035a5b1638b87151ce944a68bb8e251c96111c6d187171cd61c8472b933f0a46394c8948706ad6f099c13596b71cb6392c38e8e670c261c5c8e58e6aad731ab472986391cc55ade41e826704ba09ac33b8ddc8bef1cbc396820b085218542f544358bee13dc24b8434ad6b0af42608d6a980338dc1a683bf076a18e46004d3b885638dc73b872f077e15e439683c10ade0ed42b383bb0416185490685eb1db60db431c834d18030b5c76b82bf180119de3978579078215bc2b3820b0cee10ac69d8615241a5ae269dd6b51c4e34ec73756b588561cbc2bc872d078215bc2b3820b2d6a48342f586392d6e1c5c75056b7a63a1c5c77456b58c1e184cb5a86210e3a390ab5ac8550e3a3b8233bd6b52d8a5b24b6382b90cee38bcb5b8e2a8cef1fec33b8e88ad8f5b24b638e712d6e39bab64c61f0c4238bab63c72f10aa5b1c31b86a50d4e4d5474a8d691d495b1e38b8ea12d6e3af2b62c72f0e5a082c21486150bd618dcb5c56c39c4e5b0638b8e46ad7f1c8438a8e80ad735ae474092a72d7b1c3c73f56b98e3a5ae2b5dc7171d9d5ae695387171dd95ad6b5a8e711d6a4c7438e8e89254e3ae2b5ad6b51cf61c7477296b7254e3a62b5bc5f31b555ad630f86af263a192c2f896b5274e38aab5ad3a7254e390ab59c5f30be23a72272d3f7092e1392b58c06b04c202622b8c0650ae15abe14a921ead5b017415e85709ef70a547bd56ab80d6010412e8098ad4f292c3358a3e88a30f5c0f0406380c6143c22845718c4215c23b8c05b023a025c97d8d79068a0ae43b88182ad4b151c2c08d1aa77f0df49df53e98b4e0fe4901538186624fa2950c02f0c3e4a849aa479d8f3a5022911c3b907660daa894c345258901fe911807ea2235a94888846f2251214e16086270476214c9c056a588c6116c88d56a381aa12c2b4fceab09914c6e014931aad3700b4041569780ae020a929c62d24a5212e1359412905f127401a884b105d5a4e2378463222139e673c9154ad1b0e941d3884710ce0daa51ed68d1472134451e568d89be13646545687abfe54729aed65926b928c626e84e3146159fe3358b50aafb55f41cb567b85de509ab3bc3d5272d59d632686c2acb7) (q (ReplayFast.packedGroup 6 0x4fc23b8c94d2092119481e441f80d604d40d581b703624ce4106803d083e219c6bc92fb2392553c1c4852f29ee158c2789491004a1d0c04d8f9d1f963ec44338505028a1dc220fc1b1267214c420f8c31970e25264a48fc50a1641124a4c5090a0e3f2227dc4fb1f4e13dc7d644fb89f613e481b441f8a62252481e8fef1f56413c7e39423083e143c8178cad20992e0e2fd96ae929b11ec231903e929340f47c984492092252423292b300bd2526824903d201e217e2fa8daa90bb198cad8867e90ab2e6c3248b88887700ec21d483b857e309a418c5af0e75019602b813100c91d263a484389043188409886b910bd200e2bc856f24591ff61aa8dec8f8f4cfc0d681b706dd1e96687871b8e1e1c6c689833119fd1d263f996968c4b04ac02b93fe8c2b15e493a405f80be4c9224ec6bf2d51013e24b8b82806b00d424e402b8056013c5c643618e5a18fc1b08704889b1c44733425b857e2d5a027c04f089a47ac12d85f788ce116c67b425b809e11348f5825b19f611cc744444da84600ac2bc8567095e504c256404f809e019c2b7825b0af2131a21acead065f116c748404f80560eb41dd844d065e10d4027444d84b6374419bc45b1ba90cbe01580410132096c1df83ad065e35648f594890cb20cdc23d84631d590cde75484651d890cbe197846f08b63aa2197ce8908c63a3212dc337065e113412d85f71ac206dc99f88208bef0cbc41d844c886b4a9c21a425b84b620ec748432f865e096c19b94231d210cbe19b848128461cb4746832f0ffa3a82197c7170e1e39bc1978e9c889b0cdca118cf6886b06cc0db833c866f11c419b43c1840a1b341aa85cd0f5e08fa19bcddd04b7082c3048da880c71cb431e87a4805700ac031825b04be082c11b86131bba37a438e8dcc805700ac6ea42378e5e1cb42158f64805700ac11b806304be340c12d8cf30e5a0cdc38e86e11a1d0cde031825f046e00ac681825b19e6184c6c1402b8056018c12f8ddc8057018c01585f70c7e0cdc38e87171b3e3bb21b1c6b90d5a398a19bc063005617dc31f825b1b023a02015c36300c6096c015833708da016495086a71a763bc219bc72d1cd100ae1b18e9d1c9e11b430f8059089a20144018767108602143e38855005634c474a8d8b066e1fd21b1c06304b60d8c38e8e6e86c7018c12d846d0c3e01643a4861f26aa1c74353885c86631cb43fe406380c63712044c7f50281021e39693f280c70cc441e9177046e018c0438cef01120cbc687870f0e36344c67f83c1068a0d8c9488cde87831cb431291a719f64f446854331846e018c0438cef011218843978579078215bc2b3820b066233dc21486150d720cbc68785f10e1e192c689920d24610cc611b8063010e33bc04486210662343c38d8cff0e5a1c3c6898d17086a117c67d87fd8c7a147c38144358e5a4d5498e86a71a161cf41c391a686630cbc03140878112021c198846d00ae477a198c08722ee20f43d6876501121884031832f066217dc21a80570bde17c47338ee108fe4c6c1968d48886b11fc32586b92d710cc6031832f010e45dc41e87ad0eca1ea48e380892d6611fc310864b06621ae472743318c42192c02b802f1aea136c0414087811211fc031872d086a37a404480871b92015c3fe88430eca208c310823d068a1c3c33b83308ffb5acc41843318e5a3a848d38e98865f1cb421a40879b92015c044862100c6208c3fe86b90262021c198832f1dca364c2f8802b10bf192c98b9696810f015c41186150852188411e83450e5e15e41e0856f0ace082c42f8ee9241a3ad4043875d244e4ba4929485f80ae208c396870f10bd1ff6044805700c625243fe8d0c929317dc31b86390e5a3af438784351d71217eaf98ee4886b0cc4af944178c723ab2044c06304d23772032c6ab1a01018e6d28ddd1b9a018c11b83ad0ade0ed41dd8575041618246d480650c9a18c41b68089086a14ac69d8417069a1cb41d683bb03523a2a21acd3b086a31bc3798ef4886b1bd477a434d9862318c1bd8c3a8113082c3048da9284634ec4a68ec080cb082c3048da900ca373403182370e5e1cb42fb85eb01123a2401784731ca61cb41a68434889f34cc2d09504886b38bc02b8ebd24b21eb43b2813101050226044802f08c210d422783bb076a0db437a8948889f39ac723862d0ca2217c77a82bf0d7e3ba221ac72d069b1c0c0ca870481131cb4715862d01123a8438187050a0a148c1a28435258a4aec99a40899c5618b492c87ad100601643798467089d01966d28dcd00c608dc1058d030c1236a467d80650bee36b467b406599d618b40328cef077e0ed41dd86310c5e0db468982d71a1602241a682bf0f5a35dc40193ec9b5b10c46d48cfb19d61cb46d68d131b5e10d429187029b5f18b4032872d0e063f943824dad99f633ac1a692bf08b633ea6d4c72f0e5a10aca7d4da5846e191413b4d9f8c2a1cb43704d838e3a343a6c0c70f2c4239fa42ecd3b1d0904b6014812d0105127624e84388cef11e4a15406387760ed41b582370ade15d413b82390cee1864326862f0c6614d40318d3b1de9018e78383b507760dac42e8063077e0ed416b8e531c5e3ad41a682bf1aed018e1df83b505ae018c6cf8e3f069e143c6bb868f1905018e044834d0f5a200c0318db91aee0afc6d14d778de6301a42ec3bf076a) (ReplayFast.packedGroup 6 0x17346f6462ba52e36622e6c2031bca18ac0308355047a1ebc15f891b123236a437785ed0c9e17343468c088ffb0eec1da83750056385c6fb8e1f1b360afc3588355123230243fdc64f1b510f0619883bb076a4a5c1ba863300560efc1d692d90ed24a7432b8e41055e17b43fd87fd1c2e37dc7098e1f1b36380c70d82bf0c4e1974030842107811ff62b38579095a0eec1da83750ffa391c71d8e2b052a125c37a8bc28ffb2d4c3fe8db91eca36d25a9cb5316860afc7c347fb8ace15e425683bb076a0dd47128e5f1cd6393c6d1849706aa31e22fbc02b1c563a5467b8e031d32019614a8064893b37cc7c9849d04da375439785790ade131483e862f0c0e1a942fb82b90ff637127c9c49d0cb13e1e0158e17052a3b7a7b7c6c128b53d9615f8295167d3ce60908d149e0f173c3814ef5876a0eec376836d24413bc63448de91ddb52646264edb829a46441d281e49d6b0f941e5858503b61e1477f8eea9d4b006c15982af013e476273bc01b07f60a04182918702260744a8a94fd004a58a4ac44dd3876e0ea419c4d15852634526cfc01b018a59726c1c01b019a4aaa307c01b0c1e4b92323c01b0c8e07d26c0cd810936125c7c04d819f0e126488a4cdd82de53324d2c38527cd267e1bb957693271664a74450f8a1e40f24c1c2ed284d25fe1e593be92f71bcca064975820e55724b8c7e52b0d25ae2c28d1b240a24c24b1d54d0dd60b048fe4931879658ba46bc0ed11ad24562cc8d9c91cf0fdc8d848d7a00a3fea44ec0d3055922161c48ef28fc33dbc7f68299208117762a0955288570fc43f043a383920fcc1d1442982160b6219bc3d3113a39da08cc78527ad006e00d811908563f5400d84290cd20cdc4bd80131b3e006c47384ab231e16a42a74429823210ac21493a0885b0f5c9cb401b866e267c442897f0bba006c21681191e1e03b421584c50b52042c6c08edb15f2235c4b88541107123de2cc955291cf046421596a891c300ac7058e0309ee386a463c3bf1de121ce0d981e4823304644cf8337866e25ea08cc87312fe0462460c3892349221644284d909be25aa44ec3af22bd225e1e98ea4911b08c415748818be600ec8da4873885a10a443984ad0afe046608c868b13261a7c49883f10a8e47f2439c88110e6230475a8119111a21bc3cb88e7112e387434f8930911b166408c868b2a221cdc1f8869f118d22066c08429085a0464334867b10e623042c884af01561af49bc8915112e1a7c498896307ce0bb43f4487390e622044bd488b815604f2440c4df1b02225a439c58502321af4345842b0852239c1f991fd2d2625ea398c499092e3dca2f3c3e52cf5178e2f185e722961c4c87c45e78e1e1c7488245e3a206453c38b91488bab0e4c51e42d380260b4c6e345c98b923372197c3e308150b4e35a8dda823326944ba85dd0bc61a9408c85d5085610b419785a51b06131c16982d10d0223bc473432f865e138c4cf432f92ea17742f186a51ba61a2c08c85370bba175421584290bce21cca8885a110d621bc8e087e30e62267c2d2858d0a9a2234445865111021bcc27688f70c921444197918e8e6316c42c0888a8bcf0464215842d0852042c99e84c7095e16a42d280d5133e14dc39883f30bce47f2398c89d11c21cc48658c1892eb17742f186a5085610b477685a5098e042c4ba8983112d25d64ba896b09b622024c1c4d509c2260a778c02b055d3bb64cf897f0bba178c35281191ba614dc345960711cd3376a298cdc8f130f443c44ee980560efc1d682ae823310ac21685ad0232131a51ec3d7082928c651e84d714613b9690284089db7153c6cf4ed980564f02767c3fd031a500a762c13503713b062c486df23193ae6b2881d88a075544a5785029d6b10b4214859101aa12ba754c4fb1f553a161f38e849d4b0e049c94e918b2254b2746c35521d53a262308f189d0b0f1cad295a69d030e3c20e4e7fa32e076273dc3f123f939de1a081b5067539c61f396729cd34134810831d1fdd390e13582309ba7367c4bd4dcf92923f1a1aec35d218136be1d882ac9b4b0fdc9174d9f9b3e118c2148daf085640b26cfcd9f085610a47218e711ba609947348e77213a369488886a71ba61afc3608dcf261e445273bc45b1ce139d62b081e49b4b39d46d290489ceb39c422f8429205d39c6215903c9c8710ac721903c9cd3116c85a4e438bba175432b84291ba538be22f902e9c4f0a4c7c34dd388ca116c8894dcf88b6445a56bcad708d6120423b91089b7711742348f3a9b3f367c6dd4dbd88ea3d1a6ddc42b085236ec79c845b1e8936ee215842908ce11cc8834db3a99e51b26d6d08d2051360e2c69564885f16942be43378856360c19b842f08b6374a19bc42b066d10be6d68d83085a10bc6d785b30b6a15f26d7c42b1b5d360e21584291ba240ec8168dcf08c6360c8174daf88de116c81e4dad885610a481d845b208d36962ee85d50ca1367e23e842b0852367a429c05d10a5367e23784631e6d364e1c296949b17081c10487b09b0716d42d9918e9b0310ac21685ad0212131a6bac49b206510f627e843c86bb433c2878fdc86b70d741ad4d5980aa3562684c059005a34226b0c5f50c95356601680849a2f015c98d87f30069337e1eb9474995b5214ae648eb893223aa637c6c305622f6a01ac5f9006925362ff829319da)))) (q (q (ReplayFast.packedGroup 6 0xccc9188b4704e60d8441f883d23d2489c4068001005a4c9467d43618d72217c6b086f106c23af2199ced31a063ab409885fb08ce342212bc2050e5e183434086bd2d51087e102802b0e5e087c306832d0d021a9c35e825719ce381c6918d051c2d095e1498d3d19ae34d40989236843f00ac1958131043e384c7698d471d61087e19581310472012401582950d6e383c7038059183900a610180651be600ac014821f0656095c70782951da50cae0158ce7052a341a12bcdf300ca080c014821f1bc211fc35c802b0bde0a5412b82731bee2e2cb5686c30982355a12bc02b041a08dc3088e1b0e1e0d8470f421f843e00a41028ce30d7211fc0988bdb13ea48f4361421f843e00a40158e0f1da6340c35b85fb026200b490f879f0f86201c17c8403286e1244b3784e8843f00a410285790ace12cc11c821f1da6340c69e86b7093604c45f089f71b961b0a10fc0290472159c2bc84b3040a00ac10f8d0719ae126c12b8b491212184411b8272843f1ae423f8131043d095e35c8239005604bc10f847f0f4908e601582570472384a12bc2950526350210fcc6f1b9627d2014c20500561cbc396860d065a1a0434386a70d7a3944139821f077e0ed416b8029005633ac6fb8e3f2852349a014c02b0c42095c1958ce71c2e348c23f82bf00521892195c5f50526105c66b4257968e2cfc23f82bf1a15087e0158e0f1a0634f476b8e3702620a4c3d3420580560efc1d682ad065a231a101c0651bba08146f9802b077e15e41d685670d723744238821f04061af44b98257095e241212bc43b077e15bc1da83bb0aea0ccc226861505aa1904433826126720cac12b87c70a5d113600d803d077615d404f938486670cccaf0443b80da200a101cde509ee186c23886b90e5e23ac4408d61092220fc8f482c705161a1c305820327564002101c5f30076080c6a4421f803637cc03282051ba211c435c872f0af21cb42b7844d093a087c68586bd0ec24e5468782d10e36131a10fc02b19ce00ec2f9872f0c364c74440883f0922471c8f4843b058e087c14586870c161b7c687449d840a12746e844f78056370224ec1311be6019422684710d721cbc24e8a3909ee4e54168813e89ef08342bc856f098a132c11b80ed0212182c5948de90e1e0a3224ec13108e21af46f28d1f2639113601582731b8a11c42f986b900560efc1da8b8b0d7a0b5c5ab82bf1c2e342c01d8820882f11fc1e0c02d10410cce397856f076a1a9442e86390dca035c0338331abda49ca102cdd10ace15e425680650056081419886170666006c1e086b500561cbc396849708e232a412d89670d86386c2f586370e1e387a1e0c01b00560efc1d682af0e5e1cb47078295092e1adc5eb8be11212116c36184170bd50cce00d85670af212b401583bf075a0abc397872d0c3217ac1998e0f052a125c484433388e2125c4b3433180ca08142b38579095a00ac1df83ad055e0ccc198861d0c4211c424b8bd7052a387c1b08df686671b7401583bf075a0abc03283770ade0ed47078295092e1adc5eb8be108b611bc361872b1d5a1a2c260885922da4594a888aea866311c435a85f904b6125c01591b500720ccc6bf425b8d6a17e401d82952b0108160158e131da61ae401d860108e2081412d9355107e47a46db821e84b71874310905f06c238ea102c01b1da600ac397872d0c2e3b8410286190c4217ac1068e3a840b00ac709860100764d5441f8203a38e47a421d86df043d019600d8df300561cbc1df85790e5a0eb42b38065041a18d413183610bd619643b4929d0bda181c35f82af095a0814ae7820304b637446f0802b1b820a5424b8bd684b7159c2bc84ad00560cc47018e95052a0f0494f825b093634c21e0c5790ade33dc09894f713a90cc62b38579095a11cc23783311d8e06dc6834331892e338c12dc02b253e2f8c14a8239852e348a101c02b1bf6398c72f8e4f1cce39ac101803b0cba125c21086230d9a1f7c3fc93f7087a11cc6c281b119dd08166f9806504c6196435f900080cb37cc39783bf076a1274032863309821afc67c40658c6615e42b3833100ca4b643b4929d095a081472b8e5f1c9e399c24b846f09ee329a102c3bf076a0b5c31986570bda00ac1d682af0cb21a9c2b3857925b212b4102806d1e1e4a7c11c825b1dbe3e1c74c84971691096e12d8e3b1c56349c237882e84b70afc5ab854916b108e60158ecb1c1638cc7668d39057e04bc4a64205877e0ed416b802b075a0abc2fb8205047211bc2398cfe84732d1c11c829504b638ea11cc02b1bee238415f8c1a840b00ac1df83ad055e342c7658f8708fa2d1a032c33100560efc1d6856f076a159c1368f6f05ae0abc10280651a163b2c76f8f8708fa1adc48187fb17b5019601582391c1638cc67f80651d8d08e601586b1047233ac6738d07057e0a545d688f50ff508e6015847d026208e471d8e13047b0afc313805727fa5a6a11cc6b10af2159c11c8da90c0e193c25695a90bed08e60158903123e0a5415f8df6840b09b40158e571c4a37ec7318cef1cbe189c02b847d005a19742fd94011aba01cc4318239108e39ac1e086f5040a08f44a387a90dde20da1e0c72d070654d42264239805637ec01680570ade15d42978239068a54fc0424331877e0ed419883c105ae37241dd83b5252e0dd43fe8dc50c56) (q (ReplayFast.packedGroup 6 0x2aca8685d70bd21ba41058ff50526405a5ebc3f507ae46825d0c18d0e060dd25c5c8e90162227a307c3fb05020b6c0e583dd07860c2c186860f018e03640124b63812a088c1374b5f848247c2388cb5f21de1c4487e4b5f8e261c6489c4b5980de01dc99e4b57ad4e27f25a9d2fb11cd2d1e6dd8f36918f0b6c9d2810c86770c1473b872d0056231c226833a9653005400580e2964f05fc1bd86f707d645fa508c53d174125ce83a81f092cf0c141c2833c929b162c05988cc923740a48108715204524661f182e12bf924261f282e71cda3482482cfb51f4614247d9490385825442470c669266d2206084936690fb0ffc08381f890b30f1cb2d484585c248aa41bc549086640ba417c6df29ad200e30291ca8ffb151c34c47c187ae163c79287c103c91fee2cb86988ff313c40cc852e8fe752b48ac89308f834fa438d8d5e8f67166c69047af879602c4777822e8c1f0a0430747a785024754307c2d5233e183c15647a58502031c088950e8ec720ac3b0d1652c991d661e58eb88e9f1cf42de45038b12057c281412d88e604b23a4c6310dae08da395c02f08e61d2238dc09f008a006a387d16d074a079a386c2ed1c525522378c281142246c2366c05d10450b0e02982c28cc7198c31c82368d473e6c0938f1e8d43051c1a383030efe060a34cc5810b611a5e2d083f322d245948e2873701da1a2c6bd468d830e06446cf401b803645ba338c01b1d0d190600d874e8c57006c7714629803658da312c01b2c55187600d8e488c2b006c72e45f98036590a0cbc01b032d17de00d93b88bdf006c75945ed80364dca2f5c01b0d45067600d819c8b9b006c34b457980364cea2b8c01b23e915be00d8e9e895b006c753410d8036043224ec01b19f9113600d87608877006c3ac4437803653b221ac01b0d31107e00d956a882f006c33843bf80361eca199c01b298d0cae00d8dd6863f006c9c442398036496a11bc01b0bd5009600d8024843f11cc9fb420580aa05143b18d5884071cec70a406380964f0a027c0411c8500a69e493ce804f009c0278333046e087c322802b075a0eec0148063108e3bf42e781ad04ea0814963833904060c7c23f832a80c700a41da83bb06d6018c11c8203082e11c4101870c847300a41da83bb06d6018c6004029877648c43228029254e1cb41da81ad06d630045938704843f08dc0278645004e00ac1388239004e08dc2b783b5077637146e6916d077e2b6443783f30b421e5c0f88177043d0efe0138237047215bc1da8dc51b9a45b477a8d3315b108e6013804f046e1914015823904ea2e3211cc027009e08dc199864500560efc2bc872d075a159c1dd827103660ce45b1831f254e1b8c30582af168e08e4256929e846f37cc013804f066608dc20f9231083e013c3228027005609e45c6441f9be6009c199804f00560eb41dd841f03660ce4778441f846e11946ea4237886a219c1dd851f0c8a10ec1068237086e183401583ad0676107c778443b841a08dc3058435086f1b0c69d44358776219c28f83b50c823bf41b791d10d3e34ea20fc4170e2e11c4737441788e23a821b1d38b06de09421b0c12901f1021e2b78575010e3542199c04f004e37643908dcc8663373418e8de88657344c67983b5077633ac1b68b5e809f37740138df300561cbc1df85790e5a0eb42b3833106c254d469d86c1055e105c199832b06c60c7c98584ad009e2e342398e6f063a3a72027c02b1c06384c239804e86c700ac1df83ad055e2d8c5a0847308ce0d8c14a8e0325b2381a1b1ce9525b23ac2199c33306c633ba20bc01b2c8e4c8a1b1cb6308e6119c72792d91ca50cae0158cf319ce0cac21b8d0e86c3006c015872f0e5a0eb41dd968306c236a42f5863506c609bc32c43638c9a3e4a1b0c5df10f90cc66ee8df3004e0ed41d68415066237cc01383b5075a105439e85790d7e15bc2628df30e7e15349b743338056392c6fd831d1ccd0cc62b785670b721cfa18fc02b066237fc70d831f1afd0cc66ca831d0642361a12bc60304ad08e601582391bf634ac14c8e5e84af1b04340421f86d62daa096cd890fe604b2102c47f08e233da101c72d2c69009e0138dc8805318a421a40278406009c021881700510196a1a91ed288900a600d8203004e010c03285790ace00a410f820504c25ac420f8332843f15bc1da95ec840b00a4032820309ee08141df83b5043e0ae416b82d50d1603b42608361052a3b4c7588e3b0bea1ae42b8421f80ca080c01384f7066200a4102872f06c6087c80082570d1618e42fa86a50d4e105c14a8d6d2d5a38ea20bc5f515d254444378797238a5ab46e2421f843e08e45ee436380520cc41018027040a15e42b784c5098e1a2c076821f04720d863508ae8866310ec0134029804e15e42b7921d1be60194101802700520cc2199c4b308810cc60db87708053081439683ad0ade159c2ba81ab036e16e46ee8331066600a480093150a5e469c9cb873e866711ec71943318ade15d499c852f10cd095e76986b70bf60a5471b8d6b057a017409482f50f821efc8f4876d25aa487a014c3bf076a130436182d7043e0d8c014421f8ade0ed409a8330805315e42b384b304722f845d682bf1dbe126c6a24027840608140328df3005600a410f82570666422c7078e1319ce381c0988059108a009c60e43338056) (ReplayFast.packedGroup 6 0x487a673c2fd2429335e7cb82bf1f1532a698a86e498df245c4624c1d8b162332455c8ab038930061be9172858b1bd41624bd7a9ba1f925c5c3cb07ca166c20581231cc92d7e1fb88aa95c70f2c73c4a1185e60bac48e4997879224224c7c3e723c1209e1e7882692e31bd4a974927823a249a49bc5190af924ce2a6920091b306ac0db852e91930f2c2c581d88dd3007c4cd40238422082c1ec833880232504011801102ea22f460e85d70bd21ba4aee898e803f007c45e88c9072223ca464c377131e0f2c4a095510e4e1e141cd9430803f007c46488bc91970dfc1be8932919325041bf83e7079610243f38785126d007e46488bd0796083483783a52d2a5564465801f12e2238a00fc8d9119241bc1d283d9124e083483783a52d2a0f642a685a30bbe175c00885e90416007c38294910ac61634370852f01d20cfc0d2814091b322f483783a507b2083446496952ab2232c47183cb080623644b8c40b0fca22d43e9495b841e08446f18de5078524f62768502926f55444c7492987062d7a46cc20d041e2364a7185fe924f23b4b3048c9917a249c1f385e90bbe1c0c106821112520ddc1bf837106da05dc1d283fd20de232449e94ad22ce524a494c3e712511fce1f387f2924f22f41f38927125324c43f29165295a265a493c37d12a119c63f2916922ca245a1d1c69f0de10a661d18f73053219c47b34923852636c248fc17f1421245e8e294592a2124462cd8585081223343f280ab22d207cc076813a91970f941f088ca921f083410783ff115924361e383c911f123c62cc873691db083410794b091bb1614ab145ff91ba17fc43a82ef111d237643c895b05e223fa46cc8d911ea2474177892c91b3236447f82e9121d236617082e512b5071646c838f041607141d28ae311b307141fc88e3038a0fdc49781c9038a0fd41ef88d912a2244486e894091b308340e285a110d20f7c3c881f307be1cdc34588d68f171e2ca3548d38a8e59ca461c27d294d071601381c4916b1bd44a841c5838a0e4c47941c5922210540e283d7117a23ccada88b5255225dc4cd854b0b32554c04b8892916b177c2eb8650838b071445a820b1222406c14a8ff8916b07141078211116a0f0c1058dbf1b8e0a5448848b58826591c47948ad820e0b520e2c013038a468212bc471236907160e288f307ae0f4c1c985e5041a004410785e90416007cada841d115a54d412b80e1026a404c8128ff32006417416a8f95063a0af448b41c591e6083410581c4915b179420e82570bd2082c7b990251fe60e8ca9a88f9063a4172455c20f04220f54526969d078522862c6928e817f0f54008820f0416007c05f8a4c8eeb1634a4a46e38bca175c8ab83dd0cfe29322ffc2ed05e6243a202c0972c8d087610e846708e63ee210ecf0308b63c02099c7b12a79006610682110416101400c86dd0bfe04cc1b5821d034a0cfa338c2951ed108763388940826719c42ff807d00321b74202821d04160fd41fe83fb1c4624dc46486e3122e23e417681331c3919c6202820d042217fc4918019114206b40ca867107f61dd2338c20b0dba39a408e83a10ce222ac07888d311ba14ec46c48ab923e24a429d89269143082c2028019041a0844491811d24f60e8433886df124e03c446c46719f1e0c747c445ff91e61014b2343158e2640aa00cc0190bae17a43704019880a087408e8011041e0064108820b003e3dd46f390271bd23fd407083150ce2405c2ff83c303be3eb418d88f905da24da2ffc20d200e0ff41fd83a10bfe3e62371c8c901e2245a202c8f30bae17a41c18387080a1b8c450811d202e07fcb309662914323cc2eb85e907061b8c2028387041a083c45083fb05ae1a7c39e906a91430834803811d07423e6480b85ffacc20af448e440591e60e0c60e431583962f5a16fc2ed1ed1087610e811d05be07ac1d080ab01d50b7e9c888e2843b087418a83fb03fe0b7c471821107163f5a16fc0b5015608341078b8b11e2230c8df83f311da34a416f87e4843b0c54474821d07060e1c47c88ff078e17fc20281ff118a25c4106820f05bd101618a88e9043a0e1c47f838311f20f1c08e88f52cc20f8c20287e522d22284ab08e851219228647a8e1d118917fe08e83fd07f6231447a966101e255f210ec315023a087447a85ff07fa23141d080f11f1d17fe10683151ffa082c7f485d704220d141b6836b0bfe1e6c8bb88aa8bff00cc10c921f062617fc3859026843b082c18a8fe9041a3ff447485e50bae08441a283fb1a5e0db445587a923d2087481288a10d0122ae9628847203d2286106820f2b6a1aec16b477586da177c2f48702862b0c541bb811d041a084449188c50eea0db41fa83fb11fe23d41d0966122e91dd618a83770bbe17a438186ed041a084449188c5032a49ec3ba88f487470a647f9829320250a6614c82971fcd0c560588377041a08444918c0111320c541d1927b06e22284376877487472e2c058820d0422248c44c820b02ee065445a859f07460ce40d29646874702c41e988ab07ca0bb48b581f0862b30040588377041a0844491820b114a31bc4568315034a06540d688b50a863fbc18d8faa862b0f3444c8377023a0834108820b24f60e8445080f104fa3e2418a83a298df30045c583772c8d3006055950d180230764a086df131d306e1d2836a9803))) (q (ReplayFast.packedGroup 6 0x8f47cd8601007608ec78f8033208a37ac6f6811d025e3ddc01e831d17060b1c82f828b05e249c424884ab0946198c83286271222095c2379059209e50849b74663847a3e6c01984c120890c7611e8f9b006641143cd9177063a17ee2609064863b08ec78f8911104611bc030904f035a3f2211ec12904763c7c11e8f77007a017415e8033208a01b46d090590c660c742fd82c70f361e7c3b687c306c20bd404d86a70d6e417c0088603281e198caa580248bf700cc8228633052a3abc82f431d8066411411d8f1f00da4dbc2d4863300ba03b48328f0f25da1ac42458d0105160a5482f86030d061b04836423d8c020a4c090809d093233aa11dc23b207211cc18e9059047640e43008057026208f4395923f20ca124424b828b2606417a18ec23b207218040168479104108ee02b8033208a08ec82c831d10464c8483284c11f350c7601687a923d250d45c18f77065a417a11dc02d00ae0c742fd8f9b057a0b0c3af875d23d245dc5c1823b20be170c19693f11eed17ee0199045098208f4832431d80664114303863300ae0c747cd84c120ca04c423e8823209e1eb49638efd0eca3ebc3658fc8863b0c7423e904e863b049401990450c0e18cc01692c71dfa3ebc7e486cb0ebe4b748f4906525be2e0c35d905e806700cc18e84671e3d0c76019831d0783116c81c431da6da0c72019c3c100663c7a1e0c02d02624b3218ed0590bea0c742fd83c11e3d17ee019831d88ca4162019c0331d06416210dd3511b5500ce9ab8f9b00ce00cc7bb803d262604d43cd87f1283640e419693af20be09b42fd8b83052a40a401b821b1f5e0c74a0c906880674e9c83293cd006618bc5c1941520be41a435d940e9207243448f8069035a0264827826d034a240c814491fa08a247c13681b7209e249e2988c30923f36b47e4490d846a4ecc1369029121a3f241b8834b143e244483284c102523e6a488d3a7208a08f478f86b10c4e0474094812f1f363ddc01e88ff20724eac82c93b304da40a44868fc927d61ea48e391e92835243694b81a5209e240e9e98fae91ff01b4109823527aa416404c85f510ae09c40d580611f9108f6098823c8d9b0974154901920124a7c3668f9a91fb186c356847126aa20fc8e385f304ae35bc000802f1fee3c7c12e901910ae402247cc71d20511e9e3909028889b0e24383433b839e0ccca8a4331aaba0a04492833115c20fecab6828105aa092c3d391d5067624945b494a12b790cc61fd956d05020b5412587a706621134a8a83c307aa24945c0444d87f6475434f844c8c1f15340d993990e0511361fd956d05020b5412587a706620ccc0e783c307aa035c055860f23aa0cec492844d15c2519c5c78b9f09ae2e72226cb81171e2da453883e506fe3072198c3fb0e5a3ba48ea828105aa1134ab6833b124a0cc45b447a787f60e9c185830d06661e9a19dc3d9067523d61e5920691db0dfc16245eb87f617aa3f4c2e10fd1232e688947889ef0fac48f4331866213da031c02b00c522f60af8ec0887b00e421e489f88d636ea3a4c2110e911fe62d587f880bf119402f41ef8b4207ba24ec02b27b5013e304804e873737e424e42cb87360b2a2f5d3a50bd51fa61f187e8865305c419446418b9a19021dcc3b925a122761cc958c911f00cca26422b8c0608aa43bc39123051cce2d4947c8dd30f944c143a38b022e4a1d0c2811c190b1677285b0841f0c2c0c3927a83af0dec47a40df81ae47ba05fc3a51401008e36084112b69004616283a300220f54526820f04160ab401180d301be17942eb867f125e083437483f9074202fc35e88d719ad02fe80582bd1f39008e43b892f041e082c1ea82ad015622f405f80d7130a162c39981d702aa008c1c688f290ef24bc43b80bf817e224c17589a090ef22f44a083cf041e082c1ea82ad0156035c4c2858b03b61cce3c19165041e082c1ea82ad01ae261447d8a4d10ee266c39c86e919de0f7c1fa88b50e6521de268897680230b14107820b10ee29348ae83dd002121de1d182c512be223c1d283df10ee083c10582ad015619ec44f820f041622744c288bd11963072447c877113e24bc107820b113a23b4374487791f2223c4968a1110ed223e17382e9111d23e6105820f113a23ec476c3d90021227e49782e711251ba63348013234208346e28df3057e1af44ad43a38746257c162802716bd0e8e16283a3121e227c1f386e911970ddc20288f28dd30f2c105820f113a1ba244fc20b041e2274487820d113e2264202839106ee22941e386708dd323cc04b86e91222238a1d1c8cb0746224c17989a08747083410588ed0cf60e8a476c20b041e545c15683a511d9232e1ee88cb078e23cc4a088e9872241ba465c20f04160f7415680df149a17942eb867f07ba23a447683fb11f20ddc83788ca91f3083433848e9841e476c471489d87ba2272162c2c511d119c6338958691eb0bf493242c599e60b1467b48c587f6491a43ac90323890b160e288ff07160e4447e890d11f24efc3f2916510ea071447f93bf0fca45948b482fd07c233cc46282c511e92316106890f18dd21d60e288ff10ea59842ff892707fe52ec4624cf78bbe17a4202887500321c14a2088fc99e7071447f837706fa23f400c840510e933be106900b057e406a47dc5e50bae083c10582ad11f62932675c0332426) (q (ReplayFast.packedGroup 6 0x4022019c03b1fee182401993df208900ce02f83c080530014804805f207200a4814804b08c2411480c80331fee18249be404b800a402414a802920520014804805700be40e4017941104d23ebc80c80850ebe1d748e391771ace20d4834906527024d8c7bb8d1720bd00a6002900900ae017c81c802f00964a4c014404b80be11cc81c4029800a402402f9039005e01547cd80291f92155480c4029800a402402b805f207200bc02a807d00a6411435180830eba1db47cd803b1fee4a5c03b904f00963ebc01485c310524062025c20b000a40240258149004a026c80c82bd06c101560299045000a40242609065106a4062029c0052012015c02f9039005e014c40287670109014e002821280770d7c002c05f207200141328f1f08e6017c81c800504ca3c7c01782632052406412f8ff700761d7c8f48b83058e502482f828b0b8e41a201dc03b1f5e017c81c800504ca3c7c017901904be3fdc10682c31ab23e6c7e4871b11d63dda01dc05f207200141328f1f04c640a412f8ff7007611cc4264005800a3c7c80c80530be2573a029c00500763c7c02f8663207100ee78f8131203100166f5849d1fee014c00290191f363ddc091805f2072126404e8601052633aa002c0531eee37ac24e8ff70c6a4ac401d8faf273a4064832829300be40e401c812f0d620014822936f032a3f240a2929d20d213f43d04053807a014c09a8fd280a700f403589070c6a4ac41fd803b00a641cc18f405380be40e46f5849d1fee18d4958803b1f5e47e48149455208a116c0d693d3209d00ee01d850500a63c7c0d9936f209e06944a4405380be40e46f5807d005e11cc0298fc900aa01d47fb8063287201c483486a30bfa02043af91c70872125c24c905f06ce3dda03ac0531f9201d4814805500be40e4239802f0c6a37ac6f6812d1eee011410f8f9b273a573c71682cf203241941ad8131260e077c91f9045051601e493f421f80be40e4239802f0c6a049c041875f238e087c82f876920d901d602f90390c0211cc01782551ab241a43af91c723d2087c90f905f0516171a029c635041a017c81c8deb029201d4747806305723fdc0298f9b0e3640642e28f7680a7017c81c8473005e014c093812d010a3ddc3ae80450eda4c2401242558f3a356201dc05f207200ecae789071af201ac8228f1f08c2112a01dc53304aa017c81c853328223fdc300803b23f23f2431a8deb1bda015423985f51f3638b4167901906b6223c0988083247e3ddc3af828b013e01140ef82cc8beb049c076805f207211cc03e85fa8a67017c81c85331e3e17d4351866388e617ee09f89de8beb14cc78f95cf203217c602f903908e604c467845c7935241b2225cf1f00b2017c81c802f0d46112c0414533834a01ac483863525620fec9f3836f007e0834035863525620c2c01283b7120e0fec6f58ded1fa60efca6244ab84d60a5210cc71f20d1017e02f821926164162251c04d1f990a5611e8ff68433017ca0c90690e3a0864814805f283241a42f8804d094612ac11e900904c2406478f802d0e9a205c248905f17061ad414a879f23d2212441f866f0b8e192a255c4a306be098423f8f1e8947128c78f847f1719128e0d8805e86bf08f4804425583623c7a11dc5cf0885017e02f90188427440480441218da241a202fc05f043101fe23f8d0c80bf017c7cd807f20b23ebc01b823b0426417c090883f23d250d41968f76824341642518f1f20b211fc260812084273c7c019900920b200dc10986b517061e8c8f48765107e11fc6b08d590c363f24832939d285e512211dd0590bea08ec3cf91e9109220fc12a905f0d6a0a541af84a390be41121afd05f0086130483292eb0922110212ac5f50c1a36ac2999044847750d44068b831eee0a2c82f84a9253d0486832861b0d5e358202fd4231fee00cc804807f20b23ebc01b805f05720b04832812120be08ec78f812504a908ee03f9059248608ec814425580fe4164a118ff71f5e00dc5c187a30eca1ad4019900905861b2c91b84811f9241146b1904e8243508c7fb8033201201fc82c8faf006e017c16090650c760ae42fa860d065a3ddc090809d286a0a4c67587a309221d94221800b008609548ee8f1f04f21b2c1af8fc880bf017c78f81250946417c1968f770d723ce2251c6b5063b2e0c14a8cec80bf00cc8048043063a3ddc196805f20be411435a8b83052a1e7c9a187c320d20bd408e96b111f10c762fa8121013a3ce41498ceb0d6a12449a9905e80bf0cb482f8b830f36489c02f4257836e40a203fc07f0433508c7fb407f9f5e08f48049019006e181c9788f1f026238e41319029063610fc97c849100923ddc14982190f3e1e8c3b5876500fd08f6019901884774a9c38e9068806700cc822823b1e3e08f481c93d520b21ae412b8f9b0982419415f831d023a04d468a8f76863b08f481c823b1e3e00cc82282571f36130483293d520b2010c0368213046a224447f847b209d095e11d8f1f0066411411e903927aa416435c82bd26423ce409487ab1eee1f0c19682f5052a417a11ec23d1f3600cc82285fb047a3e6c11d8f1f0c4e1ac412b88eb1eee00f409a93ab1206416212bc6b104ae08f47cd8033208a08ec78f8deb1bda11c42379059209e18cc9b78efd0a2a3f2425f80611a020a2c14a829320be3ddc255929e84af) (ReplayFast.packedGroup 6 0x539a17bc3bf05ed0f062cf842708461bcc28883bfa38221acb26439b8d2e1f921b4c2250c9e09e21b3c7bd14910b5616a8b5482670f9c13e83c902650d8614083a706160abc8cf804700450d7e1fd824105ae19c41db83771fad0d6eb118cc2867745a48b28874866708849574331884a109c3e4427f840e0a3c13f431f87f6527217bc5530aa21bcc288407d80e6218a03ac07500f90b3e0b3825a832f169c0cb9202859b16b4243859102920b341da83ad2406006c0f242cd83963b6c2be42c78cf646e2161c33f1aaa070a0f3c3dd03cd00a62d293308023004401442c180220cea14ac0110e350a4e008868c84cf00443e04261802239da12fc0111d49096e0088d8284af00446cf401b8022006a12ac0111b51090e0088640847b004436a4237802218a210fc0110c49086e0088614843300442fc41978022065a109c0110bed084600885ee841b00442f6419d80220672105c0110b99078e008857883bf00442b841c5802215ba0a4c01109590436008810c825b00441cd4123802210da090c0110869026e008841e810b004420b408180220cca02cc0110875009600882368047004401240218d521acc869401f83c2078c1d280198ac2480a008c8f300320084008805911e60064011801f00fd004647980190046008400f801100ff16bc879406387e245c2008c01f041a004414585ff00c621e417193751239018e040889280b3007c008890f12be0b844974023933623cc00c80210b1e008c1d281e500b206d49a54059841a082c13781b32695008e2d3820d0416480c92f8ff1035a09ba010c8f3003201644798019003e08344af88e312820f1c1bf95bd0b4219c43f2944f125e45a434588d72389007e0e286e3038a0a2c00883d5149a372480d80231155006647985e50bbe175c10685e9041600640e283d5051629340088dc9203622ac5af83f9082209c436088fb24c200847fd892e8033006400f895e8033257c031801911e601fc2028893010243ca03fc377072201fc44c88b9114a166c1e384090fd61f8c3fe88b080ff01fc1c88377010a24fc17e8727131502161e5807f06ee2f5c204407f87162542031c07f00c5020e37b80008033020c00c83e7038a0fb44a24019838a00641f3887907e60fc4467890f1239020e47983e701060fcc1f888cf2b962472041c3df23a50206176801080ff177c10685e904220ff4aac8ba080fb1cc47b640798a8e20e203bc0d5246501d63988d7480af45948b485a100ae07c2035c6f50001018e2ef85e90e0a22d4000405f8de6000202cc3db11d1015ea5e8d3280ab08946fa4053848657a2025d2fb06d100ee114862a806b09dc0208270800b016c04e876e8003001482c805f207211c4000402f9cea480a000d06d00023c7c02f9039000a416402585f3005e419430d864b10861d9403f9018805f017c81c80011e3e00bc01a91c7000a41649bb905f009600ec82284c10d7a1a8c09f8a388097001482c86b9203100ee80c800520b2017c81c80011e3e17cc6d5805910861d9433b4035a03220fc3af805f2072000478f802f000a41642f9931d058641947cd84c11b564112000c05f2072001482c85f3006a411480c8001107e36aa000c05f207200ec0009009009606cc7d791c723d2359c834825700d6001482c8deb24163fdc02086132c423b62025c001201200d48229019000a416430f805f207209747fb825b20be0984814871d20d2012c41f885e8097471c8f48d6f058e124414592ac8077001482c80012012413c01d82610f4d00ee827800520b200d449381ab0f4d00d6000900910ce00d4290803b25f635e40258ff700825aac0db810b06622694116404b806a0004804803b03663ebc6bc92fb10ce14840db902927ce501a01dc0350a6e40640009009000a416402f903904ba09847fb902900763ddc35c804b20ca13047cd812900a6202c27384970e3a41b4090905e80a7001482c91e9241606cc7d7404b800a416435c805f2072186c98e88fd2756210424a8f9b0f86201c09482c105ee39c4275403b80be23ac81c4035a09e00d4000900904c240a4002872120b100d680c904f006a000480488670a0a4724035820d00be40e400290590be637ac6f692fb1af20d141fd8099032a26940858fc90a5e3e6c02d84f125de00947d783bf288d00d6002905900be40e401e803f00823ddc7d78ff709f2248a019c30b2a4500a601f81a5004a05342974001a0320004822800520b2017c81c85f30435000611e8ff72032001482c862100be40e40148f9b09820004832803b0d5e00ca014c05f207200146d09058800308f47fb802920be406400290590c42017c81c85f30982419442b86af263a000441e91b522ee124436680339b4e3dda014c23d1fee082c00290590c42017c81c85f30052192c41f883d238e45dc01a8f770066411401d8267203240a499084471f363f2438d81ad1f5e1fbc827403b800a416402f90391f1a04d480c8da11f3500ce02f9039000a416431085f3279600a600290590d6a4062002c00520120a540148f1f0096413c0db80291e3e012c82781ad1f9200cc01d8005201240a41b88b6a8097014c7d794110095014e0148f1f00764f848228033000a402402f903922021ffc8e39359092e126482f884b1eed012e814803b28720862019c033007700a478f80050956)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c1c309800080a7014c02c45ef900217ba310c3dd2be1187e33e86e08c37031c2b182130422054a2f9d3411aca239a2f8c5f10be515c637a8bc6859b16b41008591059a4d9c2b8870e8c2b5764aed46138dea35da300c16d01b211421cdc3e70736102ca1383cb17da0e8456440e181c217ba2ffc66b0fd10d7e34f835e8bf71cb48f945f9844245722fbc153004517d66548d7a84ff0bcc39e901a817f02fc13f4005817e0012004c0bf001117ce05f87de8be302fc3a945ef9ae6205c8f245ed804e12fa089c3ff039a19ec1ec82811bf24f8c7108ee901ba048408988c68bd312349c145e58d16513a2efc4d91dce33022ebd43300d701ac64245cd9d6a04bc5c545cb89c633422e3cb39185649e466845c5aaee20aa0cbc58f1e4a079402283fd032e027c951436182460d8200cd34f230254340b78563018e084400c83af02a6084a2e1c3f5070e28f22bcc3e705d2456c6ce4571819208422afd5510f0a20b43fe435387e607248b4916506a61f6221bc30507063f5a035c70700d5109e12d95ee884b48149df413b812e04ea211c097037d105e308843e873f14dc24c40bf882e0e7c2cc80bf0b0a109c2129569038e4e3c29b879110d2108c6a984372a224714a498d330d1615e220bc55f0ae20e7c2cc80bf0b0a109c2129569038e4e3c29b879110d22344a888417238a524c699868b12b215e607681770dda12622b8c39f0b3202fc2c28427084a55a40e3938f0fce21a42bc455f8abe0e7c2cc80bf0b0a109c2129569038e4e3c3f388690ae215e61e583e724721c642044571873e21ec26f89548abf0e7c2cc80bf0b0a109c21295690abe1e3443485ad1102042450083df0e6e1a2c265848d0422024409c80ab019e5a8411789008abf02fc1cf8585038e109c21285990abd15be05588e08aab0f2c0bf859f12e515462778e54893b0f8cadd40bf817e0e7a21cc0952b1e023c01140bf887202fa24cd54f1bf9036e06480db0045120622a856a8873151c4c844378a8e236a211c5410845105e2138425039251dc20b44238a8e262220bc3f3082d0f0604f81bb20f200f401142f782de094ca86825b0326022c0dd41998332556c0b6816708950b3608782cc8333063caac955b003e0ebc1d2810103ca583c12d40bf817e0e7c17b8999132216040cc88e51aa6258217bc39f0806166417b8427084a26442c0938f0e7e37ba198c4552665066621384250392166c9c7416b89e206640b5907e817f02fc1e0889b06624e4445343c1817e0f040f58498878302fc17b88bb0b0222ca05fc3c1017e10da198c59d084e108c198443785ee22544c384d9133910860c3819104b502fe1e0843705ee02fcb09899c817f0bdc2108427084602fc0aa816d02ce23944ce8991090214044a9881110321bf4b0240bf91ca02fc06680c1087102fe05f81e088730844440443787820e7c21c85810b0625f21e0c3c129fe10da225c10108951206aae841f089703ec0114437889625821e0c39f0b2e0f044728991112a4eb42c091571286244c1e6939112a610dc4b082ed2ccd10de10083f903bd07e61ff810d03f1107e0809556873f267417bc49d05ee12041cf8589117e2664133841e873f12044cc82f70a7a15441cf84368933226c21cc1c90aa10cc61f686fd08710bde240898905ee25b419888da883f25e4472833187e6126217bc2f7083e0cc44ab42f78662255c2aa82f68aa7192439142f78aa6071c211897911ca150c17b85508aab154c37983f9195a00022a9c481131115462138423084a1674379881a89031534240453381da35ea240c481093b0cc44b0448192f2154c210849d0922120439c86490a6615244c84481a0a240ec8fd844120b6010c2408f20893b16fc39c849d24da1ce44b486490a6615444b445338842108c29945538b7e1ce44d14331866225e41f3849913310cc6198854d24d90cc619889868aa315244be4417882e140e2858d32893b49b44c044998a8610da198c9790662126424e844b2c02266224ec4d511290cc624c849d0a92140c43f85a722f6251c1f3833106fa25349a588ae8a07152429e960112dd127624c896d093a22242a196011311127626a896c893312744c88499084a109c28181c90b0e16843ee87e50a9256f4a98893a8933140c24c8549115d140e2a488d48933161c19885a1093112764c8844b0b0e0cc44cc88e5292216842c78499117d0d160bb888086630cc424e4083868a020a256c7070001127629b854d093a169c8bd87070002112c37a894a893b112c46f43c5888210fc0059364866316840e483e70a6e12b42488421084e172c21184250aa2163c24e87dd06621f9440888690f2254448e285030a0205542a6929b03ca50dc1e2902d0816214c4338ffe8aa315442c58587116515462d081c9084e10943ee83310fca20444348d330a6e1084213844b0a9a140c45b84ff0e2624c2299d02f20924b7c81e45038a6e15342258988895b134c4bc44ab82ce084a24ec587132112661e583e50392109c21287db0fba105c3f5878302ee561c0ec83770f01125617991e088970f9c21b44478dbe140a041c707010510de2138423086d10ee3798439a87e52b221bc6f3295a1674a1f44358f92567a20fc267117d106e39c841a882f072421384250abe1e640f844058b1e16e21dfd1690f2e1f9443795870e32) (ReplayFast.packedGroup 6 0x31f2398c4e31999187e398840b07c20f8c2a38c04822b00dc08a88070fbe20ac3b585a90c3e19ec3f482810d3e37e499893a31c9a4574229865704d6047a3f4c7ef151d187e2d7921b22ca1fa43a18df1230e592c15ad4ab138d045640387df10661fb441591650ed600dc3ff81132c9652ac402410f821e04541ec8253046e008c11480dd1d360ce415a83090c3d1fa63f48acc900f00dcb4447ff8b5e00dc0ff87ff1d7d201691c86ed151e0b9c1cb83772ac6492455347ff85e61fc61738a8c8fdf20ac8b487b314bd1fa648a8a8e8fbf00dcb528ac4865f0b9c19747c38a8e0b123d6c5850b022aaa3d5c15f0eb11e8630486508f3b0b9c613476b8f3a00dcb2587ab0ed6582c68d479d806e592c3ce87a12c164f5a3cec79d249a00dc3d687c189be323a3d6c5af0e7e1a2452987ad06fe41ac36f896b15891eb6b258a9f07962ff42cc83e705ce481a3d5c4df191e2cac2e68ab68f5316bc1adc4d906b51e9e8b491650f47471489e95108f3b00dc3ce96712c161e8c3b589d30b3616c23d1c79d006e3b5451d87a10fce137450c8a09145a0f8cac847a18f0a26f45229551143512e625c94208f3f26ccaa88a0e8f3b4ea4344906b09c6137c62586df195d11e63ce847908be3a2223cd03f08f23c523ced02d206211b4789479ba8460ac23ccc3a527751de6097901a8edf073ca1e46d5808601340dd40cb8daa032c011476b93a620cc3f68a2f07ca564450d473185e60b9c3984769a50a311233ec547144505ae1f3882b1d6e20ca01bc16b0b5e1cfc01b91572caa582caad85990b6220ac8b4916513a634cca8894930dda1a2c0bb87650cfa0e144d2830506e2198c6bc93328ecf158c9f24765aac628a20b5c0ed0b5e1cfc01b816b0cf91d7eb528a4482d700dc8ab96552c1605ac3aec5990b6220ac8b491c513a519f6344924120d519d633e867500491b5636a80228ea7160452247318a8e309a395c3e707e22ffa38dc14909e21b8e25f856a8dab08e49b544578aca02a2124c4570492190a368d56318711b3627786da8d9712fc29a44cf899e15aa34bc0c70629157614091950aba492c365455d87220884047855c8cef0f1caea433190661fb4ac8431583261a5a06cc0c701b1079e34f95d0806f00dc2cd91570b5e18840f3918104a6543439f96130ac21594063802308aa1b34a84853719c9079e31083dd006e166c8ab8677062a15fc2c0858303ce079462780c702ce0f1c1bf95bd0046513c3f281930d1645a48b291c51a6603b43768330862b00dc33b83f30b3616bc39f868920d616a436685372a9a16c4b3991fd0f1e03b441986ed0d1605dc3f693330a2a1bb418a871311b2571c1cb46cda2ae5a4482846cb818e008a33bd15709b232520c0d56318d9058e2a38b1c806f19dc310915703a616bc28286cb161e05bc129950d0e7e3ec4063802300a2064c7e5814503021dfc3bc8163006e00e47fc91eb20751b2e8ab8b212b7a1fac3f196a509b22cb20b5d1572c2655641ef955b031e16ac310816b230205bca868563018e0f04011853700e638f4b3946b583265292351c4550a611a5e0c480228d1b1b7c341d4db0dea0deca3d419f8312059c0de409b82d64d3c1068149033e026c11c85e88cef1884337d559075e556c0c7810f042612aca91466387ba337203cc3ef01e201e2325c3f7147918a69fd94f88bd7005c22c45df8f6a227210bd2051a35036606c8022842b085410b85f08b971f8c3fe45c783060d0e1a18008822f0f9c2c287ae821b291c08b810d0b962fb41788cd117320e4c2e382e318560fdc5cc8393147a2b241788cd12aaa177c59c83f31dfd172e08683d5272e01aa2e3d2a9199d043608b8a4719420bb41738bed18562e64086806b290a0fec12088ef167115b6a77897e821b333c6508117148e0b9c61582ed17da07fc59c864b021a2b2224ac39325510e8637a8c6887371bd464142db85fa0dec39341f98dea2db2086c12f1d6900be1ff828107ba188401781f9021a08442b6916c805f06140b3802e822f0b6c1d0811725520e24035411787420b6c08b8a471942125459c8bed0b8e30ac65b839b09aa33022e3c5a1132d125631482da8743334452384e1196d0b6e08b8bed148e333c1d085cb0b8e2b24aaa878322d2459424a83f70bbe2ce48e280ed0d3e0b6c1db94db110a321224acbed159255543c1916918561ecc24a8b388b8f0e84216806a892b4e4403543a1999e045c5f68ca107ce509c3f587e32d4a332208bc3a1022e0f5424a87390f2a01aa24ac11707aa171ca908b98822f0e845238ca1092a198c61580531592493459c898f07363302029c0590c42005c34f811700a617aca2846638c522ce42d08e1d22d21f9433195312b7a317224acca10742291c66885c707ce19bc56483cb092a102c66087e503fe1a5c59c466fa2ae136c66045c78742291c2e38629a90a01aa1d0ca47199e172c1d0862907ee0a042ef8b390b3257043374671879e076a314c3a1199e291c61586291672166c3d991690cdf20ac3fe8cc88c5356bc5cc43a18b96333c5238ca10c52493459c84d919820e845648b8b1d6918a63148ca08cc72b241e589088c9713648ab8cc08c5330ac1f18ccf0c5233048ab8ac90b0a0f2c2cc8641acbe481a314cccf09b2291a2e5cccf0b96291a312c5d32699068e03481a28c27)) (q (ReplayFast.packedGroup 6 0xf241e38bb6915f2f5c9df429f8cd60bbc14f439d87920f1c4f7429f879257f41ce829e915716bcadf48a782b6055c00242458d3a0912452c3fb249d228e4d380bd138122760859450913703f40818022861b00ac18648998bce29da44ac3c9149d224e08595929123042c34f9450911f042c34f95430ae9222609e813f007a03a2442c20b0d890a7e6be80bd053d024e049827290ff134426c89f490f70fc486e4879aac631e243ad563179521ce05a966490bf19ac5794857a4ee41f2429c853016602d45394853924226b2426c3c917c5212e59784dd1645212655d84dd156521160e795ea8aab0fac2aa4427801e109a255c16d09551dae01c9300891f123c08e876a90870f64a6f46638722198a3fdc5390ff5020e2828082822b0f1c08a4841806e043241fc281124917f61fd8928887b17f421e483d84d64f8241ac3e512e509861ec826090630f2c55e48218b0a0f2c162439f8b3621a43c8882d1a665444a4991c50b621bb4345817701da0e7a387c27d0e1d206e15e909a90230df4a6d9159101b0f2442247a9810246523c5c08102791c3e1e881c705fa1e2a247c48f182a0bc45d1448f85d60b8c5e94457a2da0ec422b870e8513123c144476b85e633641768bac8eab0fdc14084810ad61fa46c8430d85020c3231dc2810c763902065c6330a5500de01b83d5272e032c6a985990ea616a4b0585b1105645a48b289d30f46462a36dc0410db51c2e6ad91348db700fc6e9939a8d1f1a3c73d461f87aa53820cdca4b2a26274a06ed1eb1a6e0aba065c0370196527c30f80cb006e0f5436d95ab0336019c06e93111d0255ea0cdc61f03351b6e06595c88bc758842f1461f806e032ca3245f38e5a048c77445758d8e1b14264860308a6195a1b0c70b0a610b1e327802481bb482440840cb806e0f5406582812a160d8441882c70cf6037415785f301961a7c418430d84960c3432383c286c3032c1b088c1006d0d8601b80cb06c216bc2ba861e8c7708c435e82ae8aeb0f54a9091a52a160a041fb85750b521cec34f88e725f638c429a81af0a55187e1ea952124d6369431d92b10ccd0d860098c490cd24d82186c30d049a0d822f4c6df166d146e301957489df158495c435b876e054c11c40cb8196137c5c643338ba646aa112c54b2ac5066e01b83d50cce16a4075803d01320054034806d0dca4cf491488732b65032e01b83d5103610541fc83b1075e16a406588310336019c98892730cf21af436091952506114c12184ef0d121b6c28f865a833700dc1ea881b082a0fe406585a90b5e4d1c939807100e6208c998835a8197066c01b83d5103610541fa83b1075e20c433380cb044236348ae83390c161af419981b30931032e01b83d5103610541d88667044a20c40cd83af011e146c06593b50d12548c35f81b30cb5146e333808f006e0f5440d8415076208940cd85a907ea0ed41d785af0c3e06cca9180230bd21234a87851b098d187e333808f006e0f5440d841507620894418819b103600dc1ea841507ea1dac30f83b50b5e16a4075922908a6090c277880d033e0362112c22324dd066e01b83d5103610541fc88310336594c3aa806f104219ec3d4419b806e0f5440d8415075e199c0d294cd006e206c41883d5082a0fd40cd8315091a0ec4a8781930312032c2f483b50b5e50dc34482248e1713bc38246179ba64652199d59d0e1619341994285876e0a141b786ff0049146e28d851523a22d8c40642259bfa20d435e86bf044a185a41ac5a91bfa2034277820a833756dc5b191d1114500ce0cd80329053472c19f47a184ee1e84137482384ee09bc304907c904308e412f41259f32405c0928f1c90370e4c01b4811a4e60ab2406c59301c642ac98f42b3ab060aca405c4530c5e4b8a403c04324c5201614083d5295246e23ffc5cf26fd1fbe2bb85748fd313045a947c19d52413427e902e8ed7474412c853084a34744a8d94b504a2549c91d4765902e478a3aec52126791a8e939806f0d4515d62ba95d70785187e327941e822b0f3c5584037806e28bc01b87c0821f319c632843318c500deb37876b006e37cc6f891870c3d015eb058764806f015c08a8537006e043cb38876b0fd219ec3f785990eba16c4076882b276a4594345951113a51fbe12983d92ab2556c1d8918902911fa60878a3f09a228ea02bca31022a14dc01b810f2ce21dac1ec85a9090e187c18295610b321d742d880ed1056094c1c289d307ca542402b84551af221dc065461f822a14dc01b810f2ce21d9208ad66f20a2582c087c5af0c3e1fbc087867b0e7e55ca087c10f0fd204523f7c5af021e486c30f81150b9a0f2c3b587431be2461c1f38b370fde102c17993bf162d1fbe3f587e32d491fa62e687df89b22cc230fc10f022a17341e5876b07b2187c1978afb277e2bd45688305070608846c683390dba05548aa87870f0a20544168dc30ab315643fe412f8b5e3afa087c10f249a043c08a861f2ac216bc39f83cb0b0a0f9c20587df1c9a1a2c3f4812f2d411fa63c1916511e11f7e1e583e708160b9c26c93bf18051de6a6d8c7e8c3f16bc39f81150b0a1f9c3c287792d41043e0ff8a31022a0f2cab083e7021e20cc3f6840b08120bcc173837d1811043eab0811507961614087861f1a35043e3b587e522ca5a943ef8ba5070a043a3efc4e329b6) (q (ReplayFast.packedGroup 6 0x21a443587b1238216b48bd8707143a27741c88a2b0b5a13b4a7984350a2205dc1a38351090611240fd9211213107ae129818f2ab208341d783a510ee27720f1c01907e2078c0f5884083c70fc400c81e3021a07ae2c2899a83c700641f8858504a6063c102839103d60ff4aae8ecf03c608dc37680952a0259ca0f5c1eb18ce2f34a6d840d2aa907ae2cc81eb104a2372102c18f003216bc5aa82110e7e3f841028b788423063c1fe955d070a5a646c9420587e216642c28251212207ac1aa88d283d72f042a3955280334fd400c41398a8e2aaa00ccab1003205bc702856122f616bc39f813902e722d40864139aa1a4eb40b783db03d614140c795592ab619bc1d7929f02e621dc0238b5520e23cc47db8fe1217e08145bc843316ed040608685410b0a22ca03fc101027208445fb85830426580403f42138ebe2fe2108c40f00fd04e6080807f02721614108418b8a8222ca0c2c1090b5a280444083a5030a062c12d842708ae084a09cc109110206140c581392bf6096c531421182122204afd818503161e2c09c80ab2d421e143f39685168104e650083b1110204e4a62877e81bf035c33d886101bd040603f810101f65804309410180fe24ec08080fb0422580411442118796084407d85990af2580438389f50001084607d840f04220404b00841f12760424afd8a60883f0b844088aa50de626745328097023d08a638384030b5e1cfc1148a8114ee1bcc1be866d14c108a64088aa68423084438380010dea1bcc63b8919127615c2108c229042103ee1fe83052aba0e140c69281083e03ea4cec70721bd08461089559031e26740b883af074a0c0c29b837712d527d6379839a91a30b8446849a185c20ba45f9422987b20844aac80cf045236ba207d601021216b4440818b081d04068c0950d019a0304080499d842205c4108818f012206ea207c6e5262a4bb203fc07f081e282a03fc40f00fe21042a083e70de659cc4cbc581185101fe5d782ed00fd1d7e4d09618881f1d7c50d875f081e2674420440f8ebe265c3af8a9f0b0a103c5df49a1934220aa4d5d67111ea481c1e489aa93bf150408649ad807a49fa4d1c10d13375864ad1882a8ebf1d7c4d193ad2722595402b475f93460f8c4de875f1082165c2a0882106ee266a3afc9fd2d0a1fac3f1875e93470b9c03fc40300fd26868b289928dfb1bf469694631255267617383e3133a265c54f499d8b2e23d429c8c58933759c442083e3133659cc29f8a3a93371bb437e8ecf145126666968a22932f13641668c5293233d8cb259206931f166417383e307925a1490387e509b214e48b28d2d18e9262e1e4857891eb161447a48238482025ca32952107520e4c1fb882305ad17de04881b10bed262639d95f68c4b189427a4987830e56b24c2c3fb1de526066a6897d88de11ec23e8f3a92f35764881491f8732008a1b1c36306d50b665be891f17350676085819d05b10a161d883b707160daa127c3b1070a06541298d93050a093c11c49778322061c04049738b520c5429a421b8486082cb3a407b84a601ec045808080f7030c129831504a201ec0404211aab6094c22541018422158c2b0920303f60ebc080844b0436054a3bfc09104211bbe05595388cdb0e4488243038372060e04b94a2828f051c1f985a12c9a1cd40c186ef06061dfa05dc66d017510a634f842892df03f4ab3496d874e306a4b4d4ef126125862a48c8c8f5716243d548fd8ede095a406c3cd11fa20324afc2e116b5256e43d886892b3025c8be495787a254624aac141011a095a4a9c28f0fb115bea6c856f05351d6e45e875b116d25460a2815d0009171e0ac85c692970dfc5b2428389260a0c49141eda58247fc0f649458de651ec96745f18e0e320400040bb817617c207dc0fb012e248c0dc46a1839245943ec8d330dde1a82465c281128a232a4a3c385125124ee49d8109019e024409b41078502041a4a2c3dd0c42034c0f0813b02ce226a4a1c0d307ba07840b386210656250609b8399127f0414011493b940222041d881850316084404094c4925f0f9c99448b7879e566a43ed469295e22f2083c87d12ea0ffc0838185031622dc040813a924f0904ac7883f0716249a496c08b004524a61828d24924f040c07e8b63004501ee082807a924705a40b8802292430e2caca461784420e4430b491f85d22d6a1ccc28329890d661ac8399106915561be8554923b13b429e84468413081c10487d8922722f4a57946a8ea3459c0f640098ea20022488c88102122d64487d345262a4cf2486c081278e05022a9d64d0de6150c43587570aa51f6e0e4859f0a7a13b43ed49078b0e20ba046c1050119241637a837b11e60bf4a45490380fa132a480c6310e12195a47fc3e70f061e1419d8eea91d34b3c474443589da10d247ec55b0fc904ce170837905fa04ca47dcd4b2b7923e670894e691e70f3ca5348eb85d2406a474d493238a34cc0a280f50dea171a2b6c6f50ad92396358905489f30d7448284f91fb2142c85e48e38d72416a470d62715ae2d1a151c2a31ba5237e3228e0091b71cf483048d9944202c45e148d7891e27fa46ac38326b523461748a8287030e049c647dba97e1f6a467c2871149231e1db83a9067922fe37e967291771a2c9a248b98d361b1a45bc10727de21f245ac70700bd22ce37995c49163) (ReplayFast.packedGroup 6 0x50cc06685830452093e4d188748453166c13e82291afa0f443c1878506a620b43fe8c7e8453160c15a40578b061364a198056844b470c6be411fa866089203dc253023e0244045809700f508962c18224828f01fc1c785af26bd01e603f838f0ae2093c03c8147019a50cc114965713e621e2114d15f07620ebc1c780cd1d02094c1f783d312a2592c0f880ed107214dc7cf82571256047ca628923294507c609f813d0116095a0a3c571049e051c114965703e108a68c0857f03e328fcb489160828f4eb4b2580370b52051c398839f0f0a268caaa960a828f592c4de94ab22c101e603f824f0ae201e40a38cc5071e03340a3965703e1051e12983ef0c82096c1c780cd2c9608a41298641125616bc39d865920b6051c2a3847b170908a636c822884b7094c49585af0e76196482d86ad0d66419caf0906083e327cc34741478b3616c45a8882d0f0a20ac8b483d1045e076405581f0819b094c0b7950d0182033412d8315011606e203cc07f049e00642b8841900f216142c0967124f22b0a03cc66d006e0fbc2cd81c91062213403c89fb0a8e1ff413e83d12ac620e43c7882b0fb203d48b28146909b1b648b089ba9063151c3474419806e16bc8c093ad0aca543474b8dfd256a49dc39d86e108311cc62cd899d0b6119b63988a4309ba28ca127c07f0032093a320c0d702820e64249c0911259093e12784932c4a50cc58996112ac5124e1c7825307a6124c74084150762047c048808b0046095ca6242259632089459544938b5e1ceca328adf09ba2b6214ac2950381093e59893ad116600dc4e98af314be55543c28e9327ad01fe03f810d0ae2006412789e51672166c2498ac907960f8c2c1965f12c5124e6888bed07c6160c1e482e10c81093e03f8493198101ee03d891e80ff23744f2857100fe16bc418884d11d6210439f85830cda151ca558995049e2e4a4cac56d18fd19b61f7883901da19b412785750d1639ea336c3ef0cda271a127c385060a0f641298221012e0da443b824e91d723ac2a58547295624645ec48eb8b36160c2d888330fda5a1447583cb09a229ea475c583025d21364ca825311d6160c26c96092c1604ba418c8dd13ca15c4249884d0ae227ccb2b8831025d27ce2a3854b194d21364ca816f07de166c129884d2c26242451f82f72a1a14dc12d82c50116064c1bb81b893cb124c64a89a189a2323a4cacd111081237600c849311b923ae8c0950d04b6041422a933c91bb2cc43b2c4d11655124e47588dd00fe1d949d6810d132a3324564849317da19ec06b8ec317311d964758ca080ef164403b80d50ec923ae46e807f0ae226849d688eb0b5227fc4f987a310e21fb44f249ffac963d8c09749f3a2d21f944f2d6851347151c5f549a191ba16a42cd967d133a20942d8499d8f4e20aa4cbc09f0045262e3fe8c9c92a30ec41d294891081237603f857100322372495c09712a923764758e9311b923ae06f884091bb4eb4590859907c626441708af291a7151c5764895a40e23d444a48b38b0a160452d47d393162a023d8c581166d1bbeb10940e8bff035c158412f87de258a03fc5710bfe006403f812f0dde1ec43e988618a8e33323e9c3ef159a161433647b18f6213744f247b185d20fbc2cd88f50f53137455b46ef994a2094377477f81fe131a377c5711562161434746d98a8e2b0a336c3cb12c519862c28acc8bff00642b88b21167a16bc3a288ea825f344409745c78b52547a097c12f0b8e3284a8693ad015633445f685ff1981171e2cd85c704a605bca8693ad05ee584c06680c104b614dc18a808b0b6206e441983770fda26841cb45c784a605bca8680cd0182096c18a808b03720e445c0412f825e34442e382e905c22bc22e3cb1f05ca2b9a03fc5af021a00dc03f4571817e2ff21d0c05b0741124e1f285850b36151c3fe954d10421e3c416805b06fa1e141d044278b0a107e3b1961883e305540f8440d860a0f6c0b7950d08420c0a1a3c58507ca166c415882d22d21e148a981f322aa2544b5040bf803202fc57f859b2866302ca6d886f0fc61ff46144251aac6302a0f8c38f07a607c40f9817701da06e4181808b01220edc9b5862a817f0d1c05f41798b3645a468e915303e623343ac817904a10ff63c187190fa502fe00c80bf07fa305c61583e5133615fc2c29181151d0ff657b8afd07ce266c2c08afa817f00642828aff0b36305c1f283fd151e16141e588f5104216c4aa6878f105620b402d878522aa5a840a28031013a47f405f86a087fb0f942cd825302de0ff4a868d11132e0304066825b175e0c5404583c903720ddc16243fd806e282c5d783c905da265c37541fb8b0a07ea1d0c3d1045e02b40ec80310b8d0d463b18c18868f151c61440bf8cc202fa127c24f09261ea2128c031000908a6b03940b1071084e1e482ef0b021baa102ca7305de2a3203fc8d71d7d006600c807f040a2fd46a98211a722184a102d3f5182d07ee2c08a8883c71bbc0ee401983c6272c00c807f1889078e0f18019143507ae36c831083c7006426f8c4c81f738d49a3401980fe00644e580fb0212580444095fb02ee04041f885990e6a21ac8e08b7b12562de2080c6f30741006603f801903c6354c08041e3803216141f881e3006e268a0f1c1e307e2166400c8585038e27cc1e8827d03d604343798541259e)))) (q (q (ReplayFast.packedGroup 6 0x346c37685370ff20704048844a8eb725645c3470f8cee301cb428bc68d43272c0ff96012bf21a845568a8b15022044552422783fe57e46078c67044e4b6a37ec9cb15551be61bc892e85bb272c03582dd0df207fc50096012bf20f7c6498bcf18221c3c63446f980323b5462042dd838e165c29c84ed03e2057cafc888102ee1bf46328bc128d61e0c3c387dd102a0b72350c109110205dc37e95fb14c919f69c88a2312b6266217dc37b05f50bde17e82f6881b1b7c1bd894485ef0dec3ad4227979a21ec633420591a208120f8c1ff0031040e05481f1020605ee12b94eb004502fe0bf86fc80130fbc3c7817b107203cc00495c480d70c4c035801900ae165c11387b10a0a59e405f85b0844f089c75d964a851f03c49b440bf9056459496780be80131be40044227862601ac02b80bf03d30fbc4cd4181acf629ba07ec391060a0904ac7939f044e008c07e8e08824f0f6c1c8818100564e32064c82b22ca2c646968b3880d70a3c06491810ac21594a7b828f019201ac0ff816f1d22212c26b8b3c819307fc035828f02de0f6c093839105ee2c640ff806b01923a4c57983e103d21ec468d41e990661fb44c189d283030e441ed83052b1e20c49cf91d70045032603581ff2a162c82035c28f019201aca9d91808193049c9ec80c90b5e277c39f80db8a9e4142064c0db0302049c06485810d420f244578c7e8193049c1c8828f03d214dc06496912c1507a606d81810792166c2d886eb05da049c35083c9084a28a20c0c1270d420a3c75d93d903024f6441240db824e225442640c984a605bc1ed87b70b2207a406480db062a227a17bc3050d9e17f2035c28f10ea0bdc4ef806b066b0e14206406b8a8201aa17bc875134614dc14782f7024e10dc19a83c9115e3224271867c913f023c0df4335866a21d6147889f0b3622542d8824f10ea20aa44fd50b119e3aec1f283c90b3616c4162889f133e20aa467c59b2cfa16c4415916907e659cca4986ed02ee26940c0489f8792166c2d886eb02d60bbc64448958b022faa3bbc41f179d0ff62a284dd16690d1e1f28d7d07fa350a103c5cd07ca0f442c2859b039216c44168d8b068d05e62c285cd07ca05e4103835281f317342c283e50b360bbcb3d8ae30fca1f9c8b4878522a607cc117805b028a02dc056816501f21db43bb4875860a0e144c246a187f621d21d0c5810a8e0f941e4859b0b621bacaa682c50f1e20cc17780ed06ee05dc3f68a6f2b2a4efc644428f83fe0a3c579828f2c962a14a858bd513ae268c1f2859b0b620b1441582b582d60ddcabb8bca851f07fc15a8a5f07a2071c15a8a532c9607fca858b211a3639c44b583e7074220ac41686ed0f0a2b8411785fd051e2c641a487d889130bbc1d0c59909110ad6529964b0742166c2d888330fda20ac8b4950b15620f24aa6915301da05dc53882b5277e2a9a004c59b0b6220b441581c90f1e20e46c587d900b600221d0d64b14a6542c35083a119391a862cd85b1105a1e1411783d1105645a418983e50dd655344109153051e016c8b294ad0d410e86a85859b0b6220b43c2882b22ca45a44ae83f32ac6524c8e294ad074121e637487e50b52137c3d38ab290eb09046c9484d886e093a3efd493000a47121d1c54714fd085e2d884e30cc1049e0938217066b542c4124127842e049ca858a2e824f085c09383350746542cb3e8180874705bc1ed8305070a528a19ac217066a166ca858ab12aa62f5219ac1ff066a4eb43ef433583fe297c47b8af2842f27ac19a82170746049c2a0884d021921ce2a58cb0909b094c2cd83e50a6e268c37487e522d2454c0f9817701da5a443db946f004601b49144335842e07fc7494217842e0e8c3868ebb066a1baa386c2ed16a1085e1d1816f07b6100c09381ff110e085c1bb963f060a528a1d1c70d2c161c341d185cd29550e8e38681ff07451c364f5870d0b360f942e6884d13211c362cc870c909b0bb4530470d880607fc44388b309130f9c44a416390e658f45754127824e0e3c1bb81ff109a14dc0b1816f037605dc74988250b3620d41e489a282c7058c4268127071e0ddc244859b0a6e3d8cb3488350fce05dc3c281bb02aa4554a554163909a049c1c7837703fe22cc4df816311a61c34b0e484d824e0e3c1bb884d10ea46042bf8b810b3616c441987ed24320e5a43ac84d0b36049c1c2838f06ee592c2d888330fda59a4ab19638909b049c1c7837703fe221c59082178f62085c1cb44898a8e2de219ac3c916a1049e19a81c30b5e122479089eb024e087c7ce4489a9061cfa1d1c54715b50cd629b81ff29060cd42d7873f205658fc24481b902ee0e8c1f9878e8913166c0aa816f2c9616c441688330f0a1fb45c0848922aa1ba44de4335a9060cd2418c1d1119d0cd6494853703fe592c2d7873f2036221c2cd85c50b610ade19a82b68f2705143b5c43d239a1daa398cd2d18fd12265a28b4312fe2982143cfd1154502a614380fd091203140544673a57a04fa336c257096119063c9882c8bf3589c4708ad7113e36f2096c2810bf219cc09645d788ce449220cc2ed169d0e0e28288b486c30f442c281d8856b0e0caca425ba9e62a8a114c3610a59062e0bf8fe2823f1ec40c5407f8b02266a03dcc8f00f31374652405780fe175c03f80790ae200640a3811f00ae3a04a19807b071e) (q (ReplayFast.packedGroup 6 0x72408e85e705de1f943f38ae322d21e140ad815722a607cc0ed8d8b0af2001216ec49107ca166c08e955102be14e42a287830f0a2b8c8b487e705c20bbc8a981f30cee0a7602d84e71012001e3b6877d000d0856109806b042a2ee42a28bb4842b0f2c2cd806b042a315c2bc80f8842b166c10983cb023a01ac2a282150af2056210ac54500d6312a0acc3cb0b0a0f942cd85e705de1f943f38ae322d21e140ac815d22a607cc0ed8939000908161e5858507ca01ac415882d106645a43c287ed22a60764ac3942702ee05541bb84230409084e1e5858507ca166c410878f0b620ddc0bb882d0f0a1e040ec420596820bbc5b3411981e602ec08c83a3017603cc08c83e50b36081456185e70fca45a48b2915324721cdc0bb850b0dda1a2c24c8abe840b03cc05d811904260f1c1f2859b0a720e84102840b0fca45a48b2915302ee48e439b86ed0d16126456387d31515084e0358a990a8a2a5208cc3e50b36007c10981810b02198453f85e70fca45a48b2915324721cdc0bb86ed0d16126433e40f3803e03cc08c829b053a085400f82dd15da2cb448c83e715f6350c1bc8adb11262c5216ec1f1042b007c10a429d91661e3416e429b803e26fc00f806b0df2294208cc0f3003e01ac08c829d0536007c4df429d961a2b94583829f14a10466079801f0fba046414dc1f1166a2bb414f8b2c8233007c52e84d714b103ce00f806b01e60a6c4df81c7079604642cc83e703e22bb414e8afb05ff5a14170827d0fca1f9c57187d922ca1ed418c8737117615ba14ed47d0b5259e214dc01f0dfa0b72079c0f3003e08544df81f107fa2c9210ac06b02332c242a28b0481e7007c079801f1166177410a8aed0232554210ac8b30bba07c42448b3481e722cc2e540bb803e01ac29b870f2cae157c05d87870b3616c44168785106102ee2af870f2cae14dc00f806b15522a4c53c88a914aa0f340e4859b0b6220ac41687b50f6e2a1c13e83ef0f1e20e402d80f31cf60cecaf186930d220c0417f8215053a02ec14d47b78abe1c3c29b9657003e29542cd85b1105645948b4881107e647f434587b7113920c640a8bcd103355445d948159afa0d84648815f1879204648b824129b62a822afc70f2cae14dc408859b07ca16c441987ed2b22157a408c70f0a6e007c16e96570a6e16523c6c1f10b322cb42d888330f1a35f457647dd80d62c341098ae5053e2c1a3dbc88907f625ba3d8ca550f0f2c0c0f88b1c8e1f14dc00f870f0f5a16642d8882b105a45943c28009081e54441f9868b06a61a86aa88c9c86a71eb49da86a0801345948b487ad023a01ac5818c3f15262ecc49a9511238a524c1b0822f07a21a2c0a2815d000a4ed413e8c4106a60022387c5370abe1bf4b25870e8eb71f94ac8470f87ca166c1e388ec8dfb007c37cc8b30b2b0f1c2cc83e711d9157e29b801f05ba166c2ac85850b2915661f2859b00d62a6453a85810d320f240b58963058a157c41542dd80d629444598ae50b32346c1f3818d05ba15648fe46a193362ab233ece85157d06061f2859b078e1bac2d8878f058a20cc0bb83790fda06022eeca4f091229722cac5b1105a1e142ca45cb80d62c342448ae4842701ac54e8a9914ea084c528459591165a822afc57106ee55dc54845598ae22c04345954315a5103e52a9551163906061f282050302248444c8c8883030604530440d82ea073c99743e384e60e52142c2850dae1c0c34e82d685f726bc74289b2859b45644c1418d87c606320ebc2e110b1063617088f4803f0bec0c681ff0032007c1fc8d53021a16b49c8920302ee04e60eb8c7e803f06340ff813905f629140358689003216bc39f82cd021a063c00f42cd831a0b340ff8c29003201ac9c8840d179a2f1494582e70df11036b09898f1939063617d813900d616bc16681ff003206340868d53031e1a2439f801f8cde05b400f804725110f06007816d0782007a0c6c0190a724e440c684d90693308c2068c78831b28a4696886b0eae0632166c2cd02710bee0c2813883e355443c2882d0a8e1564223418d8dbe0bea09cc13903e20d246a9818d081e137c645440f822e137c5ec418d83fe0d246a98139031a28144fc8a2b07e20b842cc960b13550d260f88139031a0d240869391081e020c5e2440f8b3217721a4c1ff003207c40e38139031a2814523867d13f107c609c818d1372137c55a4139827216642af81f085bb0f9c1e581c7105620b441991650f0a1fb491c81db1262509c1a4895284b701ac2cb85390ff620ac41691650f0a55441f38d2d11ea28341768bb082734e4416e825b1aa62a8409c968084b716b416e81ff0b0206342cc840f07f2592490185b102ee20ac8b28819021a34b412d440f8b022a84086872b0a7222fa16ec5ad22f616640ff801907ce0f1c201818d05ba59ac20585cb0fd50b761f385810b320b742a289b485bb0f1c2019207058a59ac1bc89b0844f0e2ca99418dabf20b740ff818d139658040e38019081e089c63d8be5184a04cc64b4227838e089c2ca8bc5180a246463a45959a5a456433b42dd83fe00640c695f915460b74b008abe85bb34b443887ed0cee1bf20c6c58103fe00643509551079e1e0c3c291650fce20b420782dd0ff600642c087870e1e45ec0c685950b6214dc2a2875a8f0f55641ef818f2ab610241bb859929ce) (ReplayFast.packedGroup 6 0x7c05689c109be2ba207cc0ad0012161400f806b07ce1ebc0c640ad800e02b42cd80ed07ca07cc8b487e5021603e4ac891691056166c03587fd177103e61f296852b2215c2056c01f15e602b400f8009022e007c07c87e72d0a2bfa08bc06b161d03e63c29551166d02ee58689150ae102b608580068013001c076806b001202ec2cd83e503e645a43f280ad07921ba4ac3837f135d02ee00f8a4f0012269c1f389830fd61f8cb528a5a8013001c14d859b01da0f940f991690fca01ac0858009015b564453a4009ad0a56f42b84007815a1614003801f00d600245738bb301f202ec1cf40f98b0a1dda004c01f000e16640568585001203e408b8133aa92554c3c2839f13bd045e00f8009000e02b407c858500d6109c086839f14561e143cf40f99392137c58d40bb8f0a55445e640ad9562001e00f81db000e1734056811709b22baa056c1db000e173400f8009090e02b408b80bb1386221c075869f048a596478740bb87ce17340358ae515c6057c57640ad8b9a007c08b84e315e1001e0048007015a21fc4fb40ad81f2002400381d903b601ac05d83cb0b0a02b409981592d4235f446c8a0306be278205dc585142605646be400783b2076c004806b01f21a9c05d89ef000e27e205dc3cb0b0a01ac10280ad05c202ec0ac9551140905662cd87830f0a45a48b2882d073e454c91c81590b6102ee0358585079608142cd8733148e081c1bb80bb12d5081e09981812aee096c5114205840a0b844ec85710d3e1cccaa18a471fa22832102c3e50dd6102c3f2916922ca1e9c8a992390b5205662858a4681f307640ed80090b360f2c03580f913de27ec2bc820713da27c40ac89d481f301ac07c8133015a235c17789e9144e05661c58318815b0f942cd83cb0b0a071c3758ae3081602b40ad81570fca1f9c8b482090f0a454c0f980052d4103e62cd83cb143215e405b80f90a8a05620ecc1db001207620edc009003e076c10280e70426085426c8a7c842b1364b2b82148427293c0b182de840b076c00489b709a226d20edc2130b36076c004806b042e08bc53a83c7121229cc3998204845f085c109859b03b600241e486e912121f948b2822f0f4e16a4102422f8ae21ccc4c9810c842b0bb42cd83c907ca481c37487e522d2454c8b2923910f2085210bc1db042e138c54142178426166c0ed86e90fd61f8ca558216842b142c0864213803e293c0358a5103b600242cc83e713061f948b287370d164ed4102ce850219076e00f8009134e166c035839d135e0bec086837f0bca4ed20ecc01f00d606364e281f1139d06063c19551148905e61bf87c28233152c62340b78b3616142d8868f105645a4a49882d0f0a16141e88361045e02dc0a2916903920fcc10487de81e7064c24040bb879620d42858968801303cc41280f3193a03cc004806b02d6166c3d685b1105a1e1408c882b22ca45a405d83f329265444b3981770d161bb424c94ad15590026079816b0b361eb42d8882d0f0a05e4aa880f302d6166c3d685b1105a1e14415801f001105e62cd87ad0b6220ac8b283f32a221a2c1a9416b803e01ac3d84119902a206207ac503292503ce0798119030203d40b583cb0b0a0f942cd837f13460b12003c3cb07ca166caa8815f0f061e1447f8ae322d205e4416915303e61fec17a805b000e1efa0b5c3cb0b0a0f940358bb902d615c42a3896282d701ac5dc8547079616141f2859b00d620842d88377105605acabb8bb081eb06041f2818d03e2076407a80ad03b604741a383e50425076e14f8c2081eb076435383e5023a12440568e852b22152c10287e4815b04cc1e5858507ca166c0e4968505c223fc3f28ae303b645a48b2820902b6055c056915303e61cd428580f506864b9a099c1c90266081a109c75b05721a9c1f2859b22d245948a987350a16152c1024207879619dc0bc87e483b30f2c2c283e50b36072447a88210b6220ac416878503b2076c18b8952831b06040358c590a8e0632102c3cb22d205e410a418d8b36063410341818302081455c84d1156908162cd8213040a1ff2109c18100d62a5c2688a9483030f940c082130b021d6c8b283e50b363a1439b9405157d084e109818107ca166c2d8829d0eb60f942cd916922ca454c39a87a30a1616a455f429d8b36084c3fe421587ca166c8a9829d03e5084e0c0820587ca0cc20c0c59b00d62a640c0916922ca156429c87a30b522a6a0c0c82b0ff9046607980bb0232595c0c08205042608545f084d117b5085610a84d717bd08561f2955102be1e0c3c28ae322d21f9c17491530cee135c5d38b4902ee24845e14213817603cc08c9657030208141f28213042a32f414fc37f1a8508560c0965703e20812109c20507ca0a7c1778ae309ba057c653420580d608145db84d7177908162cd806b040a16c4109854718ad084e14f84dd188d0606b2b821303021b6426b8848842701ac54e84d7152d046607980bb0232084c10a82dd03e20f2c2c282ff0f06076c055813b16950bfe1f2859b22d245948a992390e6e142c34593b517c90b7607981190176084c10a82dd07960f942cd81c9023a0c041d082ff184d0e864c683cb0b0a0f942cd82b907421f943f391690f0a454c0f981d9114e076a1d0d5870cee0ddc5c88c7d06333f5c1db8924860303cc08c80bb042a0f2c2c283e50b36))) (q (ReplayFast.packedGroup 6 0x2e40ab805b25ce08241a14119800e093c00380df0232056c0039677045e152c2b885852ac60fc44cd80571871056e0039677127608bc2a585850b32558c2d8882b105a45a48b287850ce2585c58c815b04a2253c14b8c7882330a5400380df127608bc2b8858507e2266c02b8c4502322c3a14bc0af11d104662b88585079604bc268853f00ae046214ac007127608bc08e854b079e16140e981c70b3216c4415882d106645a48b287850fda19c4b0b95bd0062055c20783f3238a524c6c5809d000b23a4002422f800e250c11742618722248c421422f800e08bc49d824f01be098452b8ab315f2160c53495fb01da52ac41c4261800e08bc06f84d11579096e1c28260849f0a0434f810b2a6e57ec1fd9450848b030c49f422f845e250c003422f8f522b32112c3150a5d085e29e897a842b0dfc406412782de049a109c59d29e5081e6888334840b04142e341f38ae22fea02bc31300ad07ae0a881ea8187030c1cc41e3839a1c6a0c6c5a90d9500460d9801082c324ec00340b7820e006200fc71120bd001e00f8beb003e001c2c080b7085a093a05bc06b177e07c4542407f80fe495a03bc3cf016d007e035800702c201dc00f8c590b3607240c6842d03b70f3461488c318fd06361e683f7085a52dc63f401f82c2007c59b407782c201dc00f8b37031a04ceb25859b02662b120c6c07702c229120bec5a9045105862c08007003e05841eb817d031a151c5959161183e54845c6418d89be05f603b8547000e05840358a1b24821a0c2168a2882c3151c00f816102fa2cac2cd9553156d05f626f816180ee007c03589bd07a2274c50d80b78b02057c05b413982723df414b8f7a8273422471390cc817f0a540e1407780ee02fc439407f875201fa05fc54700ef001c03b94ff017e10b409c816109a252620b0c68309a231ca09ccc790d1a32fa05fc00700ee53fc0358c5309a2313205bc59b0c8216c203bc007016e0e4c05f83f500ee0654a7083a706de1bb409c8160817f02fc0b0c0b7012e001c1c9964b00ee007c0358b0f079a05840ca83f529c2208c0dc83a702aa0dbc3768a5f15fe16641f8873510d21e140f14161803e05f205bc01f000e02dc1fa8077032a0e249cb83a706de1bb45708139ac96259205bc01f016e02fe05f964b00d61b42064c6df197d02fe2cd964b017e16c40f8882b22ca1de205fcac50d1a2a9a05bc06b02fa2c3a03fc10b28e501de003806b00ee032403f842d016e02fc664868d190902fe05f8c7f02fe04e205fc58302c102de62c8c5d017e30e203fc06b003e01dc064807f016e160c5648ac502c31b7cb26886910de204c3ed40c9800e01dc2c1801f00d605842168599019216c20becb370d1a2c620b0c0b714be2cdc4898b3880ff166c2c1822480ef0474003801f00d601dca7f807f0d4e10b40c68b311982584c0b08cbe80ff001c03b94ff1982001ca7f806b00fe32fc00385af07ae53fc39d8cdf0f2a0d2203fd4ff18a501de00f806b016e01dc0f88cc92c96165c03f8b3680ef2b14564806b003e01dc05b86a72c9604740ed816189da165c36f83f32c9a1bcca6b886910d6058440991c109fe53cc288817d25fd076e00f8a5e816f592c62e8597161e01fe3b185b080ef01ac08e801f00ee076c03f81f1016e333203fcac51592007c035807700fe076e59b81f114bd01de587811d00ed06366198b07189e02fc628407f87e601fa03bca9f016e3182003c077134201dc0038c9483030b3c0dc40f58dbe5792056c69f25c501de07a8077000e01ac05681810b060f942cd89a300d64a2c476418180d62efa056c8b1176e2f7c2c080ac81eb01dc00f800715d6160c469806b0b2a2b9206dc19522f901de06d807700d603d40c6818083b303b4afd418d8b060f2426880ad196106062c183e50b360f245b4818118b2151caa686eb058a03b4170837706fa15c4aca8c38830305dc0ca883502f30df461c41598a8e316207ac0db003e1d9206dc06b003e001c59883c92c26314c65f80ad87ca166c0bc40778b5e02b439f8cc90a8e01da056c5af0e7e150403bc5af01b5001e00f800700ee166407a898b015a1a9c2cc8491105620b48b491651642072469091c5292634cca8880ed01de1a2c311816b2cfa1f24286815882d7197c34a848510a102b62cc80ad13920fcc415916922ca4714a8894ad01da1a2c0acd3b5021903d603b85af0e8601ac3b495e6815b1ff45154077815a01dc003801f00d605640b5859b0302225407a83bf0b6106061e396a5177103d62cd88950b6201ac945890907ca07cc076812908161f948b28181175e03d4399810c8303138c5f9416b95da16044698d1a82b302b403b801f105645a457987b310661fb4415806b25162ebc15a9586815b01dc003801f138227e42cd83e5015a585434c40ad80d60cc44f74077800e01dc05681590b360f9437487e522d207cc0769165280a23c20acc10d022f1ba407cc7610fc902b603b83c9000e02b4522859b2c161a62056c833084a1fb4ac383772c1628a43a983e512c6346c2e28a0a80ef001c00f806b13a60bb459b96a510661fb41cb837f161d001e0038009840201da003c0ad0012001c08b80ed01f1045e004816a81f301ac8e287910f0a1a8462240ad9562002607c80ad0012166c00380ed07ca07cc8b485cd00d6060450d40f981f2) (q (ReplayFast.packedGroup 6 0x2c2c2cf83eb022e0f5c92b8c552bb20ddc29e9506822f001461a8b0b02fe167c37b8c4318d60d62083c00502ae10b4621800502ae00dc0ff8b0b142e041c08b8bba820f00dc083800502ae285c0cdc0050405055e0ab850502db00142f84157885a055a0b5c2412b2d05861f388f882af00147428ca2806f00dc0ab953117fa05842828157290a22d20b0c16102ae54c401b828f161d05860ab9531006e286a0acc00506cd055e002803702ae07cc0978a0682af055c03bc00500ed055e01b800506ce001450b828f1615051e0028cca825f00143de40ef800a2902035c06b000a1ef44e884f7144901ae0028c3509ee2c2a01bc03700d603ba08fc37b0ab503be002803700ef14149c885f080d752141c140638b3a085a02dc005190100de7428005006e016c03194871859018e01b805b290e00145248b3b01e2001466581ed085a321a02dc05b185e30a457f86df0aa6307a02dc3f1006e016c2c88fc302aa46fc05591570b3a018c4e98b3d166e01ac5794063806e016c8df80ab22ae072403180f103920fc401b805b22ae5934434886b10da21bc3ea87bb0f2e2c9c0f7817724f232245f983f507120b8c16595e280c716741898a45149627f40cd83cd05ca21a4920853d00c501ae1758d9d0a7a1b7c41783cd10d225142ab85df0855018e21585df1289016e01b805b28e205540318c2915fe21946114063806e016ca38815507e2018c5988907166d018e031803700b651c40aa806b24f23332035c3f10a7a1b7ca6b85870692170c5c74063806e016ca388155148a274c4328a3e80b700146618a4909b6334a01bc59d006e08048ab801917aa305c13e8a2f05c62c8407880630d16121c2d285ee806f28bc64a84d5191d00660028ca2800f042c2d48205090e23f409e4005803207fc00380192a16016c0028585006e01ac3af8083162101ae003806b0032542c2d7921b04b500de213805a800b01dc01b8a5f000e01ac00c86a700b6001403b82b91fa2047c248867b1dd2096c4d880ef050d00de03b8a5f000e01ac00c950b00ee16bc02d8fd10e823b245534007800a001c02d803702b2001c0a3812f00ee00646228157249a2c3a0acc3d5272e22d20a3c12f028e056450a84e318ad056629c805a828f04bc0a385850b3216c4415916500b634b40ac80191ce60d444e284e31619056650684e3186d051e03b812f135e138c54e412f94a601dcb25812f0b3216c4415882d22ca1e140a3805b2aa21cc20a3c0772c96271c097c0772c9616642d8882d0f0a051caa88019000e04bc0ac83e723fa1a2cae88b9282b301dcb2585990b6220b43c286a1028f01dcb258019000e05641f391fd0d1657440a34159800e01dc00c88c11561051e03b8a70825f0064460800680ef04bc0a380768267072c099407780ee0f9c00c8007005e58944cd805a826705bc1c2938d0056229203bc0770032001c017805b0266020c58c4133800e041c00c40778032001c0178077164104be0a3811f82d6016a083c3dd0396041a05bc28107f617ec09080b6820f1e9434f80b785020fec2fd91b1049a0c3409182ae80ef22ac00340198032016e00281068033006403b85050421006603b8019000e4e4408f811d1082354c45a4019816e047c08e8007108201dc00c8e85023a001c420807700322ac402d8c9c823f02dc1f88005025e001a05bc0b700ef001408f807715fd047e003811f108104be0ac8840823f047c03bc12f03a205b403b816102662ea20b0c3f302c2210203bc1070ae201dc54741d1941605b609780072c9607a4420412f828e04bc086816bac26107a0b0c1fb133503be1f9859b0392160429c84ed2ce620e48fe938f0df603bc0b5415b83a2046a0acd6711335055e50d85cd153d01de29c8076816f02dc0034147a2ae001a097c037000d04668cc8000820f210400340bb8c6a0dc205bc0bb02ce12ac05b801501b102ee31081df075e0f740f0861b03c902de2d6816d02ce12ac0a48456815f556c337818f0781027617582f1167d01ee18a9525004501e61d384c280b713b42a0844680af10a4085869f1d4500c600e8260800b001c2d7805b006256fc02d8005000e00c4083822f0b0a2cac02b8c730ada2094ab14057800e041c595802707f6249c76e88ef0fca093412582c1287631341f9959100f500c6018805b0b5e015c39d9465203619644714057800e00c4b3b800500b608bc2c28c7110c2558a018c00500b608bc65d8c8f0b320f2c2bc8c1e800b001402d84dd0a9616640038107045e1614ab185b110562cf476e8c88800b00c402d80072cee08bc08e854b1396001426e8b3c800b16642c283f30f1e20e4ab185b1133620ac41680570f0a00142b8868f186d00c602d8599045e1614003854b0b6220ac01880b70ae202bc1f8868f067623d465240318a9616142cc85b110661fb4ade8078800b45948b48585038e0f3c3389617041202740188157000902be2cc85b110661fb44159165015e56f44c98147017502be58f868f15ed016e003824f0232001c02d9677015e2cac63986f501730a340ec8b8c815f272c02dc11902c2001c11780df181a16144cd8057015e016c61d857107960564097405b815e30340f88c8b00b6329a057cc0d0b0a266c02b8b0503e22c9202dc56d0b0a266c1e58599038e0dfcade88cd0eb220d4b0d87e5015e) (ReplayFast.packedGroup 6 0x90405b838b04dd02de04f81352b65015641f809f2ba20a041fd825f016e0abc02a80470242038c9ee889a816f19a433c8013016d097eae8883f04820a04085809f1652570c92e95b304be088c98c860304e50a1e14087cf233d0a162c79181020d07de2d1888102121d742de41ed8b4e24443a740f5993a03d404b8b8081eb03d409f4181aa8e439207ac00502122c840858c1707de04146518141013e03b45c081812a62248c1c88ab1017e06e42a681771942167c0f680f503ee31b46528791052625dc3da8c9512ae2f520c0c00502122c840828ca30b4a02ac0768c45050a153465081ed10fa31b4558838b08420602142c005191e328ca6994370d121da42a48ad481eb0a1407a8c94850b00146518c9d0a7a13b4379859f0b1a22840048ab11a6621a44358813238222f496085130a223114636817708920e148768029020a03fc35e89231d8a4cda07acc8f193a14f437985871a6621a44358813238203d49608c4518da0e142c3843309da0a1427f86dd050e08845c04287800a328ca98849117020fa4a9c95fb013e03a2142c50128be13fa012c72d0e5e0092141c7a10cb1099e11083d9232a0a0c9c6426180da1162128c3d9072256dc19488770c9a0c2409140d9a4e6199a063c11d00a200bc1c8866302de0434183950d0c42031c06c8315011e06e2127c0510cc60c1c2ae424d90ce090e25d9420845f076400c41dba4da314a0ecc1d9045e31720ecc00503ae076439f81db0406090c4ba85f0848700141bf8243015a00dc1c5895e8487001402d870721be0b8461641db800a080c0ed859d042e2b020edc00506fe1bcc12141d7849a0764127948503ae071ca33859d042e076a0ebd46703ae018c544424f849a0764a33948507922ff461c82e11801093674286f3161e2da4ad095fa8497252428780008493024410441d983b2080c0028ccf000a167410b8cca848725a459d4211800a2b2a101c00518bd07661018c5d04222a7c0e383e7295a21ac8e0859d0de6076462c8b0f0b4a13b42c484350a22120c14684490e8d084649d8bbe840708445f683e70b3a2164a56821710d61f541018a7f07ce52b443887ed06fe216c5794203a90a519c5d48a7f04062f12108c211045f2b241bf87ab1991084649d859d042e2b142ce82170de60dfc4b48b36841302040a04203838e2412100c5e9161d07ee8d1900e83e73c7482b904d096e401a0f8c549148907860f0870b1ab643d438c914683c31b7440f8d5b226e1c7c87b419fa09a067c82b41df800a18520cfc715000105e600289611931055e0028bf0826726044be847f08e6444a056c0050d1225e202cc00512962df2028c1070c0200bc08683dd00a20a041fb9521085a1fbc40280c7062a1d540838051293e469421683dd2a420fdc1408601005e04340e5854d036a009c0f2873b0786159402c8311002e36443f480ac80b3174c2ed863a80a3041c3009157005e0434028854d0b46163c02c85bb0326529439c84410cb21154a478133256e133c03385f9171904ce216810680d72e4c36f8b6880a30014083860122ae00bc086813302ae05e422086892bb2067c2169225066608c4028802f021a02640ef8167031206ea028ca370326014421685a908aa08a434d806a83bf0f7411c80d90559067e002898882f3055c0998107005e04342e1839328ca1ad4acc819f01b24ef439d86c10cb5055e00281330dda041c017810d1aa614dc0bc95d902ae0ddc56e83f30b42541a0abc005085a28f41ef8add16de2d942d0815682f300bc08681330a3e147408386011aa617541c99465075e05e403d80c7277a35a49414179800a04cc08385c32b3200bc08685371aa6023caec817903a33c74098901682f3001450b89d1144a16840e84133820e1804017810d07ba1a240bc813302ce077c0f080d9047246f43b381a729524ef20f0c179005e523408641df805e043409981670baa0e4ca3283af0e761b3435a80d9237a4ef42b185610246114c2954179800a077c08386892bb200bc08681790c02354c1ee81f1013207cc0da81e124e6199c08b41f3800a077c0838601005e043404c8a3d075e01ec063934713cd07c62d486010baa0e4c1d7807b0d9a031c22891bd277a06a42b195f50245077e0ef81e883df1b0415941e9800a2e720efc005005e043408386892bb205e42ea8393011e0da41d786cd0486082c326824882f31ceca32800510aa196482b41338c420f740f281e10d2e1d9a093c0052b71045e0028a4880d701ac82b410780a603de2c780ef805e5244086406ba00e40dc80b904d01ee418a029c0050d12576439f906a806f0014373402f806e07fc00280532a621ef40299531005e00dc0358127128d00be00280532a620f6c01b8281005e04cc3de806b862601ac0774053806e014c1eb9521022e2da2029c117020e014c0ef928d03d2286c5df8b0f05da52140bc917283d3286c1f28bbf059a59320efc1171889014e01b810700a6041c39e950283b314f462c4117822e00dc08383d72a42099c2168ae12c9a21ac3ea8b2716e507461bd8db2822f0e0c7428037020e045ca428b210b3e59341f9886b23821bcc1fd8505193a1da429e82132a0e05dc1bb8b810482089c1428d2e82ff1b5c34e870282af0deca8341179d0a327436f873d2bcd041e0028157020e30d437b803703fe))))) (q (q (q (ReplayFast.packedGroup 6 0xc06b0082f99aa6020216cc18f0daa556c0a4956105b21fe2056c73f01590ba604c8eab08aa131a0dfc74d0882010c0df42df9cfe0cba169c2cf08ca3d3a167c2c508f6118c7a342c588fe11f42eb42b59e0211c4782429f8e0e0a6e00081f98de607e214bd4212c590a560318cc6850f112c9bd425f870a336a10bc565196508560ec876883af15947d241d58ece52420e9c54d02c32abc563806380c6085c031859f07ca0f2c0e986f3295a0584146886910de0ddc07687850f2e2e44a49809702ee06e40ea813683a70c342c480630b3e0f940e486f3042a10d41468449090603b49224063861a2cf4a4281d318fa1bdc1be806315860f2ca338c2707ce14140eb94ad22e632bc4358b9105c2150c3ab809707222fa446f872883a72cf41f381d283eb07d4a5642158a7a13b421d41d3a95a21ac8e083450425018e18681d328c254c46308063166a2fa4a429467191208546134063aa62018c63041d383a6085e186859f159a54c46308217199908a611482c505d20c5a128c01905d20c42114c2e505de08a2124d0d90d66435a0fbc0491f99060e0c181c283db079c4e586a70e7a07dc0f64245a85a1e6a0fbc1f70b7d08be2a694d2843304d405f41f5a8c6084a0c9c0010de604320c6c58d0c5235ca0c4d659262a43b20adc1cd02b506062c694f882df217c5984071830205bc1c98389077a0fdc0c682d71c8201c497d8ed10c6a07d4024818904bd06360c0816f07261a7c32c833b1bb506060b7839307120e3c1d581cb039a0fdc0c0865905a631845378adf27622dc20c4c4b5036e17220c0c73928e905be1fb83ab082900ae1dd802b0671047e17582e3056903766a989cb005f00bc08640d3823e1f2a040c15900a5016e182802f02de0f6c086938d0d9e06541b896ab037100ce14a829d05de0a1a018c0850cd90046303860d0d9100260048011128608bc02d80330102380467a822b0c6a1944128813f011a00c41224081928624ec02d8011001200cc061813f0282041404089230372061c069405b812e022c061800906560044117821907b200cc048862b067a46ec2a7962108b2195c3b881e680230044061803300b600240dc813f020a248c029405b81860372004c0c300b6002406ec193062a0624124400980b60f540198415075e030c0049523092606e2004c0091286030c02d80330b260f5420a83b101ba16a41da83b324ae59dc008813f0282041406780811246103427883310d1212ec25e818d04b2080c17f837b212e06048568c1f057e43fa02dd67705fe0474004803308060f5420a83b12cee016c383841d0e761a9c14b89cb06f6004409f80ed020a082414f829b00620b7a14fc37b0b420a7c167875128d90a7e01881e8852f0a2c85782f90f8a203c18080dd21ce11cc238845b1e6a43dc9b790ea806700cc147c39303d108c6b10929c8067250c019822f07220e1449d80d282d3076407a40df8d6e1ac435c914081a70a7c147829b052e155414a40338066064c0d58189041100ce06f85a90012050409f8169019e034c085810504120b0412984f1068e06d4a9180330b260eec422818d091612f412c83510d8608c4134957e86a319e4154874904e607a21a3c0df027e04140b4820909e20b040a080d3001206ec2b5834708a617ca187c0270edd05a606f80090186050409f80cf01a6041401182c104a605a477483472a4608c418781e907261d14af9833120d50d1e27881b50b261b8a118c4f12a460d6c1d382ae82d3037c0a0813f020a042c00487ff055207a41c591dd212a09ca06fc0c3092606c401984f10b5206dc2979523061e15ac22987048023025c0f440098186035c0b480df2972022c0488097092608c42e985db061e19541a38009062a548c00891cb06760cc439d91488013121c06194b9092608c4279872d01ae545406f8169068e15f4045830f06a617842ed800908b2170411783d524c210521a3c5d3012215841a84231868e52e404880d70b9e08c41a8d2f923c508c6a5c8091012e05a42e782310116035c00484870186158c1a8822f07aa0ab41db83b1082a0d4e0d585f686a3114c4b9863725c50d1e33a834682d3035c0b4814086935a3c82541698186035c0b48617090e0244249834704a60d4440b84af2742158c9b1904b035a0bd40a383492092079c7178471220d0d4606180d7027a0414249825308b2176c0b480910c560f642439371095e158c82581ab1d150d2629d81e682d3030c0b88169092625021a3c0d70962508c2ff42d986664be2002c00505b10d0e002895e8677001442a4335800a1392198c0052bb10ca600295de8633001473e4317800a2eaa188c00518590c360028cd2860f00146614301800a13aa17fc005190d0bd60028cce85bf001458542dd800a2eea167c00518b50b360028bc88597001457742c5800a2f4215ac00517dd0ace0028be6853f00145ca429d800a2d3214dc00515b90a5e0028b6e852b00145be428f800a29b2143c0051735097e0028b88849f00142744229800a304a111c0051675079e0028cb8833f5a1c0e04121866646ba08cc2290d363912032c119033d015602a883f2b1e071202ac83f2ba2130402a81e7050e0f54120822305624c64301873d20b6411c2328ff920b63de480d80652015038e39e94710e75015602a80d3049d015641f8055054a) (ReplayFast.packedGroup 6 0x52b408691690dda1bd463981a116564714a4980ed02ee153424c411381720f9c51d809b17ba0bb48c9840b0fca4594a56810d22d2387401f8b2a813707240aa8c4d01362cac2d08113156e46144848c1f0ada09fa089c1e70806077204dc1c9189a0f640f38113156e065c04d81988227044c65581cd0392313413d8cbb02aa127460f8b8d07fe04b2089c1c9189a09ec65d815503ce16348ab867b02262adc8c28c1f065e1f9c3c2933701565a842c48cb08393055420181e701720a1455b83e7051e2caca428c7306f207244a68caa851f05541e385a11212307c47d8c732ba62e320c4c18d266e06246bd427b84f6055651d80b9851e0a4405c81e70b4652442a692670ac6353c55b87830fca0552148c2912c022caa148c2b503cd0a3e0f3828f05220ad60cc948516550a46a48858d2c022c8a147c1e7017252442c68caa817332dc37980b882ab15b4464885b18e605541bb941684ff31cc013825a82c7058c45189cc84fb0ad4239847f1f7509ee353840304fd08bea1189da822b039c34281151ee50776a3082848393169c1178198838f1634a48819883371ae48a24199895a1bcca4d416b87f605aa0c1c0092cee060a0c2c3d52b0a4d8c30182de8307045c05a86a70335049e379896882130f4c1c04107858e3182066c54d037502d605a811d019a041c0ac8202820f047417f8313020e084416d8146819b0bfc066822307d607a41c980b50dea168439a886f0f2e042470e831082130fdca418a3d04064ec410840cd83d20c341c982ff1aa603741fc95af28ca0bd4108915f02ae1bdc2ce81c7040623cc696870707da0dec13e886b215e0c443ea827a816b02d439f80b5022e0c3409381091122042400c82ff07220334108837d03920bd437b94c8819b0e440668056821304240f48097072203342a78ace8213006417f8211033200641e583112c020bd4004810902ae57ec170831922e5049e05a8019022e0bfc101812703060bd40c2821105fa1c9c0a341c99daa06662b68222830b006409382ff0332088c2d081c904060bf400c83c707c21bd4a7394a710d221ac43887cd0faa1fb41ab840705760c44465815706620c8a0c1c2ff016a006408b850503b2080c0c181850445060e59387d7103a060a05ac11705fe02d410181dd05ea0dec17e926519ce05dc440822283bb0bfc08b828f1aa6088c1f581c9016a080c1bd82fd0012055c1e685a10dea1cd4a53886904fa1f34188864b042222dc0a340b58012457c9fa83af07be088c2d086f50e6a21a4435878523821d5c0ee82f504a602d449581e883bb4fd41118183a582051a05ac307071e0f4c0ab80cd04220f4405e858b03ba05540c18303067a0ce429b85230a421b748f581e70e46191405a427b838e0bf4479835704f60a4411a954520bd05b601f816c80b70e1402d42d185a20e4c8d242d185020b4216fccd511cd0b4e1368658859f022c1a942c5859e0b141698f4485b309e4a65826e85a3007c1fb810b0ce508b636f8ac483e3174c783401f85a20fdc0f88389082a0ea48d2842d045a519c00f86ed118a29c45708b8f16a234cc434878528d62e4a168c1f1003e042c2d292cb24da4cfc37242c78dbe3332116c38907ee50cc20a83a9118a2da20f8c1e9070e090400f86ed07ee538497983a902ee249445680ed089e088a00fc389003d04de471901a80ff08b494380410281007e03f841d07f6495c1d3836d06de0b4400f80a90526261c249813683c71634243842e803f0fec92b83a706da0b441ea81e303e21ce41fd836d0482007c11bcb9f2cfe2e3a00fc3fb147a50cc2d2813f027a222405184c70f8e1a2400f41f1a4ae0fec1d3836d048207a20f1c6bd0d09076e08e8080833f18ccaa0418fa3f65a2a0a4c62726550466655866b17b904560279294821f0bac1798c0e8193193416340b5816a119422d9122816b443c238912e8167170494740af8e7e0cc489f404f816602d4542403f9aa600fc2a68053009e00fc2a6812e809f580401f854d022d00fe0c78301290a013c01f944303a9013e1808d53298100fe064810f060200fc76a818f290a556caac83b1074a02bc16c96011aa616ac0ea81190666114c38285e1009d03260879559075e556c0c781bb2a460caa027c5bf241e15fc936948502aa08dc02781c10192307c8c28a3b05be2ada064c13304d21b0415780e7268e49040f88ad4809f02dc0d880c9009e196a064c6a7055a1a1c08a80c91dda439483b833521f903260cf924109aa03240a4419fa1ca11bc8784149943613540ed4115869a0dfc1be8a0d09aa30ca087c301015e556ca429601031e354c2d581d52982046419991cb021e08dc1ca819e821f55641d283af290a063c6a981bb12663e341a08394807f063c180955b2ab20ebc93682d91aa600fc0dd952302920254069cb7516ee20dc5bc403f9daa063c18094852ab602bc93682d92c02354c0aa8237007e07041bb81e30292011408780d31526283c61d8c3d187e02cc2198114821f31946318c67021e2a8450e80b3022b15247c040d385fa1da408a832501a6305a0f1c3011aa600fc057926d2c02570c9a38a2e807f0c04aad82372ab20ed4057926d290a0b64b00818f1aa602dc0d8803f03c61d9cacc8769068a409c1bd8a0f1876135461e434598ca043c5508a1d01663e12195c0950291)) (q (ReplayFast.packedGroup 6 0x3b41d2835f11ae0ab412e85a508020dc4427837309890d7e2d2840106be13141a0d33f06810d7e1d283af023a043434d805f260a1b3c1acd23526d208021a6c54d236d0b9e383861300020b9c0804077823a00fc0868077290a14140b942f9955e0bac543409d813a2d741718b4e80ef047403b82f902190c5e1718310823f0c3408f82f1062d0d261a482f105e62d121a4c41916fd05ce08e817285930cac14a8f2880bb197402e862705924c321a2d5c302e90d064338370847f45dc11f4319868a413217dd031052a4122174c1b7035a0d2215dcf5b060644b214ed345251d085633d94f8841b18e4b3641e5865252020d5c54d03b1020e06081ab03d2020c1c793e907120ddc03582bb15c216843928b72818303045cf40d38762562c3cc40c1810607a40db952a810708340698367010603040f481ab036e06c410a808b0b7e525c09381e509260a74a488767267210a407f80c32352583435f9010853b0ddc1a080f10462092c52d8b1d0fe62cca10ac1e9036e483c0f4858d036206dc060808301a60a741c281e903560ddc10a824b0462510cb1080f103aa098214ec68904962cda10aca5b163a085458a424b89f61f0210ac3e113a62534598416381ce058a106c1e9036e49b49db40f3816e132a078c29d207e412416f90308107020c32c81e9036e49b49db80f301e1049e19782c5205d03ce041873c81e3414481d834d20b5020e04181e9035606dc0d8920f0ac615940f280f301e2022c249834106b103ce0f481b70356483c2b1808301820ddc3b380f30dda03d404c803d024e0d844d94083818207a40d581b703620ddc1f280830b4a483c2b181e5041a1d9c37682150926030c7b184091a9e1f9210ac361137908360db820d00da218c22c83732c420192106c1e9036e16fc93693b7018206ac934829d04961afc1068214853b0a7418c834d20590a7681e82e1205d092e0db81ab021a092c376808301820ddc383838506be0bea041c1e9035606dc04185a3023a483c2b2876705d21bb401e8127ab4203aa041c11d021a03040418377024e2a9c7428385153d03c6086829d26d203b407891a90d3e305a1b3c1b7298207a21b0c96905390d7e4b489dc86bb0d7417e82d122310d76893829522190d662d2877e86834c541a04215842a1a24890913505be44b21a0c0ff23510b3e09c82fd0fc10836045920f292e412c24980ff121d0796825907b072903060f482850362163c0f283a7253606dc0609497059d034e0d881b7035607a410681b703d2010c93680d3036206dc0d581e906b2169c90183ff26f600fc086803d0082010ca4283b1074a0ebc03382ad2c060d741a087072c42116427c8b9286bb07a4a42839486b3169c90183af26f60244225949702a508362d39203075e483cb07820c86af07c451b43538d4e02d21a8c18302ad026e23b809a869b11d404d434789aa026a1a2c54901350d0e270809a866b11cc04d432f88e2026a195c47d01350c9e2a1809a864b11b404d432388d6026a18cc46901350c0e233809a8603119404d42fd88c6026a176c46101350b8622f809a85bf117404d42d188b6026a163c47f01350b1623d809a8577192404d41d58a9a0752133c6bf10ad081e1c8826680b7081c02d4245a86e09120fac3e703e9076620181d8829304d44d6405d80ba052215ac11d05090a7607a8a2e80570eb4015423d835a183a0fec0250479056e0ad81fc852b11bc04d429186860a72147d42302250a2e1ae85090a0e3f7a125c24b1b9d09fe7ed835d0a16432213ec28107aa0fdc1e1416f8fe22aba0b1c68502c63dcc0b78b3c84f71b0c0108a4a8487044c26086c6843b18cc0e3c24308b1057e5bc8a6702be2d8205cc1c70d7202e2109c6b70d6243ea0ffc0bf028104ce099809a83db090cb1641e789a6026a0eec10100c60e6a0e6c2951935072e463861c839309ac32c40df80ea331406f90130d72414a06fc6b30391008606f80212025072681890110d6e125c66241c791ca40420d0c08b24a9066604d827d10c608720cbc009022d0556178829c825b1bcc5234119858a026a08ac01125f1044e23c809a81df10cc04d40b98d5a405204dc0b9013503761998a36817302e474080b90d123bb483540b981ba02e43538739016902e606e8c730172354c07781e727d205dc696886b2382084c65840ef821a07b465a40b981ba02e40f381c7195502e606e8c7301722adc0f38b2b197606642a686f525ee000469980ed10d21e146be8bdd01de28ec16892b7235103be05c8ab724f2209c60f950b1899037606e81e70e7232ac077967717b903be1458cbb023202e455b81150f12007c60f40dd83ce163439c94852922037400f8cb70de600044278b2b0a660a3206ec58d2922521439c8389021a1bcc00081f10b1a02e45958a3b19760a3493c80ed183e35ec8d291b3031102e605c8591013653fc07781e68173026c05c8cbb03ce163c39c91cf29e20fd40cc40b983ce037405c86a71476518434295310d123bb482e40dd81721a9c08e95310d123bb482e80510d0902e608c9461013651c406e8027039628ec5959279183e0fdc14091a5064e014204dcc8f0226307c05c8a3b01362f74176919307ce102c3f29165025a34cc0ff8b2a825b09ec65d8113183e1a7c0f380b907ce28ec04d8bdd05da464c20587e522ca) (q (ReplayFast.packedGroup 6 0x5ba031c063172d049e1be8970824b049488d83351ea9049614a832b1e8504869db903b05a2411a008d437276e0502002c0050b1a15341c28253032a06fc00881c1012e124c2df80ff235247dc0874031859242d419a8f2a802300142a681950ac61584297858d070a06fc29682530382505c03681712a3a0044018810f824e0bea018c3851fa6200c6aa8e231b25004618285690ace0f641108d8d04720d944018270800b056409094330e7e06541298385000a0c142b2845308aa004436386c51bfa180c07f86570926248c011825f10ee147c1d294028023048422a800528661cfc087819504a60e1402d84c100220dc42c98d7904ae04ea008c45508a6094c37f820b002200c42c94121a8661cfc0ca8253000a016c2b085630a6a1c0437f8593010a221410280110061043ea9d800481fb03f481882d1207d03f6197830120590016002873b112e094c07e809700122554087411f84a2406a002c5670e76225c32c833b21ae001412d8032822344641189112821f043c18640f9823e04441088157044603e42d4812106225a1448c87e50f4e0c1a07cc0f9024310dc0f440f985ea0c4407c9684823f57e40ac411183b6065a087c3290d0a08a486c40fb8d0a0ca486c40e1803a003c07040f780e6087206cc6b70335031e8f18d19242e050204ec3a525e9021e78a82df1e2501de022926d24b9017e8af86ef1c45012eb1081e0806b02e4012805f00960e4c03b809d006a021c0004035892a04841c987070d6a096419986ed092a0474957803525f203c4423863d037a1c1493685e10dae19fc063953122be363449183b102c6039cad0950e818f0e4c08e8233018e0d149de409d813a510c000409d8172017c01286ed013a0e4c038409d892a1bba02fc04b004a027400080f700be03640388653010d03660128077023a0e3c041868900d63c74092812b0d463dd202fc09d00be036207bc0b9004a54aa04ec0b9004a54ac025802506664b248e5809d0cb60e3c208806b20d5027604e83d522be1054035808303a1021e8ce90270e324132038c00112361c6438b9048809702e41fb804b234a03dc8af8025023a1a240388111021e021a038c689255201c417880b1020e0c645614071a34a01c2043cf6b0e3e3dc2038c04f24da2f8a025c0f701720fdc8af82b9004a0e4c04180fb07aa0a0420d818502e6168c3f7868900e206ec025806b03e63eb2038c3d505020fdc3f78393034e57fc2978d912896021c038827c81f70e4c04180f707ee457c34480fb0172009408e8f1d025604467ba810fa4da039a07dc39322be01aa07bc0b9023a03da05cc10f06a6076c07d81e926920c5c05c410f83b6060c03b830d023e0bc40aa83f705964d240c18393147a457c16e8183059a2a1416d82b281f701dc11140b986a2076a012c0250172060c08e815901f60444186811f05e205541fb82dd05660e4c51e8a8505b60b34087819525e5044605c8025030601dc088815705c60c44111934903d1044635380b90169043e186811f0482055207dc54f017300942a680fb2552043c08881f10e0e472c8d794e1286604a41d3968d035a485c6978227109e02e408341118002153437980d8821f153406c805f004a03ec97e92a90a9a047401781f10e0e4e5c1ea968d021e485c9ae91e50d0a037a087c11d268e199c9fd811281f7153401280d9089a017a06cc11d021901567a082d11e99009601281308057098c13486f0804b076c2a6802b02220e2c094802b021e076c15a811100ee009402a80fb01b105be1688f4a81f7076c088802b021e009403b8055056a04749a386672ca64f14961858d04290156327838b0a9a05ac120958f032209bca1180fb0466008c41f80a700aa027c3e840fb808e4d1a012c64d071604742a682b500ee009406c816b0bfa09040d4930504de231c07d892481b304749a393f90ccd0096327864d004a047467a825b040e091c06c410f805604440878391026205bc24782211c0208ac16c418f8e1246ba087c1110056076c15a811d0a9a0434087817302df0e2c1209571050618c4317831e821f05bc179810e82df31840b7891d0f3a326a087c2eb021e2fd448e82f88263076c2a68172825309dc13c8867051d00ae088811d0056076c2a6812902623c740c78f11045e2d54389871d00023c641158a36845f338c6708173230e1c345c0418f8a9a0e140b9412983b60ad42a6853716d201ac08e810d172624f4538402b823a00ac0ac8688805704742a6811100560d245aa81730d120c141c2939f2c424a7422c85a50d3e044c998818e80571a242a6811100ee04741ec802b2c424a740b98305070a08bc9a386671106044a015c54d2c4204a40d781a90056096c0b941298a9a05cc12d89a50e5a1c0a088c11d036606b40db811103b6153415a812904ba588415686db01323aac03680eb21da2ca2156c11d16aa05cc98289a484bb047419f88c72c765aac12e83a507b20b5212ed4c302e504a6088811d0d1201ac0948f991d5600f491a4227a06e410c17090568223076c088811d0a9a0ad404a808f01d605fe2d2817f262a421a0bfc5a50dca420c92241118a9a023c0db81ad036601dc12e8111087205ca0b5c16b044e05fc697425d81da04740869273055a0d6417388d5280609740f8882886b31a241ac42ad823a046c24680a524e6) (ReplayFast.packedGroup 6 0x205a072c0090b1a478c09a90ec818f00242c6937121da04d406340df81be0cd41978f5c81bf448c1638f4081b735cc00440d38962037a05ec38d0e7902e6096821c813f483c0044051a9660022019c09f00a228fa004c00900660c3439d81368013002431a8033016b196400186508137025c32c407f87ea458c9cb4009816a1cfc0048033023e0c32004c09b00fe045c00481e904d202e451a94e4817300cc186807f022e055c05a80f505de43ca05ac1e90726026a004c603006602d467486810cca54a400440b5806656fc004409b81360022043c0871e2e40f4176902e813700cc9af4089811209ca019c353001250cc05c809b0422080c05a8157060e02f401982f510fa051a05ac03300120fd403f8117003e0e240d08415074e02d407f817b030e0d8c2a78958816b57ec09e829306c5026e00485c303d1014e364813f045a050200cc86300163f32004c09b00fe045c07a822307ce0064101818500a602d417f800902ae0bbc0934019803201fc08b80f50136088c17f80d30ada0842069c0b50d4e1d0405a86a700fe045c68893ad03c902e603f8196815f020496140a9a65a06b4440409ba72205b2040c043046901fe09780b880f7163424385a5040a0c3c12b405183ce027c525401d851a0802002c0330a9a01eca95926d00a2187c3428195015a036c04a838b282e023c02d803f24ce483c07380050d1205d400e958f023603ac9208b5702c501ee028803301b602542a6926d0716505c047805b007e0a142df920f00f6001403f8175003a570cac7811b01d646a4920826720ad01fe1628033065e06542a6926d00a20e2c0df902e80f700cc2a6920f000a1a22028c03300a20014a48405180661534936805b032a01ec0e094172d0e54742c7828500a20f5c072407b806615349368195010606ec3a681d50266200c03d405b806615340ca949124da256400280110d12016c041807b80f601ac11c407b82661914344806b02220cd47a9405b8b5200cc2a68195292201ec0028959034210142df81c1282e02440ba801d0296016a03dc1d7003e53dca60405ba4da00442028363074a0ec41fa94c100b603a40f7810e80b70e94936801101a601fc02c86c1021d016614c809a806f04e46c08be2806700dc02d8081012e002403d873f111e0164054803280f700dc02d80af049a020404b808b032a0d8c1d88059298a031403d40598926094c02c407b806e016c0408009012e00cc39f80af0122022c09a857522a203e4051807b01d103e60ca8037049a0dc402d80af0102022c04b83630766009c2d484c70a4e001402c40af849a020404b80090b520edc182830b0926123407f94c5018a131c01994f71af208c2019c741006603ea02dc037049a06541fa822f02b2016a01bc03702b200dc02dc0b9022d00de0298183071200dc2d48195286655e49cb81b90d120cc41d680790a3e145c0a0812b25c21d2a029c0530033016c07c8018806f09640ca81c1070a0e241c58081001202bc01b81790066223c1484259832a096c0e040ad8cb20e2c001825880b309340408059015908be0458097003e08bc9cb425b87121cfa05dc657146e02ea12cc24701761942128d30b0371032611486c105120322126c38b0105091e32c8003235d08e619582951e7d016604b8058846b01240a04233856227f20efca3f137a02f44fe40b98172077a118c0590e7e0c44858881b1f410146a988050845f0e9c1b1422d865a090a114d1f7000641f210ecb570d0a417a10cc28b04fd06161e38018820f04d426084b10d86037a076c0ed065e0b4489540eda23a0c04885409f86860d1c662409b80ea2f8a046c04f17c5021e043809b064640b2016c02d1a7e2e0a02fc1070255000e301864f0b9e009c02f830d01da33141a38a4b00060a5424b833505a2377c820809f04da3d447b085b5027e023410e409f861a0d1c525849705a2410404b8ddf066a0a540138f511ec21e842da824d027d000e303809f000609b410a40038c0e027c00182650429000e02f864f01da33141a386090c06181c04f80030c0e180c03a4003a0663ffc525826f026a40348168feb1f2218b415e84cd00060c7204fc05f0c9e03b466283471496025c02f864f01da33141a38a4b061a181c3018605013e0cac09f80ff00fa15340c29118813f0d1c5258f3f1e7a126c77c813f013e01f40c2c30d0a9a061408342159e260c0c816420b866a3c6a076c6070c9e017c076830c83e71adc35481f281db180c0c0405f83ce0d0c303860300be085408b405f83ce017c183820b004e181c301864f0ba2173c0469465012e0e4c0a0813f259655e410c86a50b6a0874103405f8416182430386030c9e060425880ab0bfe5a8c108815700be1ee44e58223012e0e4c09f92cb04de03b4188823505ca0fbc8f3405f828e1e14a3482030722017a10ac181147d082e301864f04161adc46d420ba036193c39e420783b61adc35490bb066a3cba0f9d0bb05a2431a0edc1db05a20c0c79e41dba2160cd47a441d183a23c4c1978f1883a30b1c19a903083372de45bd8a6710fa2d820c2d4f507225354491417387f6219ca0e927a81b7153406d416f845a2a7a0b1d143058a44e20aacf2120760bb482341278b42049a09dc1c30e9a04ca098c07301fe12ec491802302ce1032095c12b221a0c0c79f412b866a)))) (q (q (ReplayFast.packedGroup 6 0x3f3405e8207014d02f605e8842814f46b402f4057848a044a01dc0c9004b19a400986c1004a032c0978027009a06b40d7942d0226219c94c82770a3212fc09f866713d5009606580c90d821af4a16804d0076043405380fd009a06dc0d980cf022e219c130933f04e2176411080572482009437990bd065e435208bc1b3036e03f4433933f1f1a0dc419f89eb03f201ac01290da819f182c3698689255a588436d83d904c20ce4110969e814f0324065804d007650b43608113019e06e4053868901eb0e441c2829e819f219c01781b504ee27ac9a38b29008a49740bf40a7809a1b040dc80a707220e14061c707015307e406f40a7809a1b040898867014e1c1c12c80df0fea4d1c09640a7aade01ac02bc117206d00ee06580c9009a19a400986c102ae05b409780270076219c0548057034211642ec96210c7a250c06180a7028204fc10480ab019e0aac154813104e659040d5819a814f250c0db81b301220dc420080a7035603d2053c3d9039500ee06580c9009a50b435e86c102ae009c08981b70366025c048817d044e029c3b4833f054e259c19e8707061200ea053c08b036606dc0268669002605b409781230e0e07c40ca870303d21784a1284930f16029c0fe41958bb218fc4a1896d12ce0762091c097036606dc35e86c102da04bc0ca806b0077024404b808b067e515c15381231d16259c32183af007625bc70c419581160134a12954b1286124c3c581d9014e0ee4b27417d8122025c04581b3036e19a400981570c164c9c3698689255a588437082a328760f64710837105d2224410e840082e342dc18090b2822f0cbc82b40f39e120cbc78640c9a85a03243ff80b501f903263ff80c881bb01cc0e340c98892032c0978669004e00cc064801301e6037409f40f3820a071a06ec01504c1032ea168249021d03260409352814b1b048d7409b8d82052a04cd36f00fa04fa04ac1170479020e317802880d30e4c041400d802a003404a816301d6110202ec16301d500760b180f0802b00340348099002a099413681630296084401f804d019608a405086a70d1240748198fff206a40dc02e8713003902660b1810e80d3058c0878163029605d404d81d7009a08940068033052a088c13586bf01e600da02cc0a10d1100560b182110462032a006c163002a02940ba809b000a02640208069021e088c0b181d7009a08940ba809b001a56cc31981d7044a195c28d805880d308440ba852b01ba03c200ac0a502c601a40368005002a03c2052c0c902ea058c04d80a50106407a064d36d02ea058c04d80a5207e1c840ba8163013602949b6912503de201c38e9126814b010c9d94037856200da00ac5310c6205f2006c00d002a0262050c1950c66058c00280b5034a095432b8391014208b40c2814b038607042b486bf02e214a418a817b0192029410f855108020ada050c1950c66069432b8253009a088c9b6883d012a023c04b8009004602841588058834b06540b1817500060694041806d28ba026ca8e41a5832a18cc05a8005066606941bb81630c0a181c0018609009a088c0c2814b03aa15fc35f81a7006251fcb1896451c821cac5aa814101562e0412588cd14d50696002800325f61824302860702c63984711814b0d7e08ac01882d702f607fc5aa419582ea058c108852b032a0ccc0ba8163042214ac4018631034a013432b839112160b0a0d2c16302ea05c4108852d034a4b0c043419582c60654108856a8303032c05a85731015032e0ba80b5048e032a08dc6890ed201c611c8f53066a4462026c1630296061408f8249030a01c40268163026606c40d281d5264e058c32d4071830a047c0b1814b0492046c0b1824d04b64c9c038411b849a096c0b181bd030a047c6c7814b049209741ae811b0e3e060212ec52903c1096e0c2811f1b1e058c041826d021d09360c2811f285a093212cc15707c509360b1814b030a047c09982498d82180c3ff8650809b01346b840a181ce02848ae423582b2026a08dc23505fa046a11ed02f05a240f2025c63d009508d687482d121c506060c091070602444a0c0c2d1065e4492004c181001103360668008835706ac0044231892a002203bc077001103860708008845f0a74004417f82fe0022116c34d001106260c48008844b42140044223a4ce00220f1c1e3001102ce0598008831b063400441d583aa002210ec2870011085e10b80088423525c00441d783ae0022102d4c10011074e0e98008840754ac004402980520022100d0ed001107bea69800883d308f400441e78eea00220f2c8a1001106fea388008837735ec00441978b6e00220c2d4910011060e954800882f746a40044179a3ca00220bac5a3001105b62d9800882c7153400441598b4a00220abc7390011052e2df8008828f16f400441378b720022097c5b50011049e2c78008823f1634004411b852a438204dc0090136534c08d903d00220b44817411b8012026ca698011022f0bf414a902c813700240488097022e4dbc31985bf000a525c04d86bf0cae46a419980ff0449026e04d81178012534c008810e82230b1481f40d981b2092207dc32b226503ae936800881cb03e403680e480f70024243807b01d503e600480c723ca039409a80f8800f002401385a50b1a042c00385f481f34c546bd40eb801216343e884b30102) (q (ReplayFast.packedGroup 6 0x14c0b6812f00a1015604092f880a304fc0a0802701ae044c0688293026206e2023c0390006008c0b185d30b9e011c0a0813f00a604bc0f8805101ae0214a7c40518022183414994d10d85011e2e7803902c6098403d80fc8073008c00181830042058c0578039036606b404b80bb0c0a51743048047035601441ab8078808f1da47de908121ca0c6c5b0403982c6007e04c80af01b5000e011801f0cb202b400180970322061c16c8141027e011c4cb401f804600e49cb83f5003e0e9c0398055011606b404b836280e74e5c0b1801101024be40f88079035a0a4c0a04039804601cca118011010245e440b807b028204fc06780ab01aa031414980390372388cb14892280e7008c0b1805500c306b41a080fc80ab058c0a0813f0226219c039827708b218f41b8829312ee1ffc11b80bc8047058c0db81af028204fc05580230022018406e8055015a0e1408980730982056400d845901b21ffc063803880ab03740308023002206dc09f816300aa1964089807308b21ffc31e80cf03ba037a02ac0dd00c2008c00881b7028202ac09f8163072201540898867098202240ac801b018e036401c405581ba01840118011036e058c04c818f016a01543ff80c703b903760db80230022058c06b809901b7008410a40d7827e044c02984c1014b00ec3614061804600440db813f02c60e4c1c7838900c2055c06e824280c3004409f81630cb2044c03984590ffe18f406389f501bd008e0db8141015606d40b18e9101a2008c1c9838f00c212a406380a501923182052c157022901860118393036e058c226838900c2055c0f240618cb202a2011c1b51d22058c01181688073058c0ec81cd03a6318443e8c9e8047058c07a4021886200e400481630072008419782d1207e008c168803902c6008406981ad1f8a06dc0d980610c0a3ea48218793203d01860db8097035a195c51b80bb0c6a31e4030834f0696428a030ce8d2125008e0b1803900420b4424b904080430cbc218809910ce0684004931508b21b0c01085db0b9e33140ce8023092e03bc853883b228100e619783350862009c0b1811d0cd2004c06d8491023e03a40a0813f007202644338073262a116425f8f2d1e4e095c7ac86190c7a0afc0a786b101be03cc127835500c208fc404403981d2050406d8491066a0b4421880d7025602947818039087a13f43fb877b01ee06bc785814502ca0c4c19087f51e4503de781813f028212440dc8f3300de1dac0a18256814b03a421880d70256036c19a82d1036a3ccc21881130c060794052871300a9035e07484310226036c0a080d713520792074c0db086203960b180e481c74dbc98a86c681b700ec19783350862058c06d8f5f01bb02640aa40db8076058c06d80dd04c222e43ff40dd865e0b4489840db8076025c0b1809926c602ca06cc127028d034e19a8f14819f02f435986b700423cb4181923d2185031e06380cf004204fc2608113019e008406386a7027e004404092f924ee041400340cf818e1a9c02280b50c6602bc10340c780f6031c6ef80cf01da0084036931501b204bc01384b8819f01ec06386a705a6091c02280b520be18ccaaf80cf218a0b4485c40cf8d62084c389914c818f033c03dd3b700f6031a067c0cf00421adc3598e5b216e036472c82d1025e430c03684b92629033e3538045016a18cc0f940c994de2e4443e8b96817b033c05e80c903b5033e05e80cf1e920c047ab40cf858e0c0c89540cb8946070a05ec20b1bbe02f406580d3019e036c0048049014e4b0c07d40a7814e0022069ced31d2a181c12a40cfa066032c05e809f23f603ea065c0bd1e7a3d5c064c607087e181c22280da817b0b1c79e80bd058a3d4205ec09f017a14546838ddf03c502f66838ddf01460f12053c1630147036c0f1804925f2174c2e785eb09e9027e0b183c4812701b407c405f86023efa02dc301058e3d3202ac055066a0c0c88740598602412200ac159002a07bc0084015821e025400a80578c6602d200ac10f02961afc0ab80950892026404f80570afe049c9a2810b002a028402d81ff00e2050408d872b06ee02ac466816e80af052c0ab8058808b18bc05a4023892e0cbc868401b8036132409f806d02da132c09e80a3007a008c9c3803b008a03a40b181b3012e06b422c815320960d6c2e783a71119011600d813f0366038a00dc04501fe006c02b803b0022017c04b8659046e03b202fc0110076050408982070cb2029c37780e307d203a202bc01b01fe04140b6812f004e12ec02b84bf039e004c323802302c6219c4818093046d015e022801b01fe04bc01d80270aee03dc06e85cf00ae003c22180e301d2041c0a04057825e009c2bb810503d9011600d81b301fe04140a080450046059c074401b81fe0414097803b004e0b0402b8023017a006c3a6814d097e044c05a82071246588402f401b8076041402b801b01fe008c01d80bd00ae0b04097802702c606e42208199019228d406580210226219c25f852502a2037c1ba89f4819719648e9873c8193032413486588193050415282a1128604bc01d80270042044c6628867097e05441e1841102c207340ae80ef01920b1c78940c9823a3cec88f909f25ba42da05ec135056247ac0e480d280af003c486401b820a0b0407f812f0076009c00d8023029e12fc0d680570cb2) (ReplayFast.packedGroup 6 0x5e08f91a52af203840c4862503c5000e9cb8015001a005c0108389003a0fdc1d38173000500861c48017002a55c4a908241035a25b200bc3f7000a02d432c80450c6a466ca904007803a040c00b8006803b00540088019800a00ca00ac00d002a08d40178005021a007400c8025272e0f544fe8a4b01d628fc34280e716ae00847b890cd05ca214a012c019000a005411a801d14960034034841d021a00bc383812d01d600941ea841507f2274c01090cf005644ec42e93bd2b86068c0c58a2880571abc35591370492417a00cc01500d208d400e91a5001a1074015801901d6009200cc3f7002a01a420a83a905ae02748d2801d001a08d4086802f000a01fc10781f1236603ac0e28041003100ae00a8235003a01a48d2800d083a03ac012824113d50096383802a803b03ac00e800d002a08d4034810d005e570c07380b707aa42949cb8707006a068c10c936f215100760068015046a01a420e810d00764ef400e83271ee100760068015046a00bc012401981ce006200ac01502320074075800d078900760998015803a003400a401d800a091a00ac015032500660108018801b00340028163030100360168031001a112400e403180ba4eda016c031005a0e4c4f58163002900c6016838f071200d4aed802d071200d40b181fa805b058c0758163027500ae0ab80b8804b077c012804f01622af2012c08d03bd00661588030800b0064016802b0d4e052c0028025010e046436081e7268e47ac01e4025818209b401c4005805a052c00c80050d4e00dc01280c104c203ac2ed85cf0c72067c01d821a806f052c03e822902f50096002802d026603ac1e24019800a00dc012803f10ce01248f5801904ea010c11d8260809300b4075403f805a00ac01f811f266e00a435e8196807f0134012403d802a0b3c1194025806e0014016802b007a05e401f813304c2176c2e78639033e086c01286c6807f0054086936f00fa04940bc801500763bdc51f83271b0100de0168015007e00ac0028049021a0c9c01b81330096098201bc17926de18cc09286570076182401b4049807a00fe01f8049009b00b4002804d1f9e032a026c1190086110c30881f103c1012601f802d009200540218eab04010126016803f0232020c96b403f805a03ac00283c4807b00b404a402b805a00aa01cc03d05fa0162015c02b007203c40759436807b044481e4039807200f4961803f023e026c2778136807f00e401e8005002a00bc59480b702fd00e6002802b00720464028814a8073021c0fb81188057001400a802f01d60054594845910c6173c77d8133016e00f40bf400582ea058c0f7802b082e47ec0b18005087e0ccc0324031827227f2015c163005604cc01c80f08057058c10181850446005405086890056052c04a8229089214a49a2800d019a01c401880772c664902015c1630296058c00a81850ac605d42958449001a1a240389241009a0024111803f04524d1c0bd86a301ce02fc015806a80731124006402d805a058c008802f0072006c00f91fb001d007e00f800e8073009c0ac8049013e002c0f28ce1058e376c6cb803880930744431807d00920794028c229007101260e8815916523bdc51f807500761aec10b84ca805b058c008802f004e00b4097804900aa0984036937100a2478c01e8ed080ab0124016812f035a058c008802f00aa4944a118201266e00a40c680670d3e28d40ad40558092014e00f80fc80a301b498a9371014e478c0dd867b029101269db802d0022012499f80fd02c61c1c9c8933f02da06dc0d6822906ae05ac0479282809300440b18192805b06dc0b1802d267e09849b785e2805b0794090401f83ca08a4014400f803e0c0c163903e8017047c05184a5102e00b4007800b052d011e10680508073121c0ac89030051008e93b8028800700a41008003273a0daa010c53d1489000e0b18023000600e40d48021035a0124086820d2846014c0848689008d014e0bb934713ba07d44f14049804e00e40c88003094e50dc0ac8048804700e40108003035a0144013819100a605b40978023009250da011c029285a008a024c04909424be43b985d3126d014e00180b300a3358c94c83c50af606ec28c811f0bd9011e03582bb20860c9478e403982c60a7a016c49f2859008e9a3827a8043000c0d6814100924be42e98519286e04fc013806f0ee6078a001c02300060082011c1ad0226148442380a8804306b40898521021a211c37980de803f3c641808f148037085416880d28023058c00180110036025c480829a8037058c00f80118006008c0b1802d0366025c048801b284600448bc9371102e485c748833f0e120764063802118c22dc45cb8b9105ee29ba010ce910306057c080805f1f81006e016808b02c6006c07e8093262a0294071401b805a00840b18039003604d4258804702e203b435b8cc509363e0c1808f7e808f058c0168039020e006e0b1802d0116039407e9315003608ba01cc0390ffe098407e4039812603f2016c0030046058c09480c302c6008c001802d025205040559423002202048bc881701aa033c064806318c20cdc5bf402d825204fc08e87070186508c04088170d8602f4260944903f2016c84790a121aa00b47ae40038046000c01c8047012e09e4a118050808f00e4011800302c6011c02a806100a3))) (q (ReplayFast.packedGroup 3 0x8d2000c001083a000400a800d000a05b4013801d000e005c00181ad003d000e002800d002a00040b68027003a001c00b80030036008c90b401b800a003400a800102da009c00e8007002e09440074017a846011c96f886726e2002c13a9223053d001e00e801502da001c001800d000a004c0d6927d002e098424381790c72200200bc0530039004e00d805703a10006000800d089900060028389000e0034000812d068627d2004c1590015001e00880148007005400181bf036a192a001c003004e001c00e811f07ee003400281e522be005c2098013031200241409423055d004e334801303c607ac13e80e10c49) (q (ReplayFast.packedGroup 1 0x58c00781d1078a056400582c719c1001e00280270006058c00880331bb6003c00481d080030014000820480070004002873d0006079400c40038022) (ReplayFast.packedGroup 0 0x2001c002804500ae00a48fd80030025001e00380270006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37145 : (runProg 6 (evenMask 217) (s37145,get4 s37145 0) p37145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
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
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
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
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h40 h60 h62 h63 h64 h76 h80 h88 h100 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s37145 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,(R (R Z7416 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z776,(R Z4816 u100 100),Z776,Z776⟩,⟨(R Z1604 u127 127),(R Z5522 u100 100),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2532 49),Z6362,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z163 u12 12),(R Z4012 u100 100),Z7528,(R Z163 u12 12)⟩,⟨(R u93 Z1070 93),Z5096,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1838,Z5693,Z1838,Z1838⟩,⟨(R Z2782 u126 126),Z6528,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z331,Z4327,Z7730,Z331⟩,⟨(R u29 Z1261 29),Z5235,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2158,Z6006,Z2158,Z2158⟩,⟨Z3045,Z6754,Z3045,Z3045⟩⟩,⟨⟨(R Z534 u12 12),Z4607,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1440,(R (R (R Z5371 u20 20) u62 62) u126 126),Z1440,Z1440⟩,⟨(R u45 Z2330 45),Z6182,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3427,Z6994,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R (R Z7437 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z920,Z4840,Z920,Z920⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5552 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2579 49),(R Z6398 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4134,Z7599,(R u65 Z226 65)⟩,⟨Z1127,Z5127,Z1127,Z1127⟩,⟨Z1957,(R (R Z5741 u62 62) u126 126),Z1957,Z1957⟩,⟨(R u103 Z2829 103),Z6564,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z356,(R Z4384 u100 100),Z7756,Z356⟩,⟨Z1327,(R (R Z5266 u62 62) u126 126),Z1327,Z1327⟩,⟨Z2224,Z6046,Z2224,Z2224⟩,⟨(R u60 Z3072 60),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z557,(R (R Z4714 u62 62) u126 126),Z557,Z557⟩,⟨(R u29 Z1477 29),Z5418,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6246 u88 88),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3493,(R Z7127 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3795,(R (R Z7456 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z967,(R Z4884 u106 106),Z967,Z967⟩,⟨(R (R Z1760 u100 100) u106 106),Z5602,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2617 113),Z6438,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z275,(R (R Z4184 u62 62) u126 126),(R Z7653 u88 88),Z275⟩,⟨Z1158,(R Z5173 u106 106),Z1158,Z1158⟩,⟨(R u103 Z2022 103),(R (R Z5805 u62 62) u126 126),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2877,(R Z6600 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4462 u62 62) u126 126),Z7833,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1358,(R Z5314 u20 20),Z1358,Z1358⟩,⟨(R u60 Z2248 60),Z6084,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z3314 u126 126) u127 127),Z6846,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4769,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u93 Z1498 93),Z5443,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z6296 u16 16) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3546,Z7281,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3868,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u1 Z102 1)⟩,⟨Z1023,(R Z5073 u20 20),Z1023,Z1023⟩,⟨Z1822,(R (R Z5648 u62 62) u126 126),Z1822,Z1822⟩,⟨(R u49 Z2694 49),(R Z6478 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z294,Z4232,Z7688,Z294⟩,⟨Z1203,(R (R (R Z5206 u20 20) u62 62) u126 126),Z1203,Z1203⟩,⟨(R u40 Z2049 40),(R (R Z5970 u16 16) u80 80),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z6680,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z479,(R (R Z4547 u62 62) u126 126),Z479,Z479⟩,⟨Z1395,(R Z5341 u20 20),Z1395,Z1395⟩,⟨(R u109 Z2313 109),Z6128,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3353,(R Z6877 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R Z718 u80 80),(R Z4790 u20 20),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1554 29),Z5477,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3596,(R (R Z7342 u64 64) u88 88),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,(R (R Z7421 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4822,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5528,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2552 113),Z6374,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),(R Z4023 u106 106),Z7547,(R (R Z167 u12 12) u20 20)⟩,⟨(R u93 Z1088 93),(R Z5108 u106 106),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1906 109),(R (R Z5703 u62 62) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2786 u126 126),Z6536,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u103 Z335 103),Z4334,Z7735,(R u103 Z335 103)⟩,⟨(R u93 Z1287 93),(R Z5240 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2198,Z6014,Z2198,Z2198⟩,⟨(R Z3049 u124 124),Z6769,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4651 u106 106),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u76 Z1445 76),(R (R Z5377 u20 20) u100 100),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2336 45),Z6194,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3455,(R (R Z7068 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R (R Z7442 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z926,(R (R Z4847 u62 62) u126 126),Z926,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5570 u62 62) u106 106) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2589 49),Z6410,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z244,Z4145,(R Z7636 u88 88),Z244⟩,⟨Z1140,Z5139,Z1140,Z1140⟩,⟨Z1969,(R Z5757 u100 100),Z1969,Z1969⟩,⟨(R u40 Z2843 40),Z6576,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u40 Z363 40),Z4398,(R Z7781 u64 64),(R u40 Z363 40)⟩,⟨Z1342,(R Z5273 u100 100),Z1342,Z1342⟩,⟨Z2235,(R Z6054 u88 88),Z2235,Z2235⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z6819 u88 88),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4752 u20 20),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1486 93),(R Z5424 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6256,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3500,(R (R Z7193 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3813,(R (R Z7468 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z972,(R (R Z4896 u62 62) u126 126),Z972,Z972⟩,⟨Z1765,(R (R Z5610 u100 100) u106 106),Z1765,Z1765⟩,⟨(R u60 Z2645 60),(R Z6446 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z282,Z4202,(R Z7658 u88 88),Z282⟩,⟨Z1167,(R (R Z5181 u62 62) u126 126),Z1167,Z1167⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R (R Z5841 u62 62) u106 106) u126 126),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R (R Z2892 u88 88) u104 104),Z6638,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4476 u100 100),(R Z7841 u64 64),(R u65 Z434 65)⟩,⟨Z1364,(R Z5318 u20 20),Z1364,Z1364⟩,⟨(R u60 Z2256 60),Z6092,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3318,Z6851,Z3318,Z3318⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4773,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1502 29),Z5449,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2497 49),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3559,(R (R Z7305 u16 16) u80 80),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R (R Z7486 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1030,(R (R Z5078 u20 20) u100 100),Z1030,Z1030⟩,⟨Z1826,Z5657,Z1826,Z1826⟩,⟨Z2734,(R Z6486 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z298,(R Z4254 u20 20),Z7698,Z298⟩,⟨Z1210,(R Z5212 u100 100),Z1210,Z1210⟩,⟨(R u40 (R Z2054 u39 39) 40),Z5978,(R u40 (R Z2054 u39 39) 40),(R u40 (R Z2054 u39 39) 40)⟩,⟨(R (R Z2997 u106 106) u126 126),Z6696,(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4555 u100 100),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1406,(R (R (R Z5350 u20 20) u62 62) u126 126),Z1406,Z1406⟩,⟨(R u109 Z2317 109),Z6146,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3373,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3373,Z3373⟩⟩,⟨⟨Z722,(R Z4795 u20 20),Z722,Z722⟩,⟨(R u29 Z1564 29),(R Z5490 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2519 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3617,(R (R Z7400 u16 16) u80 80),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R (R (R Z7428 u16 16) u80 80) u88 88),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4828 u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1639,Z5536,Z1639,Z1639⟩,⟨(R u113 Z2556 113),Z6382,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u76 Z178 76),Z4036,(R (R Z7577 u64 64) u88 88),(R u76 Z178 76)⟩,⟨Z1099,Z5115,Z1099,Z1099⟩,⟨Z1924,(R Z5718 u106 106),Z1924,Z1924⟩,⟨(R u63 Z2802 63),Z6548,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4362 u62 62) u126 126),(R Z7740 u64 64),(R u103 Z342 103)⟩,⟨Z1304,Z5247,Z1304,Z1304⟩,⟨Z2210,Z6022,Z2210,Z2210⟩,⟨(R u60 Z3055 60),(R (R Z6782 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u76 Z546 76),(R (R (R Z4667 u62 62) u106 106) u126 126),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u76 Z1453 76),(R (R Z5399 u20 20) u106 106),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2364 109),Z6218,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3462,(R (R Z7072 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R (R Z7447 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z933,(R Z4859 u100 100),Z933,Z933⟩,⟨Z1712,(R Z5588 u100 100),Z1712,Z1712⟩,⟨(R u113 Z2603 113),Z6422,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z261,(R Z4162 u106 106),(R (R Z7642 u64 64) u88 88),Z261⟩,⟨(R Z1144 u88 88),(R (R Z5146 u62 62) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1973 u104 104),(R (R (R (R Z5772 u62 62) u100 100) u106 106) u126 126),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u40 Z2850 40),Z6584,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u40 Z372 40),(R (R Z4416 u62 62) u126 126),(R Z7786 u64 64),(R u40 Z372 40)⟩,⟨Z1348,(R (R Z5283 u62 62) u126 126),Z1348,Z1348⟩,⟨Z2239,Z6064,Z2239,Z2239⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z6828 u64 64) u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z605 76),Z4756,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1490 93),Z5431,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6270,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3521,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z88,Z3824,(R (R (R Z7473 u16 16) u64 64) u80 80),Z88⟩,⟨Z983,Z5060,Z983,Z983⟩,⟨(R Z1791 u39 39),Z5619,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2675 u100 100) u124 124),(R Z6458 u88 88),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨Z286,Z4211,(R Z7673 u88 88),Z286⟩,⟨Z1193,(R Z5194 u20 20),Z1193,Z1193⟩,⟨(R u40 Z2041 40),(R (R Z5858 u62 62) u126 126),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u113 Z2927 113),Z6654,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4506 u62 62) u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1374,(R (R (R Z5325 u20 20) u62 62) u126 126),Z1374,Z1374⟩,⟨(R u45 Z2297 45),Z6108,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3323,Z6864,Z3323,Z3323⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4779,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1508 29),Z5459,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2507 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3570,Z7309,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R (R Z7511 u64 64) u88 88),(R u65 Z126 65)⟩,⟨(R Z1037 u88 88),(R (R (R Z5086 u20 20) u62 62) u126 126),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u40 Z1830 40),(R Z5668 u100 100),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2763,Z6500,Z2763,Z2763⟩⟩,⟨⟨Z308,(R Z4278 u20 20),Z7715,Z308⟩,⟨Z1217,Z5218,Z1217,Z1217⟩,⟨(R u109 Z2122 109),Z5986,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z6708 u64 64),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4568 u100 100),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1410,(R Z5359 u20 20),Z1410,Z1410⟩,⟨(R u109 Z2321 109),Z6156,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3386,(R (R Z6939 u16 16) u80 80),Z3386,Z3386⟩⟩,⟨⟨(R Z747 u16 16),Z4801,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5501 u62 62) u126 126),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2524 49),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3632,(R (R Z7405 u16 16) u80 80),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u65 Z26 65)⟩,⟨(R Z904 u20 20),Z4834,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1655 u80 80),(R Z5542 u100 100),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2575,Z6390,Z2575,Z2575⟩⟩,⟨⟨(R Z190 u100 100),Z4122,Z7586,(R Z190 u100 100)⟩,⟨Z1114,(R Z5120 u106 106),Z1114,Z1114⟩,⟨(R u40 Z1937 40),(R Z5733 u106 106),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2817,Z6556,Z2817,Z2817⟩⟩,⟨⟨(R u103 Z346 103),Z4374,Z7751,(R u103 Z346 103)⟩,⟨Z1315,(R (R Z5256 u62 62) u126 126),Z1315,Z1315⟩,⟨Z2219,Z6030,Z2219,Z2219⟩,⟨(R u60 Z3062 60),(R (R Z6787 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z551,(R (R Z4687 u62 62) u126 126),Z551,Z551⟩,⟨(R u29 Z1469 29),(R (R (R Z5406 u20 20) u62 62) u126 126),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6236 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3467,(R (R Z7079 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R (R Z7451 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z958 u20 20),(R Z4864 u100 100),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1735,(R (R Z5596 u62 62) u126 126),Z1735,Z1735⟩,⟨(R u113 Z2613 113),Z6430,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z265,Z4170,(R Z7647 u88 88),Z265⟩,⟨Z1148,(R Z5158 u106 106),Z1148,Z1148⟩,⟨(R u103 Z2015 103),(R (R (R Z5781 u62 62) u100 100) u126 126),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u40 Z2859 40),Z6592,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4429 u100 100),Z7824,(R (R Z401 u80 80) u104 104)⟩,⟨Z1354,(R (R Z5301 u62 62) u126 126),Z1354,Z1354⟩,⟨Z2243,Z6076,Z2243,Z2243⟩,⟨Z3310,Z6841,Z3310,Z3310⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4761 u106 106),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1494 93),(R Z5436 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6280,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3538,Z7248,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3858,(R (R Z7477 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z988,Z5064,Z988,Z988⟩,⟨(R Z1815 u100 100),(R (R (R Z5636 u62 62) u106 106) u126 126),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2679 u100 100) u124 124),(R Z6470 u88 88),(R (R Z2679 u100 100) u124 124),(R (R Z2679 u100 100) u124 124)⟩⟩,⟨⟨Z290,(R Z4226 u106 106),(R (R Z7681 u64 64) u88 88),Z290⟩,⟨(R Z1197 u88 88),(R (R Z5198 u20 20) u100 100),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u40 Z2045 40),Z5958,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u113 Z2939 113),Z6664,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z466,Z4531,Z466,Z466⟩,⟨Z1383,(R (R Z5333 u20 20) u106 106),Z1383,Z1383⟩,⟨(R u45 Z2302 45),Z6118,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3337,Z6870,Z3337,Z3337⟩⟩,⟨⟨(R Z694 u16 16),(R Z4786 u20 20),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z5466 u100 100) u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2511 113),(R (R Z6324 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3589,(R Z7333 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4006,Z7520,(R u65 Z130 65)⟩,⟨(R Z1041 u88 88),Z5091,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1834,(R (R Z5678 u62 62) u126 126),Z1834,Z1834⟩,⟨Z2773,Z6518,Z2773,Z2773⟩⟩,⟨⟨(R Z323 u39 39),Z4318,(R Z7722 u64 64),(R Z323 u39 39)⟩,⟨(R Z1227 u20 20),(R Z5225 u100 100),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2151,Z5994,Z2151,Z2151⟩,⟨(R u63 Z3011 63),Z6721,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z524,(R (R (R Z4583 u62 62) u100 100) u126 126),Z524,Z524⟩,⟨Z1414,(R (R Z5366 u20 20) u106 106),Z1414,Z1414⟩,⟨(R u109 Z2325 109),(R Z6166 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3413,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3413,Z3413⟩⟩,⟨⟨(R Z771 u80 80),(R Z4806 u106 106),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1582 93),Z5515,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2528 49),(R Z6354 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3639,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,(R (R Z7418 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4817,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,Z5523,Z1606,Z1606⟩,⟨(R u113 Z2549 113),Z6364,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z164 u20 20),Z4013,Z7532,(R Z164 u20 20)⟩,⟨(R u93 Z1076 93),Z5098,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1871,Z5694,Z1871,Z1871⟩,⟨Z2783,(R Z6530 u64 64),Z2783,Z2783⟩⟩,⟨⟨Z332,(R Z4330 u100 100),(R Z7731 u64 64),Z332⟩,⟨Z1278,Z5236,Z1278,Z1278⟩,⟨Z2159,Z6008,Z2159,Z2159⟩,⟨(R (R Z3046 u124 124) u127 127),Z6755,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z536 u12 12),Z4608,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1441,(R (R Z5373 u20 20) u100 100),Z1441,Z1441⟩,⟨(R u45 Z2331 45),Z6184,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3451,Z6995,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,(R (R Z7438 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z921,(R Z4842 u106 106),Z921,Z921⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5557 u62 62) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2586 49),(R Z6402 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4136,Z7603,(R u65 Z227 65)⟩,⟨Z1128,(R Z5131 u106 106),Z1128,Z1128⟩,⟨Z1960,(R (R Z5745 u62 62) u126 126),Z1960,Z1960⟩,⟨(R u103 Z2832 103),(R Z6566 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u40 Z357 40),Z4386,Z7757,(R u40 Z357 40)⟩,⟨Z1329,(R Z5268 u100 100),Z1329,Z1329⟩,⟨Z2225,Z6048,Z2225,Z2225⟩,⟨(R (R u60 Z3073 60) u64 64),Z6797,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z564,(R (R Z4715 u62 62) u126 126),Z564,Z564⟩,⟨(R (R u29 Z1483 29) u61 61),Z5420,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2409 109),(R Z6248 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3495,(R Z7176 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,(R (R Z7458 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z968,(R Z4885 u106 106),Z968,Z968⟩,⟨(R Z1761 u100 100),Z5603,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2626,Z6440,Z2626,Z2626⟩⟩,⟨⟨Z276,(R Z4190 u20 20),(R Z7654 u88 88),Z276⟩,⟨Z1160,(R Z5174 u106 106),Z1160,Z1160⟩,⟨(R u103 Z2023 103),(R (R Z5809 u62 62) u126 126),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6630,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z406,(R (R Z4463 u62 62) u126 126),Z7834,Z406⟩,⟨Z1359,(R Z5315 u20 20),Z1359,Z1359⟩,⟨(R u60 Z2250 60),Z6086,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z6847 u64 64),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4770,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u93 Z1499 93),Z5445,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2490 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3547,(R (R Z7293 u16 16) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,(R (R Z7483 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z1024,(R Z5075 u20 20),Z1024,Z1024⟩,⟨(R u40 Z1823 40),(R Z5653 u100 100),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2708 113),(R Z6480 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z295,(R (R Z4246 u62 62) u126 126),Z7690,Z295⟩,⟨Z1204,Z5208,Z1204,Z1204⟩,⟨(R u40 Z2050 40),(R (R Z5972 u16 16) u80 80),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R (R Z2994 u124 124) u126 126),Z6690,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4548 u62 62) u126 126),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1396,(R (R Z5342 u20 20) u100 100),Z1396,Z1396⟩,⟨(R u109 Z2314 109),Z6130,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3355,(R (R Z6886 u16 16) u80 80),Z3355,Z3355⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4792 u20 20) u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5479 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2516 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3613,Z7381,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4824 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5530 u62 62) u126 126),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),Z6376,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u76 Z172 76),(R Z4024 u106 106),Z7552,(R u76 Z172 76)⟩,⟨Z1095,Z5109,Z1095,Z1095⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5710 u100 100) u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2787,Z6542,Z2787,Z2787⟩⟩,⟨⟨(R u103 Z336 103),Z4336,Z7736,(R u103 Z336 103)⟩,⟨(R u93 Z1292 93),Z5242,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2199,Z6016,Z2199,Z2199⟩,⟨(R (R Z3050 u124 124) u127 127),Z6770,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z543 76),(R Z4654 u106 106),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u76 Z1447 76),(R (R Z5378 u20 20) u100 100),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 Z2338 45),Z6196,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3456,(R (R Z7069 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z37 1)⟩,⟨Z927,(R Z4852 u106 106),Z927,Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5575 u62 62) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2590 49),Z6412,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z247,Z4146,(R Z7637 u88 88),Z247⟩,⟨Z1141,(R Z5141 u106 106),Z1141,Z1141⟩,⟨Z1970,(R (R (R Z5759 u62 62) u100 100) u126 126),Z1970,Z1970⟩,⟨Z2844,Z6578,Z2844,Z2844⟩⟩,⟨⟨Z365,Z4402,Z7782,Z365⟩,⟨Z1343,(R (R (R Z5275 u62 62) u100 100) u126 126),Z1343,Z1343⟩,⟨Z2236,(R Z6056 u88 88),Z2236,Z2236⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6822 u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u76 Z599 76),Z4753,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1487 93),Z5426,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2421 109),Z6258,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3501,(R (R Z7195 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3816,(R (R Z7469 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z979,(R (R Z4899 u62 62) u126 126),Z979,Z979⟩,⟨(R Z1787 u39 39),(R Z5613 u100 100),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2651 u20 20),(R Z6452 u88 88),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z283,Z4206,(R Z7667 u88 88),Z283⟩,⟨Z1169,(R (R Z5185 u62 62) u126 126),Z1169,Z1169⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R (R Z5845 u62 62) u106 106) u126 126),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2893,Z6640,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z440 65),Z4491,(R Z7842 u64 64),(R u65 Z440 65)⟩,⟨Z1368,(R (R Z5320 u20 20) u106 106),Z1368,Z1368⟩,⟨(R u60 Z2259 60),Z6094,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3319,Z6853,Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4774 u100 100),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1503 29),(R (R Z5452 u62 62) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2500 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3563,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z117 65)⟩,⟨Z1031,(R (R Z5081 u20 20) u106 106),Z1031,Z1031⟩,⟨Z1827,Z5658,Z1827,Z1827⟩,⟨Z2750,(R Z6488 u88 88),Z2750,Z2750⟩⟩,⟨⟨Z299,(R Z4256 u20 20),Z7703,Z299⟩,⟨Z1211,Z5213,Z1211,Z1211⟩,⟨(R u40 (R Z2055 u39 39) 40),Z5980,(R u40 (R Z2055 u39 39) 40),(R u40 (R Z2055 u39 39) 40)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z6698 u64 64),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z491,(R Z4556 u100 100),Z491,Z491⟩,⟨Z1407,(R (R Z5353 u20 20) u100 100),Z1407,Z1407⟩,⟨(R u109 Z2318 109),Z6148,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3375,(R (R Z6935 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z724,(R (R (R Z4797 u20 20) u62 62) u126 126),Z724,Z724⟩,⟨(R u29 Z1565 29),(R (R (R Z5492 u62 62) u106 106) u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2521 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3618,(R (R Z7401 u16 16) u80 80),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u65 Z23 65)⟩,⟨Z883,Z4829,Z883,Z883⟩,⟨Z1645,Z5537,Z1645,Z1645⟩,⟨(R u113 Z2557 113),Z6384,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z179,(R (R Z4042 u62 62) u126 126),Z7579,Z179⟩,⟨Z1107,Z5116,Z1107,Z1107⟩,⟨(R u40 Z1925 40),Z5719,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u63 Z2805 63),Z6550,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z343,(R (R Z4363 u62 62) u126 126),Z7748,Z343⟩,⟨Z1307,Z5249,Z1307,Z1307⟩,⟨Z2212,Z6024,Z2212,Z2212⟩,⟨(R u60 Z3056 60),(R (R Z6783 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u76 Z547 76),(R (R (R Z4668 u62 62) u106 106) u126 126),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u76 Z1456 76),(R (R (R (R Z5401 u20 20) u62 62) u106 106) u126 126),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R (R Z2381 u106 106) u126 126),Z6220,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,⟨Z3463,(R (R Z7075 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3764,(R (R Z7448 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z934,(R (R Z4861 u100 100) u106 106),Z934,Z934⟩,⟨Z1723,Z5589,Z1723,Z1723⟩,⟨(R u113 Z2604 113),Z6424,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z262,(R Z4163 u106 106),(R Z7643 u88 88),Z262⟩,⟨(R Z1145 u88 88),(R Z5148 u100 100),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1974 u104 104),(R Z5774 u100 100),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u40 Z2852 40),Z6586,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R Z374 u16 16),Z4422,Z7818,(R Z374 u16 16)⟩,⟨Z1349,(R Z5292 u106 106),Z1349,Z1349⟩,⟨Z2240,Z6066,Z2240,Z2240⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6830,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z606 76),Z4757,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1491 93),Z5432,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2467,Z6272,Z2467,Z2467⟩,⟨Z3527,(R Z7229 u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3825,(R (R Z7474 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z984,Z5061,Z984,Z984⟩,⟨(R u103 Z1808 103),(R (R Z5623 u62 62) u126 126),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2676 u124 124),(R Z6460 u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z287,(R Z4214 u100 100),(R Z7674 u88 88),Z287⟩,⟨Z1194,(R Z5195 u20 20),Z1194,Z1194⟩,⟨(R u40 Z2042 40),(R (R Z5864 u62 62) u126 126),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u113 Z2928 113),Z6656,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z455,(R (R Z4507 u62 62) u126 126),Z455,Z455⟩,⟨Z1376,(R Z5328 u20 20),Z1376,Z1376⟩,⟨(R u45 Z2298 45),(R (R Z6110 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3325,Z6866,Z3325,Z3325⟩⟩,⟨⟨Z671,(R (R Z4782 u62 62) u126 126),Z671,Z671⟩,⟨(R u93 Z1527 93),Z5460,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2508 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3572,Z7314,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3984,Z7515,(R u65 Z127 65)⟩,⟨(R Z1038 u88 88),Z5088,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u40 Z1831 40),(R (R (R Z5670 u62 62) u100 100) u126 126),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2764,Z6506,Z2764,Z2764⟩⟩,⟨⟨Z314,(R (R (R Z4306 u20 20) u62 62) u126 126),Z7716,Z314⟩,⟨Z1221,(R (R Z5220 u62 62) u126 126),Z1221,Z1221⟩,⟨(R u109 Z2128 109),Z5988,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z6710 u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z502,(R Z4574 u100 100),Z502,Z502⟩,⟨Z1411,(R (R (R Z5361 u20 20) u62 62) u126 126),Z1411,Z1411⟩,⟨(R u109 Z2322 109),Z6158,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3388,(R (R Z6941 u16 16) u80 80),Z3388,Z3388⟩⟩,⟨⟨(R Z748 u16 16),Z4802,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5504 u62 62) u126 126),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2525 49),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3633,(R (R Z7406 u16 16) u80 80),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u65 Z27 65)⟩,⟨(R Z905 u20 20),(R (R Z4836 u62 62) u126 126),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5544 u100 100) u106 106),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),Z6392,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z194,Z4123,(R Z7587 u64 64),Z194⟩,⟨Z1116,Z5121,Z1116,Z1116⟩,⟨(R u40 Z1940 40),(R Z5734 u106 106),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u103 Z2819 103),Z6558,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z347,Z4375,(R Z7753 u64 64),Z347⟩,⟨Z1321,(R Z5258 u100 100),Z1321,Z1321⟩,⟨Z2220,Z6034,Z2220,Z2220⟩,⟨(R u60 Z3066 60),(R (R Z6788 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z554,(R (R Z4702 u62 62) u126 126),Z554,Z554⟩,⟨(R u29 Z1473 29),(R Z5408 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2386 45),Z6240,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3488,(R (R Z7080 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3774,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z45 1)⟩,⟨(R Z959 u20 20),(R (R (R Z4866 u62 62) u100 100) u126 126),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1736,(R Z5598 u100 100),Z1736,Z1736⟩,⟨(R u113 Z2614 113),Z6432,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z266,Z4171,(R Z7648 u88 88),Z266⟩,⟨Z1149,Z5161,Z1149,Z1149⟩,⟨(R u103 Z2016 103),(R (R (R Z5784 u62 62) u100 100) u126 126),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2867,Z6594,Z2867,Z2867⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4431 u100 100),Z7828,(R (R Z402 u88 88) u104 104)⟩,⟨Z1355,(R (R Z5305 u62 62) u126 126),Z1355,Z1355⟩,⟨Z2244,Z6078,Z2244,Z2244⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),Z6842,(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4764,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u93 Z1495 93),Z5438,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2484 u80 80),Z6284,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3540,Z7251,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3860,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z99 1)⟩,⟨Z1017,(R Z5066 u106 106),Z1017,Z1017⟩,⟨(R u40 Z1819 40),Z5638,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R (R Z2680 u100 100) u124 124),(R Z6472 u88 88),(R (R Z2680 u100 100) u124 124),(R (R Z2680 u100 100) u124 124)⟩⟩,⟨⟨Z291,(R Z4227 u106 106),(R Z7685 u88 88),Z291⟩,⟨(R Z1198 u88 88),(R (R Z5201 u20 20) u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u40 Z2046 40),Z5962,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2942,Z6668,Z2942,Z2942⟩⟩,⟨⟨Z476,Z4538,Z476,Z476⟩,⟨Z1388,(R Z5335 u20 20),Z1388,Z1388⟩,⟨(R u45 Z2305 45),(R Z6122 u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3339,Z6871,Z3339,Z3339⟩⟩,⟨⟨(R Z695 u16 16),(R Z4787 u20 20),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1532 93),(R Z5469 u100 100),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2512 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3591,(R Z7334 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z139,Z4007,Z7522,Z139⟩,⟨Z1042,(R Z5092 u100 100),Z1042,Z1042⟩,⟨(R u40 Z1835 40),(R Z5687 u106 106),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2776,Z6520,Z2776,Z2776⟩⟩,⟨⟨Z328,Z4319,Z7723,Z328⟩,⟨Z1254,(R Z5228 u106 106),Z1254,Z1254⟩,⟨Z2152,Z5996,Z2152,Z2152⟩,⟨(R u63 Z3016 63),Z6724,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z525,(R (R (R Z4584 u62 62) u100 100) u126 126),Z525,Z525⟩,⟨(R u60 Z1417 60),(R Z5367 u20 20),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2326 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3417,Z6952,Z3417,Z3417⟩⟩,⟨⟨(R Z772 u80 80),Z4809,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1590 93),Z5516,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2529 49),(R Z6356 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3641,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3651,(R (R Z7419 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4819 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1627 u16 16),(R Z5525 u106 106),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2550 113),Z6366,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z4016,Z7533,(R (R Z165 u12 12) u20 20)⟩,⟨(R u93 Z1077 93),(R (R Z5100 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1894 u39 39),(R (R Z5696 u62 62) u126 126),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2784 u126 126),(R Z6532 u64 64),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4331 u100 100),(R Z7732 u64 64),(R u103 Z333 103)⟩,⟨(R u93 Z1281 93),(R Z5237 u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2189,Z6010,Z2189,Z2189⟩,⟨(R (R Z3047 u124 124) u127 127),Z6758,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4614 u62 62) u126 126),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u76 Z1442 76),(R (R (R Z5375 u20 20) u100 100) u106 106),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2333 45),(R Z6188 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3452,Z6998,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,(R (R Z7439 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z922,Z4844,Z922,Z922⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5566 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2587 49),(R Z6404 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4138,Z7616,(R u65 Z232 65)⟩,⟨Z1138,Z5132,Z1138,Z1138⟩,⟨Z1967,(R (R Z5748 u62 62) u126 126),Z1967,Z1967⟩,⟨(R Z2835 u127 127),(R Z6568 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z359,Z4388,Z7776,Z359⟩,⟨Z1330,(R (R Z5270 u100 100) u106 106),Z1330,Z1330⟩,⟨Z2229,Z6050,Z2229,Z2229⟩,⟨(R (R u60 Z3074 60) u64 64),Z6809,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4716 u62 62) u126 126),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1484 93),(R Z5421 u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6252,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3496,(R (R Z7188 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3800,(R (R Z7459 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z969,(R (R (R Z4887 u62 62) u106 106) u126 126),Z969,Z969⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5606 u62 62) u126 126),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2628,Z6442,Z2628,Z2628⟩⟩,⟨⟨Z277,Z4194,(R Z7655 u88 88),Z277⟩,⟨Z1161,(R (R (R Z5176 u62 62) u106 106) u126 126),Z1161,Z1161⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z5812 u62 62) u126 126),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6632,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z408 1),Z4470,(R Z7836 u64 64),(R u1 Z408 1)⟩,⟨Z1360,(R Z5316 u20 20),Z1360,Z1360⟩,⟨Z2253,Z6088,Z2253,Z2253⟩,⟨(R (R Z3316 u124 124) u126 126),Z6849,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z618,Z4771,Z618,Z618⟩,⟨Z1500,(R Z5447 u106 106),Z1500,Z1500⟩,⟨(R u49 Z2491 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3550,(R (R Z7298 u16 16) u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R (R Z7484 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z1025,(R Z5076 u20 20),Z1025,Z1025⟩,⟨(R u40 Z1824 40),Z5654,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2714 113),(R Z6482 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z296,(R (R Z4247 u62 62) u126 126),Z7694,Z296⟩,⟨Z1205,Z5209,Z1205,Z1205⟩,⟨(R u40 (R Z2051 u39 39) 40),Z5974,(R u40 (R Z2051 u39 39) 40),(R u40 (R Z2051 u39 39) 40)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z6692,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4553 u100 100),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1401,(R Z5347 u20 20),Z1401,Z1401⟩,⟨(R u109 Z2315 109),Z6134,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3357,Z6894,Z3357,Z3357⟩⟩,⟨⟨(R Z720 u80 80),(R Z4793 u20 20),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1556 29),(R Z5488 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2517 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3614,(R (R Z7398 u16 16) u80 80),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4826,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5532 u100 100),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),Z6378,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z173,Z4028,Z7553,Z173⟩,⟨Z1096,Z5111,Z1096,Z1096⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5712 u100 100),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u63 Z2789 63),Z6544,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z340,Z4346,Z7738,Z340⟩,⟨(R u93 Z1293 93),Z5243,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2205,Z6018,Z2205,Z2205⟩,⟨(R Z3051 u127 127),Z6773,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u76 Z544 76),(R Z4657 u106 106),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1450,(R (R (R (R Z5380 u20 20) u62 62) u100 100) u126 126),Z1450,Z1450⟩,⟨(R u109 Z2357 109),Z6198,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3458,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R (R Z7444 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z930,Z4855,Z930,Z930⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5579 u62 62) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2591 49),Z6414,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z255,(R Z4150 u100 100),(R Z7640 u88 88),Z255⟩,⟨(R Z1142 u88 88),Z5142,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1971 u104 104),(R (R Z5768 u100 100) u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u40 Z2846 40),Z6580,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u40 Z366 40),Z4406,Z7784,(R u40 Z366 40)⟩,⟨Z1345,(R Z5278 u106 106),Z1345,Z1345⟩,⟨Z2237,Z6058,Z2237,Z2237⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6823 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z600 76),Z4754,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1488 93),Z5427,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6260,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3505,(R (R Z7199 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,(R (R Z7471 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z980,(R Z5057 u20 20),Z980,Z980⟩,⟨(R Z1788 u39 39),(R (R (R Z5615 u62 62) u100 100) u126 126),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2661,(R Z6454 u88 88),Z2661,Z2661⟩⟩,⟨⟨Z284,Z4208,(R Z7668 u88 88),Z284⟩,⟨Z1172,(R (R Z5188 u62 62) u126 126),Z1172,Z1172⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R (R Z5848 u62 62) u106 106) u126 126),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u49 Z2895 49),Z6644,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4492,Z7843,(R u65 Z441 65)⟩,⟨Z1369,(R Z5322 u20 20),Z1369,Z1369⟩,⟨(R u76 Z2275 76),(R Z6098 u64 64),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3320,Z6854,Z3320,Z3320⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4775,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),(R Z5457 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2505 49),(R (R Z6308 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3564,Z7307,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z118 65)⟩,⟨Z1035,(R Z5083 u20 20),Z1035,Z1035⟩,⟨Z1828,(R (R Z5661 u62 62) u126 126),Z1828,Z1828⟩,⟨Z2753,Z6494,Z2753,Z2753⟩⟩,⟨⟨Z300,(R Z4270 u20 20),Z7712,Z300⟩,⟨Z1215,(R Z5215 u106 106),Z1215,Z1215⟩,⟨(R u45 Z2084 45),(R Z5982 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2999,Z6704,Z2999,Z2999⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4563 u100 100) u106 106),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1408,(R Z5357 u20 20),Z1408,Z1408⟩,⟨(R u109 Z2319 109),Z6152,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3382,(R (R Z6936 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R Z745 u16 16),Z4799,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5497 u62 62) u126 126),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2522,(R (R Z6344 u16 16) u80 80),Z2522,Z2522⟩,⟨Z3619,(R (R Z7402 u16 16) u80 80),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u65 Z24 65)⟩,⟨Z900,(R Z4831 u106 106),Z900,Z900⟩,⟨(R (R Z1653 u80 80) u88 88),Z5538,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),Z6386,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z4043 u62 62) u126 126),Z7581,(R u76 Z181 76)⟩,⟨Z1108,(R Z5117 u100 100),Z1108,Z1108⟩,⟨(R u40 Z1935 40),(R (R Z5723 u62 62) u126 126),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R Z2810 u39 39),Z6552,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4364 u62 62) u126 126),Z7749,(R u103 Z344 103)⟩,⟨Z1309,(R Z5251 u106 106),Z1309,Z1309⟩,⟨Z2217,(R Z6026 u64 64),Z2217,Z2217⟩,⟨(R u60 Z3060 60),(R (R Z6784 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4685 u62 62) u126 126),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R Z1461 u124 124),(R Z5403 u20 20),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2382,Z6224,Z2382,Z2382⟩,⟨Z3464,(R (R Z7077 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,(R (R Z7449 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z936,(R Z4862 u100 100),Z936,Z936⟩,⟨Z1733,Z5593,Z1733,Z1733⟩,⟨(R u113 Z2605 113),Z6426,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z263,Z4166,(R Z7645 u88 88),Z263⟩,⟨Z1146,(R (R Z5150 u100 100) u106 106),Z1146,Z1146⟩,⟨Z1975,(R Z5775 u100 100),Z1975,Z1975⟩,⟨Z2853,Z6588,Z2853,Z2853⟩⟩,⟨⟨Z380,Z4425,Z7820,Z380⟩,⟨Z1352,(R Z5294 u106 106),Z1352,Z1352⟩,⟨Z2241,Z6068,Z2241,Z2241⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6837,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4758 u100 100),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1492 93),(R Z5433 u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2473,Z6276,Z2473,Z2473⟩,⟨Z3528,(R Z7231 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3830,(R (R Z7475 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z985,Z5062,Z985,Z985⟩,⟨(R u103 Z1809 103),(R Z5633 u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2677 u100 100),(R Z6466 u88 88),(R Z2677 u100 100),(R Z2677 u100 100)⟩⟩,⟨⟨Z288,(R Z4215 u100 100),(R Z7676 u88 88),Z288⟩,⟨(R Z1195 u88 88),(R Z5196 u20 20),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u40 Z2043 40),Z5954,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u113 Z2933 113),Z6658,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z459,(R Z4515 u100 100),Z459,Z459⟩,⟨Z1380,(R Z5329 u20 20),Z1380,Z1380⟩,⟨(R u45 Z2299 45),Z6114,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3328,(R Z6868 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R Z692 u16 16),(R Z4784 u20 20),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z5462 u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2509 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3575,Z7318,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3990,Z7516,(R u65 Z128 65)⟩,⟨Z1039,Z5089,Z1039,Z1039⟩,⟨Z1832,(R Z5673 u106 106),Z1832,Z1832⟩,⟨Z2770,Z6508,Z2770,Z2770⟩⟩,⟨⟨Z317,Z4314,Z7720,Z317⟩,⟨(R Z1224 u20 20),Z5223,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R Z2133 u106 106),Z5990,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z6712 u64 64),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4576 u100 100),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1412,(R (R Z5363 u20 20) u100 100),Z1412,Z1412⟩,⟨(R u109 Z2323 109),Z6162,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3395,(R (R Z6943 u16 16) u80 80),Z3395,Z3395⟩⟩,⟨⟨(R Z749 u16 16),(R Z4803 u100 100),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u93 Z1580 93),Z5510,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2526 49),Z6350,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3635,(R (R Z7408 u16 16) u80 80),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3722,(R (R Z7434 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z906 u20 20),Z4838,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5545 u100 100),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2577 49),Z6394,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4124,Z7590,(R u1 Z195 1)⟩,⟨Z1117,Z5123,Z1117,Z1117⟩,⟨Z1943,(R (R (R Z5736 u62 62) u106 106) u126 126),Z1943,Z1943⟩,⟨Z2820,Z6560,Z2820,Z2820⟩⟩,⟨⟨Z353,Z4378,Z7754,Z353⟩,⟨Z1322,(R Z5261 u106 106),Z1322,Z1322⟩,⟨Z2221,Z6038,Z2221,Z2221⟩,⟨(R u60 Z3067 60),(R (R Z6790 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z555,(R (R Z4703 u62 62) u126 126),Z555,Z555⟩,⟨(R u29 Z1474 29),(R (R (R Z5410 u20 20) u62 62) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6242,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3489,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3793,(R (R Z7454 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z960 u20 20),Z4872,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1737,Z5599,Z1737,Z1737⟩,⟨(R u113 Z2615 113),Z6434,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z267,(R (R Z4182 u62 62) u126 126),(R Z7650 u88 88),Z267⟩,⟨Z1154,(R (R Z5163 u62 62) u126 126),Z1154,Z1154⟩,⟨(R u103 Z2019 103),(R Z5798 u106 106),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2868,Z6596,Z2868,Z2868⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4446,Z7830,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1356,(R (R Z5308 u62 62) u126 126),Z1356,Z1356⟩,⟨(R u60 Z2245 60),Z6080,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),Z6843,(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R (R Z4766 u62 62) u126 126),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u93 Z1496 93),Z5439,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6288,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3542,Z7254,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3861,(R (R Z7480 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1018,Z5069,Z1018,Z1018⟩,⟨Z1820,(R (R Z5641 u62 62) u126 126),Z1820,Z1820⟩,⟨(R u49 Z2682 49),(R Z6474 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z292,Z4230,(R (R Z7686 u64 64) u88 88),Z292⟩,⟨(R Z1199 u88 88),(R Z5203 u20 20),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u40 Z2047 40),Z5966,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2946,Z6674,Z2946,Z2946⟩⟩,⟨⟨Z477,(R (R Z4545 u62 62) u126 126),Z477,Z477⟩,⟨Z1391,(R Z5336 u20 20),Z1391,Z1391⟩,⟨(R u45 Z2306 45),(R Z6124 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3351,Z6872,Z3351,Z3351⟩⟩,⟨⟨Z696,(R Z4788 u20 20),Z696,Z696⟩,⟨(R u93 Z1534 93),(R (R (R Z5471 u62 62) u100 100) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2513 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3594,(R Z7336 u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z141,(R Z4010 u100 100),Z7524,Z141⟩,⟨(R u29 Z1044 29),Z5093,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z1836 40),(R Z5689 u106 106),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2779,Z6522,Z2779,Z2779⟩⟩,⟨⟨Z329,Z4322,Z7724,Z329⟩,⟨(R u29 Z1255 29),Z5229,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,Z6002,Z2156,Z2156⟩,⟨(R u63 Z3018 63),(R (R Z6733 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z530,(R Z4595 u106 106),Z530,Z530⟩,⟨(R u60 Z1420 60),(R Z5368 u20 20),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2328 109),Z6178,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3422,(R Z6975 u88 88),Z3422,Z3422⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4811 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z5519 u62 62) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2530 49),Z6358,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3642,(R (R Z7412 u16 16) u80 80),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3668,(R (R Z7420 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4821,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1628 u64 64),Z5526,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2551 113),Z6368,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),(R Z4022 u106 106),Z7546,(R (R Z166 u12 12) u20 20)⟩,⟨(R u93 Z1082 93),Z5104,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5700 u62 62) u126 126),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2785 u126 126),Z6534,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z334,(R Z4332 u100 100),Z7734,Z334⟩,⟨(R u93 Z1286 93),Z5238,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2197,Z6012,Z2197,Z2197⟩,⟨(R (R Z3048 u124 124) u127 127),Z6766,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4615 u62 62) u126 126),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1444,(R (R Z5376 u20 20) u100 100),Z1444,Z1444⟩,⟨(R u45 Z2334 45),Z6192,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3454,Z7017,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3741,(R (R Z7441 u16 16) u80 80),Z35⟩,⟨Z923,Z4845,Z923,Z923⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5568 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2588 49),Z6408,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4143,Z7618,(R u65 Z233 65)⟩,⟨Z1139,(R (R Z5136 u62 62) u126 126),Z1139,Z1139⟩,⟨Z1968,(R (R Z5754 u100 100) u106 106),Z1968,Z1968⟩,⟨Z2840,Z6574,Z2840,Z2840⟩⟩,⟨⟨(R u40 Z360 40),(R Z4394 u106 106),Z7779,(R u40 Z360 40)⟩,⟨Z1336,(R Z5271 u100 100),Z1336,Z1336⟩,⟨Z2232,Z6052,Z2232,Z2232⟩,⟨(R (R u60 Z3075 60) u64 64),Z6812,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u76 Z594 76),Z4751,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1485 93),Z5422,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2412 109),Z6254,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3498,(R (R Z7192 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3811,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z67 65)⟩,⟨Z970,(R (R Z4892 u62 62) u126 126),Z970,Z970⟩,⟨(R Z1763 u106 106),(R Z5608 u100 100),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u60 Z2633 60),Z6444,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z281,Z4200,(R Z7656 u88 88),Z281⟩,⟨Z1165,Z5179,Z1165,Z1165⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z5839 u106 106),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R (R Z2891 u88 88) u104 104),Z6636,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4475 u100 100),Z7840,(R u1 Z420 1)⟩,⟨Z1363,(R (R Z5317 u20 20) u100 100),Z1363,Z1363⟩,⟨(R u60 Z2254 60),Z6090,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3317,Z6850,Z3317,Z3317⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4772,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1501 29),Z5448,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2495 49),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3555,(R (R Z7300 u16 16) u80 80),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z115 65)⟩,⟨Z1029,(R Z5077 u20 20),Z1029,Z1029⟩,⟨(R u40 Z1825 40),(R Z5656 u106 106),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2731,(R Z6484 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z297,(R (R Z4248 u62 62) u126 126),Z7695,Z297⟩,⟨Z1209,Z5211,Z1209,Z1209⟩,⟨(R u40 (R Z2053 u39 39) 40),Z5976,(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,⟨(R (R Z2996 u106 106) u124 124),Z6694,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4554 u100 100),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1404,(R Z5348 u20 20),Z1404,Z1404⟩,⟨(R u109 Z2316 109),Z6142,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3359,(R (R Z6932 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z721 u80 80),(R Z4794 u20 20),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5489 u106 106),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2518 113),(R (R Z6338 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3615,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3694,(R (R (R Z7427 u16 16) u80 80) u88 88),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4827,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5535 u106 106),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),Z6380,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u76 Z175 76),Z4034,Z7555,(R u76 Z175 76)⟩,⟨Z1098,(R (R Z5113 u62 62) u126 126),Z1098,Z1098⟩,⟨(R u109 Z1917 109),(R (R (R Z5715 u62 62) u100 100) u126 126),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u63 Z2796 63),Z6546,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u103 Z341 103),Z4354,Z7739,(R u103 Z341 103)⟩,⟨(R u93 Z1299 93),(R (R Z5245 u62 62) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2209,Z6020,Z2209,Z2209⟩,⟨(R u60 Z3054 60),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u76 Z545 76),(R (R (R Z4666 u62 62) u106 106) u126 126),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u76 Z1451 76),(R (R (R Z5388 u20 20) u62 62) u126 126),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2359 109),Z6210,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3460,(R (R Z7071 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R (R Z7446 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z932,(R (R Z4857 u62 62) u126 126),Z932,Z932⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5582 u62 62) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2602 113),Z6416,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z256,(R Z4151 u100 100),(R Z7641 u88 88),Z256⟩,⟨(R Z1143 u88 88),Z5144,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1972 u104 104),(R (R Z5770 u100 100) u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2847,Z6582,Z2847,Z2847⟩⟩,⟨⟨(R u40 Z369 40),(R (R Z4414 u62 62) u126 126),Z7785,(R u40 Z369 40)⟩,⟨Z1347,Z5281,Z1347,Z1347⟩,⟨Z2238,Z6062,Z2238,Z2238⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6825 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z601 76),Z4755,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 Z1489 93),(R (R Z5429 u62 62) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,Z6268,Z2435,Z2435⟩,⟨Z3506,(R (R Z7200 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R (R Z7472 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z982,Z5058,Z982,Z982⟩,⟨Z1789,(R Z5618 u106 106),Z1789,Z1789⟩,⟨Z2667,(R Z6456 u88 88),Z2667,Z2667⟩⟩,⟨⟨Z285,Z4210,(R Z7671 u88 88),Z285⟩,⟨Z1186,(R Z5193 u20 20),Z1186,Z1186⟩,⟨(R u103 Z2029 103),(R (R Z5855 u62 62) u126 126),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u113 Z2921 113),Z6648,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4505 u62 62) u126 126),(R Z7852 u64 64),(R u65 Z447 65)⟩,⟨Z1370,(R Z5323 u20 20),Z1370,Z1370⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),Z6106,(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨Z3321,Z6863,Z3321,Z3321⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4777 u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),Z5458,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2506 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3566,(R Z7308 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3885,(R Z7505 u88 88),(R u65 Z125 65)⟩,⟨(R Z1036 u88 88),(R Z5084 u20 20),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u40 Z1829 40),(R Z5666 u100 100),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2757,Z6496,Z2757,Z2757⟩⟩,⟨⟨Z302,(R (R Z4274 u20 20) u100 100),Z7713,Z302⟩,⟨Z1216,Z5217,Z1216,Z1216⟩,⟨(R u109 Z2121 109),(R Z5984 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6706 u64 64),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4567 u100 100),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1409,(R Z5358 u20 20),Z1409,Z1409⟩,⟨(R u109 Z2320 109),Z6154,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3385,(R (R Z6937 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R Z746 u16 16),Z4800,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1567 29),Z5499,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2523 49),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3620,(R (R Z7404 u16 16) u80 80),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3715,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u65 Z25 65)⟩,⟨Z901,Z4833,Z901,Z901⟩,⟨(R Z1654 u88 88),(R (R Z5540 u62 62) u126 126),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2574,Z6388,Z2574,Z2574⟩⟩,⟨⟨(R u76 Z184 76),(R (R Z4044 u62 62) u126 126),Z7585,(R u76 Z184 76)⟩,⟨Z1111,Z5118,Z1111,Z1111⟩,⟨(R u40 Z1936 40),(R Z5732 u106 106),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u103 Z2816 103),Z6554,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u103 Z345 103),Z4370,Z7750,(R u103 Z345 103)⟩,⟨Z1310,Z5254,Z1310,Z1310⟩,⟨Z2218,(R Z6028 u64 64),Z2218,Z2218⟩,⟨(R u60 Z3061 60),(R (R Z6786 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z550,(R (R Z4686 u62 62) u126 126),Z550,Z550⟩,⟨(R u29 Z1468 29),(R Z5404 u20 20),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2383 45),(R (R Z6234 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3465,(R (R Z7078 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3767,(R (R Z7450 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z957 u20 20),(R Z4863 u100 100),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1734,Z5594,Z1734,Z1734⟩,⟨(R u113 Z2612 113),Z6428,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z264,Z4167,(R Z7646 u88 88),Z264⟩,⟨(R Z1147 u88 88),(R (R (R Z5155 u62 62) u100 100) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1976 u104 104),(R (R (R Z5777 u62 62) u100 100) u126 126),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u40 Z2856 40),Z6590,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4426,Z7821,(R (R Z400 u80 80) u88 88)⟩,⟨Z1353,(R (R (R Z5296 u62 62) u106 106) u126 126),Z1353,Z1353⟩,⟨Z2242,Z6074,Z2242,Z2242⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6839,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z611 76),Z4759,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1493 93),Z5434,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2482 u104 104),Z6278,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3531,(R (R Z7237 u64 64) u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R (R Z7476 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z986,(R Z5063 u100 100),Z986,Z986⟩,⟨Z1811,(R Z5634 u106 106),Z1811,Z1811⟩,⟨(R (R Z2678 u100 100) u124 124),(R Z6468 u88 88),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z289,(R Z4216 u100 100),(R (R Z7677 u64 64) u88 88),Z289⟩,⟨(R Z1196 u88 88),(R Z5197 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u40 Z2044 40),Z5956,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u113 Z2934 113),Z6660,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z465,(R Z4527 u106 106),Z465,Z465⟩,⟨Z1382,(R (R Z5330 u20 20) u100 100),Z1382,Z1382⟩,⟨(R u45 Z2301 45),Z6116,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3333,Z6869,Z3333,Z3333⟩⟩,⟨⟨(R Z693 u16 16),(R Z4785 u20 20),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1529 93),(R Z5464 u100 100),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2510 113),(R (R Z6322 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3578,Z7323,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3994,Z7519,(R u65 Z129 65)⟩,⟨(R Z1040 u88 88),Z5090,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1833,Z5674,Z1833,Z1833⟩,⟨Z2772,Z6512,Z2772,Z2772⟩⟩,⟨⟨Z321,Z4316,Z7721,Z321⟩,⟨(R Z1226 u20 20),Z5224,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2150,Z5992,Z2150,Z2150⟩,⟨(R u60 Z3009 60),(R (R Z6716 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z512,(R (R (R Z4582 u62 62) u100 100) u126 126),Z512,Z512⟩,⟨Z1413,(R Z5364 u20 20),Z1413,Z1413⟩,⟨(R u109 Z2324 109),Z6164,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3412,(R (R Z6944 u16 16) u80 80),Z3412,Z3412⟩⟩,⟨⟨Z750,Z4804,Z750,Z750⟩,⟨(R u93 Z1581 93),Z5512,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2527 49),Z6352,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3637,(R (R Z7409 u16 16) u80 80),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3733,(R (R Z7435 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z907 u20 20),(R Z4839 u100 100),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R Z5549 u62 62) u100 100) u126 126),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),Z6396,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4126 u20 20),Z7591,(R u65 Z221 65)⟩,⟨Z1119,(R (R Z5125 u62 62) u126 126),Z1119,Z1119⟩,⟨Z1956,Z5739,Z1956,Z1956⟩,⟨(R u103 Z2823 103),Z6562,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z354,(R Z4382 u100 100),Z7755,Z354⟩,⟨Z1323,Z5264,Z1323,Z1323⟩,⟨Z2223,(R (R Z6042 u16 16) u80 80),Z2223,Z2223⟩,⟨(R u60 Z3068 60),(R (R Z6791 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z556,(R (R Z4704 u62 62) u126 126),Z556,Z556⟩,⟨(R u29 Z1475 29),(R (R (R Z5413 u20 20) u62 62) u126 126),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2395 45),Z6244,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3491,(R Z7111 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,(R (R Z7455 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z962,(R (R Z4874 u62 62) u126 126),Z962,Z962⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5601 u106 106),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2616 113),Z6436,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z270,(R (R Z4183 u62 62) u126 126),(R (R Z7651 u64 64) u88 88),Z270⟩,⟨Z1155,(R Z5172 u106 106),Z1155,Z1155⟩,⟨(R u103 Z2021 103),(R (R (R Z5800 u62 62) u106 106) u126 126),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2871,(R Z6598 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4450,(R Z7831 u64 64),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1357,(R Z5313 u20 20),Z1357,Z1357⟩,⟨Z2247,Z6082,Z2247,Z2247⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),Z6845,(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u76 Z615 76),(R Z4768 u20 20),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u93 Z1497 93),(R (R Z5441 u62 62) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6294 u16 16) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3545,Z7263,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3866,(R (R Z7481 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z1019,(R (R Z5071 u62 62) u126 126),Z1019,Z1019⟩,⟨Z1821,(R (R Z5645 u62 62) u126 126),Z1821,Z1821⟩,⟨(R u49 Z2693 49),(R Z6476 u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z293,Z4231,(R (R Z7687 u64 64) u88 88),Z293⟩,⟨Z1200,(R Z5204 u20 20),Z1200,Z1200⟩,⟨(R u40 Z2048 40),Z5968,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u60 Z2962 60),Z6676,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z478,(R (R Z4546 u62 62) u126 126),Z478,Z478⟩,⟨Z1394,(R Z5340 u20 20),Z1394,Z1394⟩,⟨(R (R u45 Z2312 45) u61 61),Z6126,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3352,(R Z6873 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z714,(R (R Z4789 u20 20) u100 100),Z714,Z714⟩,⟨Z1553,(R Z5474 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2514 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3595,(R Z7341 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4011 u100 100),Z7525,(R (R Z162 u12 12) u20 20)⟩,⟨Z1065,(R Z5095 u106 106),Z1065,Z1065⟩,⟨(R u40 Z1837 40),(R (R (R Z5691 u62 62) u106 106) u126 126),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R Z2781 u126 126),Z6524,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u103 Z330 103),Z4326,Z7727,(R u103 Z330 103)⟩,⟨(R u29 Z1260 29),(R (R Z5233 u62 62) u126 126),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2157,Z6004,Z2157,Z2157⟩,⟨Z3041,Z6741,Z3041,Z3041⟩⟩,⟨⟨Z531,(R Z4596 u106 106),Z531,Z531⟩,⟨(R u60 Z1426 60),(R Z5369 u20 20),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2329,Z6180,Z2329,Z2329⟩,⟨Z3424,Z6992,Z3424,Z3424⟩⟩,⟨⟨(R Z774 u80 80),Z4815,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1593 93),Z5521,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2531 49),Z6360,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3644,(R (R Z7413 u16 16) u80 80),Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37145 ok37145)
