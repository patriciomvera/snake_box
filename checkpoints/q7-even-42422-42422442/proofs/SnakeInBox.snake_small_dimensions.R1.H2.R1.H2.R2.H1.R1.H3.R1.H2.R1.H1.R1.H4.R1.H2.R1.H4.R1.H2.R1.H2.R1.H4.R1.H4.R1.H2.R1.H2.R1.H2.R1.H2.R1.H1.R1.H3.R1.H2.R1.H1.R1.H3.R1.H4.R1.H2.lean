import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s30655 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441021) (lf 57349) (lf 57349)) (node (lf 130303739076749) (lf 8265105209906579554348) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874296258696) (lf 140754334285892) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16175194343) (lf 8781478931584518651940) (lf 16175194343) (lf 16175194343))) (node (node (lf 900799099506311300) (lf 1144009973803499566) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64325255864341) (lf 8265042163909842763828) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309182611) (lf 1153012773199069192) (lf 16309182611) (lf 16309182611)) (node (lf 1144050111280234678) (lf 1153049059096592422) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 14161436819) (lf 1008923970718318659) (lf 14161436819) (lf 14161436819)) (node (lf 516139) (lf 1080969472007602240) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 140746884251660) (lf 1728715) (lf 1728715)) (node (lf 3162383) (lf 9003056044246666379320) (lf 3162383) (lf 3162383))) (node (node (lf 99517413499013) (lf 7527172381168909221904) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 1130531059349127182) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 6125057705276382412822) (lf 15638241477) (lf 15638241477)) (node (lf 3375437) (lf 1153051261475323992) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597579) (lf 878301992559493136) (lf 1597579) (lf 1597579)) (node (lf 91277957943850287122169870) (lf 810743598760230958) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535388872717) (lf 1130531064315183192) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856716849) (lf 1044925280483409956) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 95117487743109) (lf 900819991971561526) (lf 95117487743109) (lf 95117487743109)) (node (lf 9002857884217955877012) (lf 1080962874937835572) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 9002839845076273135624) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693418338057388088) (lf 972885277557686320) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10256777044238822162438) (lf 1144046255204073539) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362575917) (lf 9372026963314640552008) (lf 4362575917) (lf 4362575917)) (node (lf 8523620447) (lf 8781388847497343172622) (lf 8523620447) (lf 8523620447)) (node (lf 3162407) (lf 1107993268392165444) (lf 3162407) (lf 3162407))) (node (node (lf 3288653861) (lf 1008885489690476560) (lf 3288653861) (lf 3288653861)) (node (lf 12027736542807803314182) (lf 137999715794980) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040927463) (lf 891795194289455126) (lf 16040927463) (lf 16040927463)) (lf 3359063))) (node (node (node (lf 11074117765) (lf 1080971122617221136) (lf 11074117765) (lf 11074117765)) (node (lf 7583703087) (lf 8265042160611307880494) (lf 7583703087) (lf 7583703087)) (node (lf 8707854107422429315212) (lf 140754334695542) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140753663525096) (lf 9076861023945032040484) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 11745239183) (lf 963875884313002048) (lf 11745239183) (lf 11745239183)) (node (lf 101717107859607) (lf 7896125297933001785398) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 9002902895471056437256) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 115457101795695841518534718) (lf 1098997064119550000) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14564139157) (lf 7084333429808762830864) (lf 14564139157) (lf 14564139157)) (node (lf 4228309039) (lf 9372026971011221946454) (lf 4228309039) (lf 4228309039)) (node (lf 123709958095064) (lf 8560172033800502018062) (lf 123709958095064) (lf 123709958095064)) (node (lf 3473717) (lf 1071965570347958342) (lf 3473717) (lf 3473717))) (node (node (lf 3825606665) (lf 7527082324569524437036) (lf 3825606665) (lf 3825606665)) (node (lf 48933703852103) (lf 1130533259983028262) (lf 48933703852103) (lf 48933703852103)) (node (lf 132506789404873) (lf 140747555340310) (lf 132506789404873) (lf 132506789404873)) (lf 3162467))) (node (node (node (lf 11208302727) (lf 963864889196724268) (lf 11208302727) (lf 11208302727)) (node (lf 3691421747) (lf 7379517383576880857140) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192781) (lf 7305649318299359805448) (lf 62128917192781) (lf 62128917192781)) (node (lf 134706416615604) (lf 8560118003799113007142) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 3288473609) (lf 963880284506996808) (lf 3288473609) (lf 3288473609)) (node (lf 4362543159) (lf 8265042170506912530496) (lf 4362543159) (lf 4362543159)) (node (lf 14564384969) (lf 9003056017858387312648) (lf 14564384969) (lf 14564384969)) (node (lf 1157564758318907584) (lf 7305793459875714990136) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 532497) (lf 9371756716550672252944) (lf 532497) (lf 532497)) (node (lf 4362543153) (lf 1130534357481406472) (lf 4362543153) (lf 4362543153)) (node (lf 1892515) (lf 738671708118220820) (lf 1892515) (lf 1892515)) (node (lf 3440961) (lf 1071984262045827152) (lf 3440961) (lf 3440961))) (node (node (lf 59926672416811) (lf 7896071249239915102252) (lf 59926672416811) (lf 59926672416811)) (node (lf 99135754527527676485877828) (lf 1130511270958104632) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 110016382146554406048989228) (lf 882795691481890852) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3408241)))) (node (node (node (node (lf 286739) (lf 3359103) (lf 286739) (lf 286739)) (node (lf 1062952877763674252) (lf 8855446056262632734764) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5167996939) (lf 1130533262130511942) (lf 5167996939) (lf 5167996939)) (node (lf 16175194287) (lf 7305793448880598712356) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624254603) (lf 864790088998453300) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025196665124454420) (lf 7896125296833490157620) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7852466245) (lf 74772159791112) (lf 7852466245) (lf 7852466245)) (node (lf 7986913369) (lf 1153052357631524902) (lf 7986913369) (lf 7986913369))) (node (node (lf 3556941829) (lf 1144031961552699459) (lf 3556941829) (lf 3556941829)) (node (lf 1564861) (lf 8265060189303468556360) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 9076897039547911536652) (lf 1810525) (lf 1810525)) (node (lf 3195157) (lf 891820483728162884) (lf 3195157) (lf 3195157))) (node (node (lf 1026919682161262724) (lf 900799098633388048) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6778626117) (lf 1130522263658627092) (lf 6778626117) (lf 6778626117)) (node (lf 15906676901) (lf 7305649325995941199894) (lf 15906676901) (lf 15906676901)) (node (lf 3490125) (lf 9003074085033454960744) (lf 3490125) (lf 3490125)))) (node (node (node (lf 872488965) (lf 900799095143424016) (lf 872488965) (lf 872488965)) (node (lf 855780147877691534) (lf 8264961095818015064110) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344237589254090412032012) (lf 140754334449752) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129454063665) (lf 1107975676206120996) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 112711552868493) (lf 963877534855512118) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424767508519) (lf 7527136373262611120182) (lf 65424767508519) (lf 65424767508519)) (node (lf 103366625961301253300994070) (lf 7969876220142187741192) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2089211) (lf 140750642249776) (lf 2089211) (lf 2089211))) (node (node (lf 14429642887) (lf 6641602564839673528336) (lf 14429642887) (lf 14429642887)) (node (lf 8389107757) (lf 963882478765523020) (lf 8389107757) (lf 8389107757)) (node (lf 1040479) (lf 747675606690611214) (lf 1040479) (lf 1040479)) (node (lf 3457321) (lf 9002983993249698086980) (lf 3457321) (lf 3457321))) (node (node (lf 3825606695) (lf 1143993478646038544) (lf 3825606695) (lf 3825606695)) (node (lf 15503794375) (lf 1130534359360454692) (lf 15503794375) (lf 15503794375)) (node (lf 16577847527) (lf 140747555078166) (lf 16577847527) (lf 16577847527)) (lf 3359067))) (node (node (node (lf 13221798021) (lf 1144003925214478352) (lf 13221798021) (lf 13221798021)) (node (lf 4362477613) (lf 7896125293534955274286) (lf 4362477613) (lf 4362477613)) (node (lf 16040681615) (lf 8707502788712033533960) (lf 16040681615) (lf 16040681615)) (node (lf 16577880243) (lf 1153056755543883812) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187857) (lf 1008911876090257472) (lf 1187857) (lf 1187857)) (node (lf 135802505322663) (lf 9371864823832450269238) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 1044909887320621064) (lf 1777753) (lf 1777753)) (node (lf 9445881521099734106302) (lf 1099005860212703280) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 118759605059732) (lf 8264925050528321617936) (lf 118759605059732) (lf 118759605059732)) (node (lf 8523341871) (lf 1144037459111149664) (lf 8523341871) (lf 8523341871)) (node (lf 140752589652184) (lf 1062927584633421838) (lf 140752589652184) (lf 140752589652184)) (node (lf 3408183) (lf 8560262136579375169606) (lf 3408183) (lf 3408183))) (node (node (lf 10920940896786177097736) (lf 810742499248603180) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 48933166964745) (lf 140754334040102) (lf 48933166964745) (lf 48933166964745)) (node (lf 1080992019110461640) (lf 747687701318516772) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342691))) (node (node (node (lf 13355835527) (lf 1080958479508570156) (lf 13355835527) (lf 13355835527)) (node (lf 12148170899) (lf 8855256909476329340980) (lf 12148170899) (lf 12148170899)) (node (lf 53331750363153) (lf 8707601867903835865096) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523800663) (lf 882796791798988838) (lf 8523800663) (lf 8523800663))) (node (node (lf 82209907429028706310520840) (lf 109959484866627) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 4362543157) (lf 7896125303430559924288) (lf 4362543157) (lf 4362543157)) (node (lf 761931) (lf 9003074032256896827400) (lf 761931) (lf 761931)) (node (lf 3219847) (lf 9076680890955053170744) (lf 3219847) (lf 3219847))) (node (node (lf 158336117374992) (lf 7896026197850478526480) (lf 158336117374992) (lf 158336117374992)) (node (lf 106115624304824) (lf 1130481581190922252) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990851) (lf 140747420860436) (lf 1990851) (lf 1990851)) (node (lf 3178821) (lf 1071986461069115472) (lf 3178821) (lf 3178821))) (node (node (lf 59926672416805) (lf 9371810775139363586092) (lf 59926672416805) (lf 59926672416805)) (node (lf 110514274869385) (lf 1130531062167699512) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057823917) (lf 1044925280483147812) (lf 132507057823917) (lf 132507057823917)) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 3473791) (lf 1335429) (lf 1335429)) (node (lf 26941189316623) (lf 1144008871808827436) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663115) (lf 140754334302278) (lf 1663115) (lf 1663115)) (node (lf 17114718383) (lf 9002893903664964468772) (lf 17114718383) (lf 17114718383))) (node (node (lf 1155085) (lf 1008905279020490804) (lf 1155085) (lf 1155085)) (node (lf 101716973625493) (lf 9371864822732938641460) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308438262711205956) (lf 1071931485487235080) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 7986683961) (lf 101160438923312) (lf 7986683961) (lf 7986683961))) (node (node (lf 12147925139) (lf 1080987063388209219) (lf 12147925139) (lf 12147925139)) (node (lf 1564851) (lf 8265105225299742343240) (lf 1564851) (lf 1564851)) (node (lf 761933) (lf 738668407435853838) (lf 761933) (lf 761933)) (node (lf 3359007) (lf 9002902928456405270596) (lf 3359007) (lf 3359007))) (node (node (lf 88859811120685952352403462) (lf 8855355968876922372112) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026932878649893058) (lf 137998776008726) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892455) (lf 8707601875600417259542) (lf 1892455) (lf 1892455)) (node (lf 3260753) (lf 9076870070726705397868) (lf 3260753) (lf 3260753)))) (node (node (node (lf 4630618117) (lf 918813493921603600) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176664227982) (lf 7527136368864564609070) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100344827939109294114897932) (lf 1130538761970434152) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13577312604388730732592) (lf 9002983975657512042532) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7527046280383705464964) (lf 100063880175670) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93694038668630720082395158) (lf 864791192335286326) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122610110881991) (lf 9002893888271801679880) (lf 122610110881991) (lf 122610110881991)) (node (lf 14020088513050675347516) (lf 140750776483888) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10134659209) (lf 7527046280379342618640) (lf 10134659209) (lf 10134659209)) (node (lf 12685058221) (lf 9371954907919625748556) (lf 12685058221) (lf 12685058221)) (node (lf 1827031) (lf 1044913185855242254) (lf 1827031) (lf 1827031)) (node (lf 3457325) (lf 9076843027138708570180) (lf 3457325) (lf 3457325))) (node (node (lf 7046897703) (lf 7895990184446622285868) (lf 7046897703) (lf 7046897703)) (node (lf 14430036103) (lf 140754334023716) (lf 14430036103) (lf 14430036103)) (node (lf 16577781927) (lf 7305793441184017317910) (lf 16577781927) (lf 16577781927)) (lf 3490139))) (node (node (node (lf 4764803079) (lf 810742501865848876) (lf 4764803079) (lf 4764803079)) (node (lf 62126769446957) (lf 8265105211006091182126) (lf 62126769446957) (lf 62126769446957)) (node (lf 122059348295822) (lf 7305586267904576503816) (lf 122059348295822) (lf 122059348295822)) (node (lf 1024117) (lf 972868784883105830) (lf 1024117) (lf 1024117))) (node (node (lf 5435957263) (lf 105564056027200) (lf 5435957263) (lf 5435957263)) (node (lf 9076653869361651925142) (lf 8855446061760190873654) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288983) (lf 1107960283043332104) (lf 6510288983) (lf 6510288983)) (node (lf 141304358904033) (lf 1099008059235991600) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 14832279693) (lf 6715425569931664982032) (lf 14832279693) (lf 14832279693)) (node (lf 17114341567) (lf 137997836484616) (lf 17114341567) (lf 17114341567)) (node (lf 1892581) (lf 9076770939857856561166) (lf 1892581) (lf 1892581)) (node (lf 3359035) (lf 1153049061244076102) (lf 3359035) (lf 3359035))) (node (node (lf 11745468587) (lf 7527091331768779194412) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 16844980272) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 747687703466000420) (lf 7449976939) (lf 7449976939)) (lf 3309933))) (node (node (node (lf 1122313) (lf 1144021519279570988) (lf 1122313) (lf 1122313)) (node (lf 16308920467) (lf 7527136372163099492404) (lf 16308920467) (lf 16308920467)) (node (lf 12396644407632368042000) (lf 6789149491433807593480) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 69826975031351) (lf 8560181054193896308774) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 9731948684) (lf 1008918477656555596) (lf 9731948684) (lf 9731948684)) (node (lf 12416639157) (lf 9371864829330008408128) (lf 12416639157) (lf 12416639157)) (node (lf 12765696389844770111562) (lf 1153055654153191432) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 3449251) (lf 9002902921859335503928) (lf 3449251) (lf 3449251))) (node (node (lf 1368227) (lf 9371765723749927010320) (lf 1368227) (lf 1368227)) (node (lf 140750441922744) (lf 1130511268005314572) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315726437) (lf 8560181044298291658772) (lf 7315726437) (lf 7315726437)) (node (lf 3162439) (lf 1108016358136594512) (lf 3162439) (lf 3162439))) (node (node (lf 90673421238059478307651620) (lf 8855337969871575646252) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107668906181) (lf 138001863278660) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080994218401956012) (lf 1107975676205858852) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 878297594512916496) (lf 1335431) (lf 1335431)) (node (lf 61026049777679) (lf 7527082325669036064814) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388921869) (lf 138004682096720) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856946257) (lf 9002902910864219226148) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 112709673787531) (lf 107214464319540) (lf 112709673787531) (lf 112709673787531)) (node (lf 6936804533563976614036) (lf 9371909858729212428340) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308438262308438036) (lf 7305739390291907379208) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 7047159865) (lf 1107986671322202160) (lf 7047159865) (lf 7047159865))) (node (node (lf 12147925125) (lf 123158389555296) (lf 12147925125) (lf 12147925125)) (node (lf 2056371) (lf 8855446071655795523656) (lf 2056371) (lf 2056371)) (node (lf 1843421) (lf 738668409583337486) (lf 1843421) (lf 1843421)) (node (lf 3490079) (lf 1044942872669454404) (lf 3490079) (lf 3490079))) (node (node (lf 1035927981531652258) (lf 8855401004873196158992) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1026932878448541828) (lf 1130494776941264932) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449927719) (lf 1153011674626949142) (lf 7449927719) (lf 7449927719)) (node (lf 3424597) (lf 1153056760912593012) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10000343173) (lf 1008885487811190800) (lf 10000343173) (lf 10000343173)) (node (lf 26941189365777) (lf 864786794288775214) (lf 26941189365777) (lf 26941189365777)) (node (lf 1062970472097464516) (lf 1130537662861443182) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 141303419347177) (lf 9003056033251550101540) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 96216999387275) (lf 900827140743299136) (lf 96216999387275) (lf 96216999387275)) (node (lf 93696104730989123407757334) (lf 8265042165009354391606) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164807) (lf 7969885227341442498568) (lf 135804116164807) (lf 135804116164807)) (node (lf 2089087) (lf 130849266335792) (lf 2089087) (lf 2089087))) (node (node (lf 14563860617) (lf 774698309066784784) (lf 14563860617) (lf 14563860617)) (node (lf 4362592311) (lf 8855446079352376918102) (lf 4362592311) (lf 4362592311)) (node (lf 6510288977) (lf 7969822180245194080270) (lf 6510288977) (lf 6510288977)) (node (lf 3309873) (lf 1153055658179723332) (lf 3309873) (lf 3309873))) (node (node (lf 7046832165) (lf 9371729710346070769708) (lf 7046832165) (lf 7046832165)) (node (lf 44535120453701) (lf 1130512369261789222) (lf 44535120453701) (lf 44535120453701)) (node (lf 860263) (lf 891795194960723990) (lf 860263) (lf 860263)) (lf 3440993))) (node (node (node (lf 4764917767) (lf 864785697394393132) (lf 4764917767) (lf 4764917767)) (node (lf 7583703057) (lf 1008901982364893230) (lf 7583703057) (lf 7583703057)) (node (lf 1071978770662473870) (lf 6125057697579801018376) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16443654372) (lf 1107976775717486630) (lf 16443654372) (lf 16443654372))) (node (node (lf 44531361882121) (lf 1144021520621748288) (lf 44531361882121) (lf 44531361882121)) (node (lf 1515577) (lf 9372026953419035902006) (lf 1515577) (lf 1515577)) (node (lf 729161) (lf 9002983960264349253640) (lf 729161) (lf 729161)) (node (lf 141304291786976) (lf 140753461166128) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 14765490316) (lf 7896017190651223769104) (lf 14765490316) (lf 14765490316)) (node (lf 1144019871287656622) (lf 137997836746760) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1876131) (lf 1153052356020912142) (lf 1876131) (lf 1876131)) (node (lf 3522875) (lf 1044953867785797712) (lf 3522875) (lf 3522875))) (node (node (lf 8633859947400709554314) (lf 819749698503360556) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333810761) (lf 138004682096688) (lf 57730333810761) (lf 57730333810761)) (node (lf 68727060930637) (lf 9002758795676143108132) (lf 68727060930637) (lf 68727060930637)) (lf 3285391))) (node (node (node (lf 13490004103) (lf 918841538044854318) (lf 13490004103) (lf 13490004103)) (node (lf 29140480991253) (lf 864790092823658548) (lf 29140480991253) (lf 29140480991253)) (node (lf 101553901350691461164236816) (lf 7969741112153366380552) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 140204310323383) (lf 140748629082150) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1543675923) (lf 112158508154947) (lf 1543675923) (lf 1543675923)) (node (lf 499763) (lf 9371909865326282195008) (lf 499763) (lf 499763)) (node (lf 2056413) (lf 9002749775282748817420) (lf 2056413) (lf 2056413)) (node (lf 3211529) (lf 1107986671322398776) (lf 3211529) (lf 3211529))) (node (node (lf 3557138469) (lf 8265006115321614434320) (lf 3557138469) (lf 3557138469)) (node (lf 614467) (lf 1130537656284774412) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 9003074038853966594068) (lf 7315693605) (lf 7315693605)) (node (lf 3293511) (lf 8707908156658962727000) (lf 3293511) (lf 3293511))) (node (node (lf 90673421238059478307602444) (lf 8265060173910305767468) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1044953874296258756) (lf 1130534361507938372) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 69826572574767) (lf 828752496758816804) (lf 69826572574767) (lf 69826572574767)) (lf 3219847))))) (node (node (node (node (node (lf 90117) (lf 3473789) (lf 90117) (lf 90117)) (node (lf 846771849111306380) (lf 8855401020266358947884) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1044953874296242312) (lf 138001997496390) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132507192058031) (lf 9002839860469435924516) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1138699) (lf 1144021519413788718) (lf 1138699) (lf 1138699)) (node (lf 64324987297813) (lf 8855337974269622157364) (lf 64324987297813) (lf 64324987297813)) (node (lf 1089988771729391762) (lf 828737101985349640) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1112522164304265398) (lf 9076861025044543668262) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 945853788350218387) (lf 1008923977362178134) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 417835) (lf 9372026958916594040896) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 9002983962463372509196) (lf 2056403) (lf 2056403)) (node (lf 3244303) (lf 9076861034940148318264) (lf 3244303) (lf 3244303))) (node (node (lf 810742502000967812) (lf 7896107262643771342864) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1728707) (lf 1130537656418992142) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 738672805482364950) (lf 15638241445) (lf 15638241445)) (node (lf 3391821) (lf 9076897081329353392216) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597587) (lf 864780748316999696) (lf 1597587) (lf 1597587)) (node (lf 91277957943850287122137102) (lf 9371756733043346669614) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 59928820162573) (lf 1130533263338471512) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722695761) (lf 1062939679261327396) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 112709673787525) (lf 900827140072210486) (lf 112709673787525) (lf 112709673787525)) (node (lf 9002857885867424645268) (lf 9372026952319524274228) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254295) (lf 1153022668803866632) (lf 65426915254295) (lf 65426915254295)) (node (lf 1693417238545760312) (lf 1044942872669356080) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 12282159251) (lf 139646433460291) (lf 12282159251) (lf 12282159251)) (node (lf 8389140541) (lf 1144024264971616328) (lf 8389140541) (lf 8389140541)) (node (lf 794719) (lf 9002749776382260445198) (lf 794719) (lf 794719)) (node (lf 3309863) (lf 140750642348100) (lf 3309863) (lf 3309863))) (node (node (lf 3825524773) (lf 9371954874934276915216) (lf 3825524773) (lf 3825524773)) (node (lf 98531217821732469624815622) (lf 1130522264732368932) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 82468741185558) (lf 16577798375) (lf 16577798375)) (lf 3408215))) (node (node (node (lf 13221601413) (lf 89619862355984) (lf 13221601413) (lf 13221601413)) (node (lf 35737416622097) (lf 8855337970971087274030) (lf 35737416622097) (lf 35737416622097)) (node (lf 1062970472097415308) (lf 6124958618387998687240) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7986913395) (lf 1153051257985663012) (lf 7986913395) (lf 7986913395))) (node (node (lf 11745222795) (lf 963875879145463872) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669479) (lf 8265060179407863906358) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076770979996205891734) (lf 9076689871766028861448) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304358953199) (lf 140751984590896) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14564139145) (lf 7379481334988652527632) (lf 14564139145) (lf 14564139145)) (node (lf 516151) (lf 1144031961553010774) (lf 516151) (lf 516151)) (node (lf 1153045214564942040) (lf 8707745986390446866446) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3506485) (lf 1098987168514834502) (lf 3506485) (lf 3506485))) (node (node (lf 7046897713) (lf 7896017206044386557996) (lf 7046897713) (lf 7046897713)) (node (lf 57729796874311) (lf 1130534359494672422) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789388489) (lf 1153049058022850582) (lf 132506789388489) (lf 132506789388489)) (lf 3195235))) (node (node (node (lf 13355786375) (lf 1008900885470511148) (lf 13355786375) (lf 13355786375)) (node (lf 3557187603) (lf 7527091336166825705524) (lf 3557187603) (lf 3557187603)) (node (lf 53331750395921) (lf 738665111048454152) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443539636) (lf 8707691956389057855526) (lf 16443539636) (lf 16443539636))) (node (node (lf 5435957257) (lf 1008916278633300040) (lf 5435957257) (lf 5435957257)) (node (lf 4362543159) (lf 8855337980866691924032) (lf 4362543159) (lf 4362543159)) (node (lf 15101272265) (lf 9076842994153359736840) (lf 15101272265) (lf 15101272265)) (node (lf 141303352131776) (lf 882806687403638840) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 794641) (lf 7084369458605781860368) (lf 794641) (lf 794641)) (node (lf 11806208975238779568176) (lf 1130537656016338952) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990891) (lf 8707601874500905631764) (lf 1990891) (lf 1990891)) (node (lf 3473729) (lf 1099005860212703312) (lf 3473729) (lf 3473729))) (node (node (lf 24741897609229) (lf 8265006130714777223212) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135754527527676485877768) (lf 1130512370469748792) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132507057873101) (lf 891802890870849572) (lf 132507057873101) (lf 132507057873101)) (lf 3457393)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062952877763625100) (lf 1008900882853265452) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679563) (lf 1130534361642156102) (lf 1679563) (lf 1679563)) (node (lf 17114718443) (lf 882795692287361060) (lf 17114718443) (lf 17114718443))) (node (node (lf 11476787339) (lf 878307492533633076) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593222676) (lf 8265060178308352278580) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973254165) (lf 972852292208689160) (lf 5973254165) (lf 5973254165)) (node (lf 7986913337) (lf 9076897053841562697766) (lf 7986913337) (lf 7986913337))) (node (node (lf 1243022085866012676) (lf 1144031966183538774) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1548467) (lf 8855355999663247949896) (lf 1548467) (lf 1548467)) (node (lf 794717) (lf 6051198666989325418510) (lf 794717) (lf 794717)) (node (lf 3162391) (lf 7969885260326791331908) (lf 3162391) (lf 3162391))) (node (node (lf 8412526040113556504708) (lf 9371846788543219826704) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5167947781) (lf 1130531059751780372) (lf 5167947781) (lf 5167947781)) (node (lf 16443547845) (lf 738672807629848598) (lf 16443547845) (lf 16443547845)) (node (lf 3178833) (lf 9076861061328427384936) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409359877) (lf 900809545336029200) (lf 1409359877) (lf 1409359877)) (node (lf 1071961176664260774) (lf 8855256906177794457646) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344827885064449117683724) (lf 1130533264412213352) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13577312605488510992432) (lf 140748494864420) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11610988677) (lf 1008906378532118582) (lf 11610988677) (lf 11610988677)) (node (lf 65424767508503) (lf 7896071254737473241142) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151126) (lf 8560172030501967134728) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056435) (lf 108857020432432) (lf 2056435) (lf 2056435))) (node (node (lf 14429905047) (lf 6715389541134645952528) (lf 14429905047) (lf 14429905047)) (node (lf 12953559221) (lf 9371909871923351961676) (lf 12953559221) (lf 12953559221)) (node (lf 15101321431) (lf 8560036925811680657422) (lf 15101321431) (lf 15101321431)) (node (lf 3522857) (lf 9076770969544670511172) (lf 3522857) (lf 3522857))) (node (node (lf 3288653833) (lf 7084333445201925619756) (lf 3288653833) (lf 3288653833)) (node (lf 127008023060679) (lf 1098968477287219236) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911047) (lf 7231952421693516349462) (lf 16040911047) (lf 16040911047)) (lf 3391835))) (node (node (node (lf 1105927) (lf 1143993478645571600) (lf 1105927) (lf 1105927)) (node (lf 3288702993) (lf 8265060175009817395246) (lf 3288702993) (lf 3288702993)) (node (lf 14966907023) (lf 9002650693891923230728) (lf 14966907023) (lf 14966907023)) (node (lf 16309182643) (lf 828753594659766310) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361898509) (lf 1008913531800387648) (lf 44531361898509) (lf 44531361898509)) (node (lf 135801968320663) (lf 8265105215404137693238) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288983) (lf 1062924286098538504) (lf 6510288983) (lf 6510288983)) (node (lf 9445881521099733975230) (lf 1108013059601662000) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 118759605059720) (lf 8855220860888101011472) (lf 118759605059720) (lf 118759605059720)) (node (lf 1040447) (lf 1144046255204171888) (lf 1040447) (lf 1040447)) (node (lf 843877) (lf 8560262105793049591822) (lf 843877) (lf 843877)) (node (lf 3424567) (lf 9002983994349209714758) (lf 3424567) (lf 3424567))) (node (node (lf 10920940896786848202760) (lf 9371756731943835041836) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 57729259986953) (lf 138001057775664) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108541542600) (lf 6789149506826970382372) (lf 128108541542600) (lf 128108541542600)) (lf 3178861))) (node (node (node (lf 11208417415) (lf 94568939749420) (lf 11208417415) (lf 11208417415)) (node (lf 16308936883) (lf 819754096549871668) (lf 16308936883) (lf 16308936883)) (node (lf 62127843385361) (lf 9002749773083725561864) (lf 62127843385361) (lf 62127843385361)) (node (lf 8523800631) (lf 7969876236634862157862) (lf 8523800631) (lf 8523800631))) (node (node (lf 79724190736521) (lf 1144024264971190339) (lf 79724190736521) (lf 79724190736521)) (node (lf 466997) (lf 8265060184905422045248) (lf 466997) (lf 466997)) (node (lf 778323) (lf 9076861008551869251592) (lf 778323) (lf 778323)) (node (lf 3293443) (lf 891813886658396216) (lf 3293443) (lf 3293443))) (node (node (lf 303139) (lf 8264961079325340647440) (lf 303139) (lf 303139)) (node (lf 1153027620231151800) (lf 1130484879725854732) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990819) (lf 828743700665794580) (lf 1990819) (lf 1990819)) (node (lf 3195205) (lf 1099008059235991632) (lf 3195205) (lf 3195205))) (node (node (lf 59926672416781) (lf 7527172396562072010796) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107668906183) (lf 1130537659237564472) (lf 128107668906183) (lf 128107668906183)) (node (lf 132507057627309) (lf 1062939679261065252) (lf 132507057627309) (lf 132507057627309)) (lf 3375481)))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 1597573) (lf 1597573)) (node (lf 61026184060967) (lf 6715425586424339398702) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679437) (lf 138003205521488) (lf 1679437) (lf 1679437)) (node (lf 9372026984762366017710) (lf 891802891542118436) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 42334217707533) (lf 1008913530995081268) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702591025317) (lf 8265105214304626065460) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544200349672228290580) (lf 1098953083654111240) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 7852597337) (lf 972878680487821360) (lf 7852597337) (lf 7852597337))) (node (node (lf 1220741) (lf 1080987068958376032) (lf 1220741) (lf 1220741)) (node (lf 1564843) (lf 8855401035659521736776) (lf 1564843) (lf 1564843)) (node (lf 1024093) (lf 6789140487533087719438) (lf 1024093) (lf 1024093)) (node (lf 3408159) (lf 9076689904751377694788) (lf 3408159) (lf 3408159))) (node (node (lf 100617059360903) (lf 918813497142902800) (lf 100617059360903) (lf 100617059360903)) (node (lf 918844288368394372) (lf 1130531059885998102) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047274567) (lf 8781388851895389683734) (lf 7047274567) (lf 7047274567)) (node (lf 3342673) (lf 9076897092324469669996) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630683653) (lf 918841536031588368) (lf 4630683653) (lf 4630683653)) (node (lf 8781505959233624260750) (lf 7896071250339426730030) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871693) (lf 140754334580840) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192107241) (lf 9076770951952484466724) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1171471) (lf 1144021519950659638) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855654) (lf 9371810780636921724982) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415303) (lf 9076680864566774104072) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020088513050675216444) (lf 118753162035248) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12416376981) (lf 7895981161854204739600) (lf 12416376981) (lf 12416376981)) (node (lf 1548469) (lf 1080976069077368908) (lf 1548469) (lf 1548469)) (node (lf 17114587351) (lf 1098956382188994574) (lf 17114587351) (lf 17114587351)) (node (lf 3359023) (lf 1153049061109858372) (lf 3359023) (lf 3359023))) (node (node (lf 7046750217) (lf 8264925065921484406828) (lf 7046750217) (lf 7046750217)) (node (lf 15503777927) (lf 137999849750566) (lf 15503777927) (lf 15503777927)) (node (lf 15503777959) (lf 882787995705966614) (lf 15503777959) (lf 15503777959)) (lf 3318163))) (node (node (node (lf 1543626759) (lf 878300894926897196) (lf 1543626759) (lf 1543626759)) (node (lf 62125695672337) (lf 8855401021365870575662) (lf 62125695672337) (lf 62125695672337)) (node (lf 130855441318030) (lf 675614716265152520) (lf 130855441318030) (lf 130855441318030)) (node (lf 8389566517) (lf 1044926379994775590) (lf 8389566517) (lf 8389566517))) (node (node (lf 44533509398543) (lf 105561438314560) (lf 44533509398543) (lf 44533509398543)) (node (lf 9076626847213796245654) (lf 1008906380411404342) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401673) (lf 140746615816200) (lf 5973401673) (lf 5973401673)) (node (lf 141304358904001) (lf 1108015258624950320) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 12617678988) (lf 7084360451406527102992) (lf 12617678988) (lf 12617678988)) (node (lf 12819292335) (lf 1130504670667014152) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 1153049057485979662) (lf 1925349) (lf 1925349)) (node (lf 3391803) (lf 9003074066341757288518) (lf 3391803) (lf 3391803))) (node (node (lf 11611234443) (lf 7896026213243641315372) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745221) (lf 138003205521456) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040960235) (lf 7969741127546529169444) (lf 16040960235) (lf 16040960235)) (lf 3342701))) (node (node (node (lf 9740205138888510980100) (lf 810743601377476654) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8929043885775664726162) (lf 7896071253637961613364) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396716465226405969936) (lf 7231871349203642138632) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 140204310421719) (lf 9076689888258703278118) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 9731948680) (lf 1008918473160097859) (lf 9731948680) (lf 9731948680)) (node (lf 12953526455) (lf 8265105220901695832128) (lf 12953526455) (lf 12953526455)) (node (lf 1827037) (lf 6051171644292049518604) (lf 1827037) (lf 1827037)) (node (lf 3482023) (lf 9076689898154307928120) (lf 3482023) (lf 3482023))) (node (node (lf 1400995) (lf 7379562399781945344016) (lf 1400995) (lf 1400995)) (node (lf 140750441906360) (lf 137998105182220) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047258181) (lf 8707754996888236507156) (lf 7047258181) (lf 7047258181)) (node (lf 3211591) (lf 1108019656671526992) (lf 3211591) (lf 3211591))) (node (node (lf 90673421184014633310388236) (lf 900814491796176940) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 119310502109321) (lf 1130522266879852612) (lf 119310502109321) (lf 119310502109321)) (node (lf 1067481769849749676) (lf 140748494602276) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3506553)))) (node (node (node (node (lf 1597575) (lf 810727102260609040) (lf 1597575) (lf 1597575)) (node (lf 91276186993368266130636814) (lf 7896017207143898185774) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928551710789) (lf 138005084799056) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856946225) (lf 9076689887159191650340) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11610988683) (lf 1144013272338382900) (lf 11610988683) (lf 11610988683)) (node (lf 9002857885867424759972) (lf 8855446060660679245876) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262711091220) (lf 828737103596027912) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 1693418338862825560) (lf 140749836845104) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1237015) (lf 1144037459110920259) (lf 1237015) (lf 1237015)) (node (lf 2056363) (lf 1008916276016054344) (lf 2056363) (lf 2056363)) (node (lf 1810637) (lf 7969732108252646506510) (lf 1810637) (lf 1810637)) (node (lf 3244321) (lf 1062957271447371844) (lf 3244321) (lf 3244321))) (node (node (lf 1035923583015338118) (lf 963849493416689680) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1630279) (lf 137999715532836) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 747680004737122326) (lf 7986798663) (lf 7986798663)) (lf 3473749))) (node (node (node (lf 11074084997) (lf 1008913528579162128) (lf 11074084997) (lf 11074084997)) (node (lf 62125695688749) (lf 9371810776238875213870) (lf 62125695688749) (lf 62125695688749)) (node (lf 990904631520952460) (lf 1130538762775740532) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507124990184) (lf 9076843009546522525732) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9731956875) (lf 918839888039215168) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730988573316399126) (lf 8855337975369133785142) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116066455) (lf 8560181037701221892104) (lf 135804116066455) (lf 135804116066455)) (node (lf 14093884496544902529086) (lf 134148203872304) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14564139159) (lf 9371720687753653223440) (lf 14564139159) (lf 14564139159)) (node (lf 4362592303) (lf 1008923972597448790) (lf 4362592303) (lf 4362592303)) (node (lf 12986944728738600517712) (lf 8560117990604973473806) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375413) (lf 972886377069412422) (lf 3375413) (lf 3375413))) (node (node (lf 3825508361) (lf 6715425585324827770924) (lf 3825508361) (lf 3825508361)) (node (lf 48933166964805) (lf 137999850012710) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584161865) (lf 8707754997987748134934) (lf 7584161865) (lf 7584161865)) (lf 3473761))) (node (node (node (lf 4765048839) (lf 864785690951942188) (lf 4765048839) (lf 4765048839)) (node (lf 62126769446929) (lf 9371954891426951331886) (lf 62126769446929) (lf 62126769446929)) (node (lf 53331750395977) (lf 738665108900970504) (lf 53331750395977) (lf 53331750395977)) (node (lf 134706416615604) (lf 140748628820006) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 3288473613) (lf 918844280247222339) (lf 3288473613) (lf 3288473613)) (node (lf 35737953558581) (lf 1144014369366966326) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288969) (lf 1153040260990173192) (lf 6510288969) (lf 6510288969)) (node (lf 141304291786944) (lf 1108019656671526960) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 120958896734348) (lf 8264952072126085890064) (lf 120958896734348) (lf 120958896734348)) (node (lf 1581121) (lf 1130522262853320712) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 9076897040647423164430) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 1062968266563715152) (lf 3350935) (lf 3350935))) (node (node (lf 1417261) (lf 9371765739143089799212) (lf 1417261) (lf 1417261)) (node (lf 48933703852041) (lf 138005084799024) (lf 48933703852041) (lf 48933703852041)) (node (lf 68727060930605) (lf 9076545771971115532324) (lf 68727060930605) (lf 68727060930605)) (lf 3309935))) (node (node (node (lf 9731907717) (lf 1008901984982138926) (lf 9731907717) (lf 9731907717)) (node (lf 64324987412517) (lf 9371810779537410097204) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728595) (lf 8560036922513145774088) (lf 1728595) (lf 1728595)) (node (lf 140204310192311) (lf 9002983976757023670310) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10134659219) (lf 112163273277516) (lf 10134659219) (lf 10134659219)) (node (lf 499755) (lf 8855446067257749012544) (lf 499755) (lf 499755)) (node (lf 1827027) (lf 1098955282677366796) (lf 1827027) (lf 1827027)) (node (lf 3227913) (lf 140749837041720) (lf 3227913) (lf 3227913))) (node (node (lf 3557072901) (lf 8855301925681393827856) (lf 3557072901) (lf 3557072901)) (node (lf 680003) (lf 1130538755796418572) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 9076861015148939018260) (lf 6778560549) (lf 6778560549)) (node (lf 3342663) (lf 9003056061838852423768) (lf 3342663) (lf 3342663))) (node (node (lf 95119232770189) (lf 8855355984270085161004) (lf 95119232770189) (lf 95119232770189)) (node (lf 972888033719779464) (lf 1098986069473263684) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13503521126143666995246) (lf 7969822192339821985828) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3375485))))) (node (node (node (node (node (lf 155653) (lf 3506557) (lf 155653) (lf 155653)) (node (lf 1062952877763674276) (lf 963864886579478572) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1663051) (lf 1130522267014070342) (lf 1663051) (lf 1663051)) (node (lf 17114734831) (lf 9076626836764408348708) (lf 17114734831) (lf 17114734831))) (node (node (lf 9597722763) (lf 819754099167117364) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337380) (lf 900818889842688052) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5973368901) (lf 882780298319101960) (lf 5973368901) (lf 5973368901)) (node (lf 1144050110474928310) (lf 1153051258119880742) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1220629) (lf 117656066375747) (lf 1220629) (lf 1220629)) (node (lf 1007667) (lf 1144019866925105216) (lf 1007667) (lf 1007667)) (node (lf 2056395) (lf 9003074034455920082956) (lf 2056395) (lf 2056395)) (node (lf 3326223) (lf 9076897063737167347768) (lf 3326223) (lf 3326223))) (node (node (lf 1026919682631049378) (lf 8265042144118633463824) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1613893) (lf 1130494775867523092) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 6789140491931134230550) (lf 16443613413) (lf 16443613413)) (node (lf 3440973) (lf 1153055659521900632) (lf 3440973) (lf 3440973)))) (node (node (node (lf 7158066364012550996100) (lf 864770297789153296) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218744414351) (lf 7084369475098456277038) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551661581) (lf 1130537661385048152) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722695729) (lf 1071946878650286116) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11611021453) (lf 918834384642531382) (lf 11611021453) (lf 11611021453)) (node (lf 1499191) (lf 1144013269855338548) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 7305793433487435923464) (lf 65426780905495) (lf 65426780905495)) (node (lf 1024123) (lf 1098986069003108400) (lf 1024123) (lf 1024123))) (node (node (lf 14429642899) (lf 139651063988348) (lf 14429642899) (lf 14429642899)) (node (lf 4094074925) (lf 8265105227498765598796) (lf 4094074925) (lf 4094074925)) (node (lf 8523604055) (lf 9076536752677232869390) (lf 8523604055) (lf 8523604055)) (node (lf 3326247) (lf 8560262135479863541828) (lf 3326247) (lf 3326247))) (node (node (lf 2617548809) (lf 1080943083728535568) (lf 2617548809) (lf 2617548809)) (node (lf 12027736550504384708614) (lf 1130531060825522212) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257863) (lf 1098960780235505686) (lf 15638257863) (lf 15638257863)) (lf 3424599))) (node (node (node (lf 11074183301) (lf 79173159247888) (lf 11074183301) (lf 11074183301)) (node (lf 62126769446959) (lf 900815591307804718) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040681671) (lf 639585917098639368) (lf 16040681671) (lf 16040681671)) (node (lf 16577896691) (lf 9076897052742051069988) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222791) (lf 963877535526600768) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669463) (lf 8855355989767643299894) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061472918) (lf 1153030365385375752) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304358953151) (lf 1062977062656868400) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 101165137297544) (lf 7527055287578597376016) (lf 101165137297544) (lf 101165137297544)) (node (lf 8523341879) (lf 1080987064193646688) (lf 8523341879) (lf 8523341879)) (node (lf 140752589668572) (lf 8707754993589701623822) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522869) (lf 1107994367903793222) (lf 3522869) (lf 3522869))) (node (node (lf 7046832137) (lf 8264952087519248678956) (lf 7046832137) (lf 7046832137)) (node (lf 44535120453641) (lf 1130537658029604902) (lf 44535120453641) (lf 44535120453641)) (node (lf 1080992019110461640) (lf 9076861016248450646038) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3228003))) (node (node (node (lf 10134610055) (lf 1008900880973979692) (lf 10134610055) (lf 10134610055)) (node (lf 7717953587) (lf 7896026217641687826484) (lf 7717953587) (lf 7717953587)) (node (lf 62127843418129) (lf 7969732104954111623176) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023543) (lf 9076626837863919976486) (lf 2023543) (lf 2023543))) (node (node (lf 44533509398537) (lf 1008916274136809539) (lf 44533509398537) (lf 44533509398537)) (node (lf 466999) (lf 900825486912454720) (lf 466999) (lf 466999)) (node (lf 123159866687688) (lf 1153049057083326472) (lf 123159866687688) (lf 123159866687688)) (node (lf 3187075) (lf 8560172056890246201400) (lf 3187075) (lf 3187075))) (node (node (lf 794689) (lf 7379517363785671557136) (lf 794689) (lf 794689)) (node (lf 141300197744825) (lf 1130538755527983112) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925315) (lf 81369229557780) (lf 1925315) (lf 1925315)) (node (lf 3522881) (lf 1108013059601662032) (lf 3522881) (lf 3522881))) (node (node (lf 59926403964965) (lf 8855301941074556616748) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502125765) (lf 138001057972280) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507057873069) (lf 90165322580004) (lf 132507057873069) (lf 132507057873069)) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 9371954890327439704108) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 1130537660177088582) (lf 13758980235) (lf 13758980235)) (node (lf 17114718439) (lf 7969876235535350530084) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624270987) (lf 900827139937992756) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740197) (lf 8855355988668131672116) (lf 101716973740197) (lf 101716973740197)) (node (lf 7852466197) (lf 1044909887320358920) (lf 7852466197) (lf 7852466197)) (node (lf 7986815065) (lf 1153055656166457382) (lf 7986815065) (lf 7986815065))) (node (node (lf 1220755) (lf 1080987063388209187) (lf 1220755) (lf 1220755)) (node (lf 1548459) (lf 918844283468480584) (lf 1548459) (lf 1548459)) (node (lf 6510321741) (lf 6051207674188580175886) (lf 6510321741) (lf 6510321741)) (node (lf 3227927) (lf 8560181070686570725444) (lf 3227927) (lf 3227927))) (node (node (lf 1368103) (lf 7896125277042280857616) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 140754333892628) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 7969732112650693017622) (lf 16443547813) (lf 16443547813)) (node (lf 3211601) (lf 1153051262549065832) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630585349) (lf 900799095143686160) (lf 4630585349) (lf 4630585349)) (node (lf 1071952929991475342) (lf 819750798014988334) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344827939109294114947084) (lf 1130534363923857512) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577312605488510795824) (lf 8560262117887677497380) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13758472325) (lf 1008913531129298998) (lf 13758472325) (lf 13758472325)) (node (lf 65424633258007) (lf 8265006136212335362102) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038939215052822) (lf 8707745983091911983112) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056427) (lf 1044943972181000240) (lf 2056427) (lf 2056427))) (node (node (lf 118209782145171) (lf 7084324422609508073488) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559213) (lf 8855446073854818779212) (lf 12953559213) (lf 12953559213)) (node (lf 1843423) (lf 1153012773601722382) (lf 1843423) (lf 1843423)) (node (lf 3375405) (lf 8707908145663846449220) (lf 3375405) (lf 3375405))) (node (node (lf 7046832167) (lf 7379481350381815316524) (lf 7046832167) (lf 7046832167)) (node (lf 118210990497927) (lf 1130537657895387172) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 7305739397988488773654) (lf 16040911015) (lf 16040911015)) (lf 3440987))) (node (node (node (lf 1543577607) (lf 1144021517400522768) (lf 1543577607) (lf 1543577607)) (node (lf 7583703085) (lf 8855355985369596788782) (lf 7583703085) (lf 7583703085)) (node (lf 16040648847) (lf 7305577260705321746440) (lf 16040648847) (lf 16040648847)) (node (lf 9224480056519836713138) (lf 882796790993518630) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44531361898505) (lf 1080969474624847936) (lf 44531361898505) (lf 44531361898505)) (node (lf 7010591510958326464662) (lf 8855401025763917086774) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401673) (lf 1071931485487497224) (lf 5973401673) (lf 5973401673)) (node (lf 9445881521099197104318) (lf 140753058463792) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 118759605043336) (lf 783705508321542160) (lf 118759605043336) (lf 118759605043336)) (node (lf 12953575607) (lf 1130493675550572552) (lf 12953575607) (lf 12953575607)) (node (lf 876647) (lf 8707836058382994440206) (lf 876647) (lf 876647)) (node (lf 3506487) (lf 8707908146763358076998) (lf 3506487) (lf 3506487))) (node (node (lf 1400875) (lf 7084369473998944649260) (lf 1400875) (lf 1400875)) (node (lf 48933703852101) (lf 138001863180336) (lf 48933703852101) (lf 48933703852101)) (node (lf 131957033582792) (lf 7231871364596804927524) (lf 131957033582792) (lf 131957033582792)) (lf 3195245))) (node (node (node (lf 13355901063) (lf 94566322036780) (lf 13355901063) (lf 13355901063)) (node (lf 12282388627) (lf 9371765743541136310324) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192721) (lf 1153011673687425032) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986798679) (lf 9076680881059448520742) (lf 7986798679) (lf 7986798679))) (node (node (lf 79724123619464) (lf 1144024269602144328) (lf 79724123619464) (lf 79724123619464)) (node (lf 532537) (lf 8855355995265201438784) (lf 532537) (lf 532537)) (node (lf 778315) (lf 1153051256106614792) (lf 778315) (lf 778315)) (node (lf 3326211) (lf 8560181064089500958776) (lf 3326211) (lf 3326211))) (node (node (lf 319523) (lf 8855256889685120040976) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 1130494775330652172) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8929278100447367282850) (lf 7305793440084505690132) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227973) (lf 1108015258624950352) (lf 3227973) (lf 3227973))) (node (node (lf 59926403915789) (lf 7896107278036934131756) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125705) (lf 140754334187576) (lf 119310502125705) (lf 119310502125705)) (node (lf 1080994218402152652) (lf 1071946878650023972) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3408249)))) (node (node (node (node (lf 1138823) (lf 3539327) (lf 1138823) (lf 1138823)) (node (lf 61026184060943) (lf 7084360467899201519662) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535388921925) (lf 138004279394384) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974385) (lf 7969885242734605287460) (lf 1974385) (lf 1974385))) (node (node (lf 9731940491) (lf 98966986260532) (lf 9731940491) (lf 9731940491)) (node (lf 134702591025301) (lf 8855401024664405458996) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262711205908) (lf 140746615554056) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 7852597305) (lf 1044936275599491120) (lf 7852597305) (lf 7852597305))) (node (node (lf 1482901) (lf 123156242071648) (lf 1482901) (lf 1482901)) (node (lf 2056383) (lf 963880279742267464) (lf 2056383) (lf 2056383)) (node (lf 8389369933) (lf 7231862345302922264590) (lf 8389369933) (lf 8389369933)) (node (lf 3440927) (lf 1153030369411907652) (lf 3440927) (lf 3440927))) (node (node (lf 127005875364007) (lf 9371864802941729341456) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412634141899923931268) (lf 1130537656955863062) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986864231) (lf 9002749780780306956310) (lf 7986864231) (lf 7986864231)) (node (lf 3375445) (lf 1153055660864077932) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630814725) (lf 963877532305375248) (lf 4630814725) (lf 4630814725)) (node (lf 3288719405) (lf 8265006131814288850990) (lf 3288719405) (lf 3288719405)) (node (lf 130305886822541) (lf 1130537662727225452) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303419363565) (lf 1153040262869221412) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3154255887) (lf 900825489529700416) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407855638) (lf 7527172402059630149686) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 1153029265873731592) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088513050138345532) (lf 127550328799280) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14563860629) (lf 8264916043329066860560) (lf 14563860629) (lf 14563860629)) (node (lf 1548461) (lf 9372026965513663807564) (lf 1548461) (lf 1548461)) (node (lf 2089183) (lf 1107963581577953294) (lf 2089183) (lf 2089183)) (node (lf 3408175) (lf 9003074065242245660740) (lf 3408175) (lf 3408175))) (node (node (lf 3825606693) (lf 8855220876281263800364) (lf 3825606693) (lf 3825606693)) (node (lf 8486466154191170060422) (lf 1130504672680280102) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266164902) (lf 8560172038198548529174) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375457))) (node (node (node (lf 4764852231) (lf 819749701120606252) (lf 4764852231) (lf 4764852231)) (node (lf 4362477585) (lf 963865986091106350) (lf 4362477585) (lf 4362477585)) (node (lf 130856783528078) (lf 8559964864919107715080) (lf 130856783528078) (lf 130856783528078)) (node (lf 958517) (lf 1062940778772693030) (lf 958517) (lf 958517))) (node (node (lf 1140957193) (lf 107215269625920) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651826838) (lf 9371954895824997842998) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288969) (lf 8560262102494514708488) (lf 6510288969) (lf 6510288969)) (node (lf 141304358772929) (lf 140753326932016) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 14765162636) (lf 7379508356586416799760) (lf 14765162636) (lf 14765162636)) (node (lf 17114325175) (lf 1130511267736879112) (lf 17114325175) (lf 17114325175)) (node (lf 1990885) (lf 9003074035555431710734) (lf 1990885) (lf 1990885)) (node (lf 3440955) (lf 9076861042636729712710) (lf 3440955) (lf 3440955))) (node (node (lf 11745452171) (lf 8264961094718503436332) (lf 11745452171) (lf 11745452171)) (node (lf 48933166948361) (lf 138004279394352) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726059) (lf 8560036937906308562980) (lf 15906726059) (lf 15906726059)) (lf 3211631))) (node (node (node (lf 9731907719) (lf 819750800632234030) (lf 9731907719) (lf 9731907719)) (node (lf 1482805) (lf 8265006135112823734324) (lf 1482805) (lf 1482805)) (node (lf 12396716473473078755344) (lf 7305658325498614562824) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 140204310421687) (lf 1044926379995037734) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 9731932296) (lf 1008918479804039244) (lf 9731932296) (lf 9731932296)) (node (lf 12953526453) (lf 8855401031261475225664) (lf 12953526453) (lf 12953526453)) (node (lf 1810643) (lf 738667307924226060) (lf 1810643) (lf 1810643)) (node (lf 3547567) (lf 1044936275599687736) (lf 3547567) (lf 3547567))) (node (node (lf 1466531) (lf 7527136352371890192400) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 1130522263121756172) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 1098959680724140052) (lf 7852630117) (lf 7852630117)) (node (lf 3227975) (lf 140753863868496) (lf 3227975) (lf 3227975))) (node (node (lf 90673421238059478307651596) (lf 9371846803936382615596) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595131529) (lf 1130531062973005892) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080994217999302828) (lf 7231952429390097743908) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3539321)))) (node (node (node (node (lf 1204363) (lf 878300893047848976) (lf 1204363) (lf 1204363)) (node (lf 91277957943850287122169894) (lf 8264952088618760306734) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928551710733) (lf 138005219033168) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129856913489) (lf 1153030367264423972) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13758472331) (lf 1144021519816441908) (lf 13758472331) (lf 13758472331)) (node (lf 9002857885867424759956) (lf 1008905280899776564) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 8560117987306438590472) (lf 1761367) (lf 1761367)) (node (lf 1693418338862825528) (lf 891820483057057840) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 5838659591) (lf 1144037463741677664) (lf 5838659591) (lf 5838659591)) (node (lf 1126004373065187498) (lf 9371954905720602493000) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1826911) (lf 8560027918612425900046) (lf 1826911) (lf 1826911)) (node (lf 3277089) (lf 1071964470836330564) (lf 3277089) (lf 3277089))) (node (node (lf 1035927981061849222) (lf 9371909838938003128336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12027736550504451858498) (lf 1130504672546062372) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986798631) (lf 7305658333195195957270) (lf 7986798631) (lf 7986798631)) (lf 3490133))) (node (node (node (lf 13221568645) (lf 1080953530431176720) (lf 13221568645) (lf 13221568645)) (node (lf 4362477615) (lf 7527172397661583638574) (lf 4362477615) (lf 4362477615)) (node (lf 1062962225558880396) (lf 140753863925876) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140753663541484) (lf 1153049058962374692) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 96216999387271) (lf 918839882200670272) (lf 96216999387271) (lf 96216999387271)) (node (lf 101717107957927) (lf 900819989354315830) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571270) (lf 8707754990291166740488) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14093884496544902398014) (lf 135247849717808) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12416360585) (lf 6641611572038928285712) (lf 12416360585) (lf 12416360585)) (node (lf 532543) (lf 9371954913417183887446) (lf 532543) (lf 532543)) (node (lf 141302345490649) (lf 9002839848374808018958) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391797) (lf 1044943972181082182) (lf 3391797) (lf 3391797))) (node (node (lf 7046897701) (lf 7084360466799689891884) (lf 7046897701) (lf 7046897701)) (node (lf 57729259987013) (lf 1130522264866586662) (lf 57729259987013) (lf 57729259987013)) (node (lf 925801) (lf 1044917583902015510) (lf 925801) (lf 925801)) (lf 3490145))) (node (node (node (lf 9597689991) (lf 878307491996762156) (lf 9597689991) (lf 9597689991)) (node (lf 91882494649641645491191824) (lf 1080959576402952238) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 62127843418185) (lf 6789140484234552836104) (lf 62127843418185) (lf 62127843418185)) (node (lf 16443654324) (lf 7231952430489609371686) (lf 16443654324) (lf 16443654324))) (node (node (lf 5435957261) (lf 963880282359513160) (lf 5435957261) (lf 5435957261)) (node (lf 3825655861) (lf 7527172407557188288576) (lf 3825655861) (lf 3825655861)) (node (lf 123709622509769) (lf 8707908112678497615880) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304291655872) (lf 140753863868464) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 188431) (lf 8855247882485865283600) (lf 188431) (lf 188431)) (node (lf 4362575929) (lf 1130531058946473992) (lf 4362575929) (lf 4362575929)) (node (lf 1990887) (lf 6051207677487115059220) (lf 1990887) (lf 1990887)) (node (lf 3375425) (lf 1098997064119550032) (lf 3375425) (lf 3375425))) (node (node (lf 26941055131685) (lf 7379562415175108132908) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874249) (lf 138005219033136) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129722466349) (lf 1153012775078117412) (lf 62129722466349) (lf 62129722466349)) (lf 3342703))) (node (node (node (lf 13490004101) (lf 1008913530592428078) (lf 13490004101) (lf 13490004101)) (node (lf 31339638464533) (lf 7527172400960118521908) (lf 31339638464533) (lf 31339638464533)) (node (lf 712787) (lf 8707610875103090622472) (lf 712787) (lf 712787)) (node (lf 1144050111280365782) (lf 1153040263003439142) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 14161191059) (lf 1144026463994478659) (lf 14161191059) (lf 14161191059)) (node (lf 1007677) (lf 1008911877969543232) (lf 1007677) (lf 1007677)) (node (lf 1827019) (lf 140746883989516) (lf 1827019) (lf 1827019)) (node (lf 3260681) (lf 9002983986652628320312) (lf 3260681) (lf 3260681))) (node (node (lf 6778429477) (lf 864770301614358544) (lf 6778429477) (lf 6778429477)) (node (lf 1614019) (lf 1130494775464869902) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 1153051256911921172) (lf 15906709733) (lf 15906709733)) (node (lf 3424585) (lf 9003074076237361938520) (lf 3424585) (lf 3424585))) (node (node (lf 130303739125925) (lf 918828890305691692) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044945627757707400) (lf 1130537660042870852) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507192090799) (lf 8560118002699601379364) (lf 132507192090799) (lf 132507192090799)) (lf 3391869))))) (node (node (node (node (node (lf 286731) (lf 3539325) (lf 286731) (lf 286731)) (node (lf 1062944631225090188) (lf 9371909854331165917228) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7181279307) (lf 1130531063107223622) (lf 7181279307) (lf 7181279307)) (node (lf 140203907735727) (lf 1153022670682914852) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11476770955) (lf 864790095440904244) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593337364) (lf 9371846808334429126708) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5570600981) (lf 891787497708060680) (lf 5570600981) (lf 5570600981)) (node (lf 7986913385) (lf 9076870032243798425638) (lf 7986913385) (lf 7986913385))) (node (node (lf 3556941843) (lf 117660831416406) (lf 3556941843) (lf 3556941843)) (node (lf 11585104751533025017898) (lf 7896125307828606435400) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1126021967398977738) (lf 9076861010750892507148) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3457297) (lf 1153055657374416952) (lf 3457297) (lf 3457297))) (node (node (lf 1026915284114751620) (lf 8855337954478412857360) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5167980613) (lf 137998641790996) (lf 5167980613) (lf 5167980613)) (node (lf 15906676933) (lf 7231862349700968775702) (lf 15906676933) (lf 15906676933)) (node (lf 3457357) (lf 8781713156148537688168) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1089541) (lf 878307490117713936) (lf 1089541) (lf 1089541)) (node (lf 131403384938639) (lf 7379517380278345973806) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947140) (lf 1130538760896692312) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722499121) (lf 1098968476817162276) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13758505101) (lf 918841538581725238) (lf 13758505101) (lf 13758505101)) (node (lf 31339772698647) (lf 7379562420672666271798) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151174) (lf 882780299124572168) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1040507) (lf 1107993268392067120) (lf 1040507) (lf 1040507))) (node (node (lf 12282159239) (lf 6420241635954756255760) (lf 12282159239) (lf 12282159239)) (node (lf 8389107765) (lf 8855401037858544992332) (lf 8389107765) (lf 8389107765)) (node (lf 778327) (lf 1153011674090078222) (lf 778327) (lf 778327)) (node (lf 3375401) (lf 8707836088069808390212) (lf 3375401) (lf 3375401))) (node (node (lf 7046750245) (lf 9372026932528314974224) (lf 7046750245) (lf 7046750245)) (node (lf 14430052551) (lf 1130533259848810532) (lf 14430052551) (lf 14430052551)) (node (lf 15638257831) (lf 1107967979624464406) (lf 15638257831) (lf 15638257831)) (lf 3490135))) (node (node (node (lf 13221666949) (lf 107212048400400) (lf 13221666949) (lf 13221666949)) (node (lf 62125695688721) (lf 9371846805035894243374) (lf 62125695688721) (lf 62125695688721)) (node (lf 13624729743) (lf 8559928836122088685576) (lf 13624729743) (lf 13624729743)) (node (lf 16577880275) (lf 1153055656032239652) (lf 16577880275) (lf 16577880275))) (node (node (lf 783705509597364358) (lf 1008911880586788928) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 135801968418983) (lf 918834387863830582) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798001593970114710) (lf 972852292208951304) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099734106334) (lf 1071984262045827120) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 118757323341960) (lf 7895990169053459496976) (lf 118757323341960) (lf 118757323341960)) (node (lf 516143) (lf 9372026976508780085344) (lf 516143) (lf 516143)) (node (lf 140752589668568) (lf 1044913185855504398) (lf 140752589668568) (lf 140752589668568)) (node (lf 3359031) (lf 140750776565830) (lf 3359031) (lf 3359031))) (node (node (lf 7046897673) (lf 8855247897879028072492) (lf 7046897673) (lf 7046897673)) (node (lf 57730333745223) (lf 1130538757541249062) (lf 57730333745223) (lf 57730333745223)) (node (lf 131957033582820) (lf 1153055655092715542) (lf 131957033582820) (lf 131957033582820)) (lf 3309923))) (node (node (node (lf 11208351879) (lf 1008913530458210348) (lf 11208351879) (lf 11208351879)) (node (lf 12282405043) (lf 8264961099116549947444) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192777) (lf 8560027915313891016712) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986896983) (lf 1153022670817132582) (lf 7986896983) (lf 7986896983))) (node (node (lf 5436219409) (lf 1008916280780783688) (lf 5436219409) (lf 5436219409)) (node (lf 4362543157) (lf 9371846814931498893376) (lf 4362543157) (lf 4362543157)) (node (lf 761939) (lf 8781713103371979554824) (lf 761939) (lf 761939)) (node (lf 3195139) (lf 9002893914660080746552) (lf 3195139) (lf 3195139))) (node (node (lf 6510092305) (lf 7527091316375616405520) (lf 6510092305) (lf 6510092305)) (node (lf 141300197728441) (lf 140754333794312) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925283) (lf 972858889278455828) (lf 1925283) (lf 1925283)) (node (lf 3547567) (lf 140753058463824) (lf 3547567) (lf 3547567))) (node (node (lf 26941055082509) (lf 864785694777147436) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147973) (lf 1130522266074546232) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507057823949) (lf 972867685371478052) (lf 132507057823949) (lf 132507057823949)) (lf 3506545)))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 1204357) (lf 1204357)) (node (lf 26941189349415) (lf 1080958476891324460) (lf 26941189349415) (lf 26941189349415)) (node (lf 1925323) (lf 1130538759688732742) (lf 1925323) (lf 1925323)) (node (lf 16040911023) (lf 8560172045895129923620) (lf 16040911023) (lf 16040911023))) (node (node (lf 909820592747806859) (lf 918841538447507508) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 103916265447589) (lf 918833288352202804) (lf 103916265447589) (lf 103916265447589)) (node (lf 7852302357) (lf 1062924286098276360) (lf 7852302357) (lf 7852302357)) (node (lf 7986815033) (lf 882806686598234160) (lf 7986815033) (lf 7986815033))) (node (node (lf 12147925139) (lf 1080987066810892384) (lf 12147925139) (lf 12147925139)) (node (lf 2056381) (lf 9371864833728054919240) (lf 2056381) (lf 2056381)) (node (lf 8389402717) (lf 6125057700878335901710) (lf 8389402717) (lf 8389402717)) (node (lf 3277079) (lf 8707755023276515573828) (lf 3277079) (lf 3277079))) (node (node (lf 3691372583) (lf 8265060158517142978576) (lf 3691372583) (lf 3691372583)) (node (lf 112713432342661) (lf 1130493676490096662) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 8560027923010472411158) (lf 15369543845) (lf 15369543845)) (node (lf 3244369) (lf 1153055660595642472) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483134469) (lf 900827137522073616) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176664260750) (lf 7379562416274619760686) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100344827939107644646129676) (lf 1130537662458789992) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13577312605488242360368) (lf 8707836070477622345764) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 13758734477) (lf 1080963977066709046) (lf 13758734477) (lf 13758734477)) (node (lf 65424633159703) (lf 8855301946572114755638) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748167) (lf 8781532959386884407304) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020088513050675347548) (lf 1062958370958917680) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 963870385950048390) (lf 7379472327789397770256) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1581245) (lf 1008918475039309900) (lf 1581245) (lf 1581245)) (node (lf 17114603743) (lf 828740400520232974) (lf 17114603743) (lf 17114603743)) (node (lf 3391789) (lf 9003056050843736145988) (lf 3391789) (lf 3391789))) (node (node (lf 3825524745) (lf 7527055302971760164908) (lf 3825524745) (lf 3825524745)) (node (lf 15503909063) (lf 1130538757407031332) (lf 15503909063) (lf 15503909063)) (node (lf 16577781959) (lf 9002839852772854530070) (lf 16577781959) (lf 16577781959)) (lf 3473755))) (node (node (node (lf 2617319431) (lf 783720904101576748) (lf 2617319431) (lf 2617319431)) (node (lf 35737416605713) (lf 918829989817319470) (lf 35737416605713) (lf 35737416605713)) (node (lf 130856783528134) (lf 7231799291609604079624) (lf 130856783528134) (lf 130856783528134)) (node (lf 2007157) (lf 91264834207782) (lf 2007157) (lf 2007157))) (node (node (lf 3288473615) (lf 1080971125838446656) (lf 3288473615) (lf 3288473615)) (node (lf 9076653869361651925158) (lf 963870384137617462) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 729175) (lf 1098953083654373384) (lf 729175) (lf 729175)) (node (lf 9408965512754617893054) (lf 1071986461069115440) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12684796045) (lf 9371729694952907980816) (lf 12684796045) (lf 12684796045)) (node (lf 12953575599) (lf 1130494775062216712) (lf 12953575599) (lf 12953575599)) (node (lf 106994141370981130044981282) (lf 9002983963562884136974) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522871) (lf 9003056051943247773766) (lf 3522871) (lf 3522871))) (node (node (lf 3154485291) (lf 7379517379178834346028) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874309) (lf 138001997414448) (lf 57729796874309) (lf 57729796874309)) (node (lf 131957033566408) (lf 7305658340891777351716) (lf 131957033566408) (lf 131957033566408)) (lf 3244397))) (node (node (node (lf 13356032135) (lf 1144008874291871788) (lf 13356032135) (lf 13356032135)) (node (lf 16308953267) (lf 7379562419573154644020) (lf 16308953267) (lf 16308953267)) (node (lf 12396716473473078755400) (lf 747672308155727880) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7986667575) (lf 891803991053746214) (lf 7986667575) (lf 7986667575))) (node (node (lf 79724123619464) (lf 963882476215304259) (lf 79724123619464) (lf 79724123619464)) (node (lf 106115288719541) (lf 918839885421969472) (lf 106115288719541) (lf 106115288719541)) (node (lf 680011) (lf 9076897037348888281096) (lf 680011) (lf 680011)) (node (lf 3350935) (lf 8707755016679445807160) (lf 3350935) (lf 3350935))) (node (node (lf 1351843) (lf 819734305340571664) (lf 1351843) (lf 1351843)) (node (lf 140750441922748) (lf 137998104920076) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876069) (lf 8560172037099036901396) (lf 1876069) (lf 1876069)) (node (lf 3293509) (lf 140753326932048) (lf 3293509) (lf 3293509))) (node (node (lf 90671650296583557193433100) (lf 8265042159511796252716) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128106595147913) (lf 1130512371275055172) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080994218402152620) (lf 1098968476816900132) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3424633)))) (node (node (node (node (lf 1204359) (lf 783715955024183312) (lf 1204359) (lf 1204359)) (node (lf 61026049810471) (lf 7379508373079091216430) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162635) (lf 138004547862608) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129856946281) (lf 8560181053094384680996) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 95117487743115) (lf 98964368547892) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702322458773) (lf 963869284625989684) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308436063285182484) (lf 7231952413996934955016) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 7852466233) (lf 1098979471933243440) (lf 7852466233) (lf 7852466233))) (node (node (lf 12147925125) (lf 123153624596547) (lf 12147925125) (lf 12147925125)) (node (lf 1466539) (lf 9371909869724328706120) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 7305649321597894688782) (lf 15101305037) (lf 15101305037)) (node (lf 3473695) (lf 972885277557784644) (lf 3473695) (lf 3473695))) (node (node (lf 819750800901554310) (lf 8265105194513416765456) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1026930679425286276) (lf 140754333909014) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927751) (lf 9076536757075279380502) (lf 7449927751) (lf 7449927751)) (node (lf 3391829) (lf 1153056760375722092) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9463472261) (lf 1008895936393117712) (lf 9463472261) (lf 9463472261)) (node (lf 35737416622125) (lf 8855301942174068244526) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306960629901) (lf 1130538762238869612) (lf 130306960629901) (lf 130306960629901)) (node (lf 141303419363561) (lf 8707908128071660404772) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9961448974183116652550) (lf 900825483422752832) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93696104703966975552176150) (lf 7896107283534492270646) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804250415255) (lf 891787498379329544) (lf 135804250415255) (lf 135804250415255)) (node (lf 114852565098911132447113276) (lf 129749620490288) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12416376969) (lf 8855211853688846254096) (lf 12416376969) (lf 12416376969)) (node (lf 1564735) (lf 1144026463994871884) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 140747018207246) (lf 1843297) (lf 1843297)) (node (lf 3457327) (lf 9076861041537218084932) (lf 3457327) (lf 3457327))) (node (node (lf 3288637449) (lf 783720901484331052) (lf 3288637449) (lf 3288637449)) (node (lf 1646665) (lf 1130511269750145062) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 8707745990788493377558) (lf 1908841) (lf 1908841)) (lf 3408225))) (node (node (node (lf 2617434119) (lf 819749694678155308) (lf 2617434119) (lf 2617434119)) (node (lf 7583834161) (lf 8855446057362144362542) (lf 7583834161) (lf 7583834161)) (node (lf 130856783495310) (lf 8707538817509052563464) (lf 130856783495310) (lf 130856783495310)) (node (lf 8389566517) (lf 1098969576328527910) (lf 8389566517) (lf 8389566517))) (node (node (lf 26939175837705) (lf 1144019869408149568) (lf 26939175837705) (lf 26939175837705)) (node (lf 9076653868811560468630) (lf 1080963974449463350) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794713) (lf 8707836055084459556872) (lf 794713) (lf 794713)) (node (lf 141303419248833) (lf 1108016358136594480) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 14765490324) (lf 7527082309176361648144) (lf 14765490324) (lf 14765490324)) (node (lf 17114325167) (lf 1130512367248523272) (lf 17114325167) (lf 17114325167)) (node (lf 1876163) (lf 9076861011850404134926) (lf 1876163) (lf 1876163)) (node (lf 3473723) (lf 1153055658313941062) (lf 3473723) (lf 3473723))) (node (node (lf 15772016811) (lf 8855256905078282829868) (lf 15772016811) (lf 15772016811)) (node (lf 57729259970569) (lf 138004547862576) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 8707610890496253411364) (lf 1941613) (lf 1941613)) (lf 3244399))) (node (node (node (lf 110510650499207) (lf 864786796906020910) (lf 110510650499207) (lf 110510650499207)) (node (lf 31339638579237) (lf 8855301945472603127860) (lf 31339638579237) (lf 31339638579237)) (node (lf 12396716473473078722576) (lf 747672310303211528) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 140204310323415) (lf 1071947978161913894) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1204243) (lf 1080976073842098252) (lf 1204243) (lf 1204243)) (node (lf 105565532897460) (lf 963875881695756352) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810635) (lf 738667310071709708) (lf 1810635) (lf 1810635)) (node (lf 3178761) (lf 1098979471933440056) (lf 3178761) (lf 3178761))) (node (node (lf 1351717) (lf 7896071233846752313360) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 1130531059214909452) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 9076770943156391444500) (lf 7315693637) (lf 7315693637)) (node (lf 3260743) (lf 140753998102608) (lf 3260743) (lf 3260743))) (node (node (lf 90673421238057828838834188) (lf 7896125292435443646508) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128107668906121) (lf 1130533261996294212) (lf 128107668906121) (lf 128107668906121)) (node (lf 1957999) (lf 7305739405685070168100) (lf 1957999) (lf 1957999)) (lf 3187075)))) (node (node (node (node (lf 1335435) (lf 819744752043212816) (lf 1335435) (lf 1335435)) (node (lf 91277957880799342247591950) (lf 8855247898978539700270) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 59928820162629) (lf 17181925456) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856913457) (lf 972867685371740196) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9731940485) (lf 864791194952532022) (lf 9731940485) (lf 9731940485)) (node (lf 9002839869819446395028) (lf 9371954894725486215220) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254343) (lf 8707691939896383438856) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693418338862694456) (lf 107757508788272) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 5838921751) (lf 131949717749827) (lf 5838921751) (lf 5838921751)) (node (lf 4362575925) (lf 1080973870054113352) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 8707601871202370748430) (lf 6510338135) (lf 6510338135)) (node (lf 3326245) (lf 1098986069003206724) (lf 3326245) (lf 3326245))) (node (node (lf 8486322024707295297670) (lf 8855446040869469945872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027664485213765386246) (lf 1130511269615927332) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 6912794663) (lf 828744798566744086) (lf 6912794663) (lf 6912794663)) (lf 3539285))) (node (node (node (lf 10000375941) (lf 1080943082922860560) (lf 10000375941) (lf 10000375941)) (node (lf 3288719377) (lf 7896107279136445759534) (lf 3288719377) (lf 3288719377)) (node (lf 1062970472097464460) (lf 140754334679156) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140753663541480) (lf 9003074047650059616292) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9731956871) (lf 918841539252813888) (lf 9731956871) (lf 9731956871)) (node (lf 105015777091751) (lf 9371846809433940754486) (lf 105015777091751) (lf 105015777091751)) (node (lf 8191327264458147414166) (lf 8781541966586139164680) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14093884496544365527102) (lf 17180524592) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14563844233) (lf 6715398548333900709904) (lf 14563844233) (lf 14563844233)) (node (lf 8523358271) (lf 1080981566635507798) (lf 8523358271) (lf 8523358271)) (node (lf 141302345474265) (lf 9076626824669780443150) (lf 141302345474265) (lf 141302345474265)) (node (lf 3424565) (lf 1062958370958999622) (lf 3424565) (lf 3424565))) (node (node (lf 7046733833) (lf 7379508371979579588652) (lf 7046733833) (lf 7046733833)) (node (lf 40136939708425) (lf 1130531060959739942) (lf 40136939708425) (lf 40136939708425)) (node (lf 860233) (lf 1062931982679932950) (lf 860233) (lf 860233)) (lf 3514795))) (node (node (node (lf 10134560903) (lf 918841537910636588) (lf 10134560903) (lf 10134560903)) (node (lf 1466419) (lf 1144009971320455214) (lf 1466419) (lf 1466419)) (node (lf 44535388905489) (lf 7231862342004387381256) (lf 44535388905489) (lf 44535388905489)) (node (lf 134706416615604) (lf 7305739406784581795878) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 44533509398541) (lf 963880277192015939) (lf 44533509398541) (lf 44533509398541)) (node (lf 3825655861) (lf 7896107289032050409536) (lf 3825655861) (lf 3825655861)) (node (lf 15101272279) (lf 8781695088973470040072) (lf 15101272279) (lf 15101272279)) (node (lf 1157564758318907584) (lf 140753998102576) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1288081174635397134) (lf 810727106085814288) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 4362575921) (lf 1130533257969762312) (lf 4362575921) (lf 4362575921)) (node (lf 1892547) (lf 738671705970737172) (lf 1892547) (lf 1892547)) (node (lf 3408193) (lf 1062977062656868432) (lf 3408193) (lf 3408193))) (node (node (lf 26941055131661) (lf 7527136367765052981292) (lf 26941055131661) (lf 26941055131661)) (node (lf 57730333745161) (lf 17181925424) (lf 57730333745161) (lf 57730333745161)) (node (lf 68726792233005) (lf 828752495148138532) (lf 68726792233005) (lf 68726792233005)) (lf 3375473))) (node (node (node (lf 13490069641) (lf 95668451377198) (lf 13490069641) (lf 13490069641)) (node (lf 64325255864357) (lf 7896107282434980642868) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 9002758780282980319240) (lf 14430134419) (lf 14430134419)) (node (lf 1144050111280365750) (lf 9003056034351061729318) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 14161207443) (lf 1144026468625399884) (lf 14161207443) (lf 14161207443)) (node (lf 516147) (lf 9371954901322555981888) (lf 516147) (lf 516147)) (node (lf 2056415) (lf 8707754992490189996044) (lf 2056415) (lf 2056415)) (node (lf 3326217) (lf 8707908139066776682552) (lf 3326217) (lf 3326217))) (node (node (lf 88255274414894044026257412) (lf 9371810759746200797200) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 137998239137806) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 9076897043945958047764) (lf 16443580645) (lf 16443580645)) (node (lf 3539273) (lf 9076861052532334362712) (lf 3539273) (lf 3539273))) (node (node (lf 130304812884133) (lf 9371864818334892130348) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560262138234951729288) (lf 1130538759554515012) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 140203907735783) (lf 8707691955289546227748) (lf 140203907735783) (lf 140203907735783)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p30655 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x171c2e582a50d0a38a485c8df9203a362c0028e0b0aee42ac711400587e20f9c70f80051c251a162d387048593014484e42c7858e0b2418e4007800e3882002c59b0009001e00390ad0b4e42f2003d0bd0ee2001c3428e290ed6382c70f85a506fe388c0b8819d033642d415283531bf2407415e8d8b09461c2a342c76b1c16387c3ee8dd1035e1a146fc47dd8b4a1c160b8870503391dae2d283e7214d1c2e0268ba106ea00b403986f90dee1fe43fb876b0e160e340908425091603dc67b8d61007e0094043814f06391c1616190b91bf1001e3b885a506fe388c1f583b50b96173484384b5096615642c08e271b1638a47058643009a0dd4003819b2179001e30a820d0c1238942e885950bf61f543ee87f90eb61f0c382854f000e20a405b908e8fb71de42fd87b30fb51dc670990b90ee237e285fc2950cbd1dc63b890bd9ba242ee0d58de4800b01441bb84a1000a0e8a3b8c05106ee05c42d3901d033a362c15282c31c52422c25280058ee21ddc3fb87d90dee1c3c0398005024142e60e08de4a16f15f42e350ad8afa42b285ac6911c5142ce161819ca16318e42e350afa12217b2856c5c7215718e471550a99c521a248438e26a14f16042e546858912122c3428e27052a3582852c44d01e51a162448e270afe1a12851c57f0cbd42862d3901ca13f05c40ce509d86ee166c24f83a2a137057468c5099a0061dca84bc05d1a32017c0ae8d8aa12b158c30950938bde42462b18658a06b1a5c71344c586fe0fa481a44c3898613ec262508f81823462846c58b206d422e2cd84a507450b562d7806307690b4e169831105a9422601b80eb20d9421e2bf85ca8e071fa43815085896a0ed2151c7d90e1d0a7e151830b053d420e29883a7097940060379000a10314b42a2507f8a6a1814363500b86ae402a83ec66314f20ca44de466386460c7c19089c88cbb05bc02081828beb102c22845f18cc6155432e45538bea154c2f8507b8d4a145404984310bbe07d483cc8030e631f94398507788ae113c04680c6a0eb163c0c5507386a60b32838c4ff08a13ebe11086a71f5d41be04280c6a0db0214058506b8d521b72342c6450cbd1a06340855d0d093ade75b8eb90c2e3ad2834c5171f5540361a7900ca0cf13cc27b844e8a930df428b83988a8f15242798546a0cb14647d55063902a1d6618387670eb11d2e3f8874aa0c316a4361867ea0bf181436e41d382e6074c012505d869e0da282dc0bf01e51b9637287710741416600c856ca0af167c1d0c377074100be014802f18d50e461be8390a0ab0ddc02d83a2a0a7099c18e505182e216b42b6504f8b5a01840cd504d8caa19444af504ba0521e2a824c7710fee1bda404c80910161e52823cbdb208b1a1c5ee50438d0e3072820c3dd07862d5a81fc1d1045140f6248903b90021e663f88798a07318440638450a06f0df41f99035807a0e5a819c56d0d56191c28350318b42171a817c33b06c51fbe400869f0de31bc43f7502d8a1e1aba815c37507190e761bb839ca0531fdc3b846b18d4a1ac2357c6a50d5d409e35283270d6140962d085c4a047161431a85ed1f3e17ba80bc3750ae60f3c1c64fab8a5a1502274c6a90a6619ec36544318652177c35a442b885613a42184d518a16135429d4d4f8a2a17647d54d3f9ff21c521b9c16f00761634149818886e30dcc18483708dd3011c1c946e780161ba43734d399f4a1ed2384c5b70b661c2469f8d511a7212ec16586830d2a19146a74d3f8b661a643498d3f1a7a12ec80b502186ae1b3a80fc581072140760b882c10339406e25983b482171ba4085501982e2169c0cd501785961c7a6a5c08b044a031a162c645058a1a0a69dc26f06391c263848d4b0d1e34e2384c6910d1a34ea367c6a90d9d0e562c780490729042e384810aa02b1ecc3b7471f8c8a1a0a377c6ef0e3d404e28b9011881610ea807c5b10339067e0b8819e9f3b14647ce500d83a208ba805c6a90a6a1844366500982e216cc0cf5007865e0dba3e7c7e90f9d401632286588e8b145c21d46f58dea1d12801c7f90ed540062d9819c9fff1ed43d0c80b0f411cbe3ff872e9ffb1ff43db4ffb8f42202c3fd47a78f7e1e9a7fcc6f10f491d363d387bf0e993fde28d8ff5865e05627f9c32d1fad3e7e28d8f9e8d931aa43644ff1831e088a7f7c653064e1aca7f6c5bd02f237a27f5c7df0c593fa639f87f110013f9e1438fe59012202c39d4fe383a208aa3f1c5a30b89173e2a8867e8b9b17342a885ce8fbf202440587de8de71bcc3f14fe19f4a1fea7efc32d06d13e8e17a8fa29fbb0c5c1194fdb815a05627ecc17302ea0c727ebc1d104113f561748a869f7f3efc4c3824f13e13f4e7dd83629fa30c8c19089f28e7b1ffc39e4fcf87020e0c2834fcd905e20ac0124fcb899e11f424a4fc988fa12aa7e3cfa90c613f162ed81f49f87099c7e0c1d106620c727dfc25104b624ba7dec6a505d2194c1b186b11f771ff43af4fb986663ede08a81569f6b05844a14fb382c2261a15ac26105691c863fb87209f6320541b187658dea1d923e0c6e50f82153a7d7c6bf1f5b204439bc7e50e6d1cce405873281f703ec0124fab8c5a1ad47d4c7e10ffb1ffc3fe471190161c427d3c8130e331efc38c4fa5901620227d1c32b06d13e86404880b0eb93e7e0578f9d866a05627cdc40f089d) (ReplayFast.packedGroup 6 0x1de23c3c7e50f0d1ca63f287288e0f1f94383477d8fe21df239fc7f10e7d1d563ff87548dd71ffc37547838ffe1e0a3d4c80b0f511d1e40587468e3b1f6438e478f8fd21e3a38dc7e90e35153e3e4854e8f5f1f1c2a747ad8f8a153a278c7ad09e11eae3d784f08f531ea427847578f6213c23aac7ab09e10c1e3aa83068ea71d5c18346eb8ea60c1a005c6eb00151bb6376800aa00316148494fc38ac617ba342c0550d090b561bf82d485930f241644e2982de41d2713c171209d3896354907e9c47016c82b46e986fa1ba2710c34f1fbd387e1be901e9a97019c6a5464d8d5619320ecc17303b11b1e35486c68d971aa436546cd8d521b320cdc171033506660b88198831705bc0c5418982de06220c2c16f0309061e0b78186832f05c40cb439386fa0e4a1ccc37d07310ed61bf83b484e705d413944838706120a0c1c16f03050b2e03582ca84bb14d412e40098b5e0022709c06b214113a61aa84e89c1701bc804439586fa0e52105c0250abe066a103c207061a082a6fcc4f708a937961f6837f09660b526e8c2950be1362e2798d6189ee1142631c3531f851f6e030844a8e4b1d6c39242bd857a0c72090c40b087d001609080051ba11f362d487cc800b00140d68de48243318c002812100c2112c71487db0242050c63142cb82e20b2c8074c639bf200140e18de48ff314042634121824237923fbc171058616c40cc47db8d1a387a3ebc40b089d112e0b8844a8f2f1ffc3cb47d58b620b0c38f47cd8d8619f23e1c58520091e962c983a0858305c41604771818600923b7c17105864002395c17105964002387c4a70e1b13c43d287f10f590b0616090008e17022428341218242318a382c6450b1642fa225c5b12165097630890208243071400240f981f20482002c705000a318c12e8e21027a35842d2870a800b42ec00243e38d0615542e541c980da1dc20cec44b0a0d00261bf806d09760ed2002c25d1c42169400283b71ba201bc3828171033a0b0c1cd800905b2072439587670efe42a41f14009800a09740378e210b4a1c1480e8d8b009a0edc8438e2702e206741618e290c860a940cd820d06fe0ed424e876b0b9a172c70586150c1215bc2be83751c4a388c2ca85d10bf61f543eb87f90fd21f0c38680088e0b1c1470f8df90ede40d2382ce2104ba1c3c03187048e1f1c3c3ed476f84ba00141db8e210b4a421a387c25d000a0edc71085a500de37e42e5857f1c4e43047108005076e09742d2908e8e0b37e42d28005076e1c143b740098a9e002409044fd8ff21f3222bc40b0a0d114e22984fd08ad09767098377000a388412e90971c3e0f241dd901b18c6382c6e8800700b6167c2d18137027a38a46c58d61093e03e415781210e1e1f643bb83a48e031fdc38050bd8fd21f5a84bc143212d42e60f58577084a1f72385c005076e388438585caa12f37947108c63212e169c0d58dd0a12f425c631425d84ba384a1cbc37d00860e5a84bce21000a0efc7058581212d42d636887398a5e151212ec7392036097470f501b800a38841e483bb18c6406c7055097876e172a3a8c80b0ea20c1a3b7ce29210e1dba12ecde51c42169c00283b704ba172c710813f0e16358212ecdf90382318a002c005212e0972856c3510da60dba12ec25d0009429e19882a0a137191433e425d84ba374485d8c628e1716042bf870b1c150976035825d1b15152e2a583a0873f0ddc1cf47db9ba237e40d78c6284bb019c84d40059c420014631825d01921f6c2d283ef2186421c0408e27028642f470f508fa10e423a67bc55b0bd91f6e710800518c609743ed80c9028633dc85c808099ef00146318e2104ba1f6c0a1803d21691f6e67b83f70fb637e470f90a721591f6e6fc8cf707ee42b46fc8d8b1c26387c2d38171033608343ed4cf78192020401b8cf701b6379212ec00518c63884862825ca18f05c480050c58b4a0fbc86190870ed6382c71381430912387a861cdf90b4a0fbc2e5857f1c4e423c860c6971c3d423e7138df90e0a423a85ec03d0912382a855c32d04050976710800518c6097485583f721730fd485ace0b1c3e0014631813d09163582855d0ab010200f401c81431c1635842458e1ea157050c09e807b1c3e3584246848b1c4e382c2bf8e2b86fa0e5a12ecdf904ba15bc85a83f707ea387c70585771c461a447158e290c7242aa85ac5cb0b4e1ce2855c5a30b8d429e0b885a72156067268cc50109fa12f23b7c68b1c4d097612e87399ba2429c6fc425d9c26346467b8df904ba0fdc70f86970d22389c714838d8afe40120ebc5c70ada075c2fe822e84bb406c70580310b4e05c40cd820d06ee17342e586150afa388c212838d0ede1ecc39c8de503d60d8412e508592ca42141b089729a3337e468c90ad9ba2429e0d48de49a3337e40b885a7033a34641fb8e1f214e362c855c2cb2169429e7098d1907ee387c2d38171033608346fc87db894201641bb86971c4e38ac2bf85c70c2a18e431b8e231c4a165c2e887db074534662d38171033a00dc6fc80810b9603ac2bf8d191c4e05746c582cb211f1a2c7145085869a0b341858368a037169c003c3f5214d001600380049743102c22a47dd8ba217823b8c5a506fe0fac842470b891e389a382c37f0b460fac80d46858b2e0e82003c0e11bc900167108007217a15bc0b885a7033a)) (q (ReplayFast.packedGroup 6 0x1e3c86a80d10e07001438185390009439634c8dca9b0f05746c34d8f80720fa470b868d0d26363c70d50e19c46412c23850d38b4642da867c355063942663c784789b33364c6cc87d51b2935866b08ddca12f191c3e6508587e638226c7ce191c3a35863ea84529a17412c2394cf38062425a3eac6450f991c0e2de84768b930c2416b42d58b46172a01cc5c90faa04fc0a182d51a16344c01c80751a220d843818cf31a3a169c843819b213e0a7c6918353050229bc68ac32f06d133ce68981c31a211c0e6898d110352343a01cc7d505aa00e42e48703006e433c0a18d131a1a001468782a71a221fa484242d58faa050c16a8703006e00e46c78d1500ea33cc6b04d15a19e05740a18d149b1f050c0ae8d851b1e408e0e18d82a01f050c84c4fc582ca25cc588c32f02ad1f5616a87d51a2e00e46868d1b0942172458847d58faa0b542e480391f8a01d48078cf38b4e066c6798452a01f00e42e482d51f8a03243ea800521ba05746c68d810a72408a6b0c15d1a2b36146c081a91b051f5638180371ac2434c68e8d1b201e3454244868d0d32348c69287d51a25437e6c6849f1b2d43760ae8d88a1a7358401c85c905aa018400284530fb216b40cd860902ba36346c78d830a7218a458c4d618e0600dc6b0813d21a6342c68e8d1b0916403c68a50d385aa172401c80050fb243840ae90d2a15342a471650d39b1e06b46c14d6185aa172401c80050fb235827e2c0050fb2034486f42d58072018c16a87e50fe23f140a1909921a543161348102a127289c08f8a3e9f8b00e47e280630fca0b540ae9092a15306b46f350939b1a363c3468d969f8b42a468d4cf38c1217322e4c0050b9200e47e2814319e6424c2298d8b09ca173429686370a8933ce03187e50fe233cc86250cf80c20202850c5a3213517262e490a10e0600dc1c985f50a5a1392861c26d020517268508703006e001486b85c8a1431c0c01b90a09fdf3fbc6fe8dcb035a377a381c0390e0604fc0a190c3219d434628d8154a187018c3f287f12132344c68e81b11a1d42662a590d503624342679d0c319e60f3c86a4cf39c1e06c46fa4703a1ba00e40028fc50e0633cc68a8d0d1a3642a468b80590942426468e80051f8a43aa84cc0310b26425c84c83a2a153018c3f290e91a391c0e002870321ba3f148734703800a1c0c85490dd1f8a4392859c78f0ed942a600290dd1f8a00e403182d50fe243240029009216604f416990a902ba36346cb8d810a720aa455c50b382ba36346ae848b1b0d3f167e280630fca42cc70683cf1c5943ae68d80391a1a436468b84a11623001429c87d91621403e349900ea1d30b543468d24a1cf001438190d921cb00e43ec80f121bd438e0ae8d8ca1bf26140ae85391b19437686090dc9ac343846b08d851bee437c6fd50e19b02373c86f8dd29ac335840d88d8f1c2e437e29c84a11621437601e8d8b1c560e4c86dc5870241430601e90a180c64302847d08f2141436603187e4a1af160471550d582ba363a869cd251a3a1a3c68950d182ba36022a5c15d1b09020e2a5902a8073017c04187e5007142e66e78df70352378a82bd0571bed020e85c8039810600dc01c90cf9b16055285cc05f21921fc40028083007a00dc867813900f6433480487032171433e02f90b321261fc4866c137027235866b08dfaa127424c70b83cf1c1142ce1ec83cd1c1d020e041805f000a42cc3f280810272032409b87d91bf637dc29c83c11622127c70282cb2046372a865c41108a942ee85d8e22a19316ac1da50b3827242ca862cd1d079e3452861cdd5079e3732860c3b50aa238aa859c08300be001485985c90102032409b8d131bf637f46fb8ddf00aa14e485fc5930c520e8485dd04b08ed42e629c8984a167020c0048137215337ec850ce050d1a37f284bc421202d424e1e183b91c1d423e34886991c75422e31486271c6d41fe27d850108a141ee1a982cea0eb406c2e6501da03a379a82bcde30386385a81ac0950049406e36b8370a01f38ac2c58d228fff14640aa470381a2037467945c98ffe38541e18e2c8107017c002808102720324078900f02e20b2c3f884530fb216b40cd909f041a1824091901b1f8a40d468d8e151bce38cc02a859b07421dd438180b7010600942ab85c9038638b281ac5391622239c58c8025012e27bc1268de3203b127c6f8501b86fa009404c8392a01f001480784530fb2406c80e82d90a723fbc81a8dc906c22b841b8904f8c6e173281ac1a91bc6408e71187750f1e11dc80fc6150b99406e80d901d9ba606a46f3501b8782378c0d48dcea01f1f947f7cfef0362070c6e450099f5614b46fc4fef9bd206a46ea4fdb8b5a066a7e2cfc51c2a0ee47064fc5879a0f047044d619ba606c47164d4f8d1e37c2405c52d0be91ffe1ec83c11c2d1fc62d983b48fd303440738d108fcb16941da47d99f5614b46b047c98d4a353a3e3c32920f51f162e990228f7f0ca47e247bd8c3642e23d9c377211510c635284308f63146c7ed46b78d4a1ada0bfc16b02fd06460b6819087470ddc1d146bb8d4e1aea360c6a70d811af635386bc8ecf1a947f746b38d4a1aca1d2c37707491ad635286b48d7f1a9c35f474f8ece1d3a3abc7bf0ead1e763df87bc8f131efc3ce475b8f7e1e22376c75b0dd91bfe3ad86fe80171ecc00547798f66) (ReplayFast.packedGroup 6 0x18ec1ec89f080a73b4c0298d179a2e3712029cd570ee600f402f80c91efe014c7b685391b1a363c86b8f8a9b1f06e47694d8d9da60edc1f483f51eaa42fc7c54d8782363dfc7aa84c309420f044f64d818b0213123b9c7731b8a3dfc79b8ed302ee017c7b683cd02ba355c0758d07040e10f40f3842100fe27aa3b9cd171da5017e3b9805f1da630dc68b8e41007604dc78181c30352360268bc1b9034206d47c58e831c263c0a689c1b91f151cae3958f7e8ee71dcc68b8dc48ee7344c68380371efe3b4c02e80810ee63a0c0d48f0303421cac7208f8b06e60fd47c984891e6d1dce02e8d131a0e00dc04080851efe05c43b98f5506fe0fa42d990c7004a3cdc0cd835304da0b4409e848b1af51dce02e84a31f22344c683803701020edc0428dc51efe30dc02c84a10b2e0e8c3b990030e563e2c1fa8d630b4e3cdc720819b0af600d48158225082602c468ec3350409344e7bf8d1d1aae361c02e80911da6020401e803b1e6e390410381e71a26036c4974d879a3a355c02e80911da6361c6c68f5507d20fbc79b8f8b1eda10f43148421132218ec0d684a31d0536367bf8dc51b0e0e6c25084c31b1a1cac7c54d8d81220fd479b8f6d087a10844c6472b9da6070c0dc872a9b0f036c7694d819f163a0c6b1c5a70b06358684f819b0312318c0c34d5d8b1e06226a7c32d06d20c4c1044d25807a0e4a691c03b030534760ae8dc49a3714c45d04d1782ba355a689c3cd1ed9343608a83330fd3146c0ab47d981d641ba395ce411e060dcc221c6931f2510f621e84f708851c0e808840b09e6113a251c2271fb5075e2408649020500e601c87e9000900e601c81d709461c0c68d83f7028634746898d2308a51c0e0eb87031a1a00e403f84a31a2e0014264853909421f62384c2f306d11c0e0eb803900fe128c68b8703000a04e41658d1b0e563492251c70300c216cc01c819b00fe075c1f78d1d07da346c00287091a1a35743048d110c52266425181c31a9e34926aec0051a3614e480489970946349434c8d4f8896344a384c1370e1134860188421010711cc3c6878b200640a40414d0b8c5218746f647c584ce0a622a5c5b1033513ee117831703aa0094081839f89f6140422a41d78e06152c3ed81d700aa001401c83b70f8a0fdc7098d5d1a161dd41d0839f0cda437c2508e329a17384c068878f1ac2342a3e2c54b0286152c3e28d0b82ba04dc6c647c5800a0344381854b0fb6075c02a839b00720edc29c8d211c76127c03f87d88a97075c38180390f8a0fdc68586650596358c2fb90e30a961a5c0ae8d989a1700e41db870303ae1f141fb83f50b4e001406880551b0e40746a78e0d1c66379c717859b083e189c68583a09a9f407429c8d4f1c0a377c6fa8dff213a107c31390990ee9353e34b86911c8a39242bf86370b8d1f163818d811a9e37f46f487c51c760b2c86a47c580720fcc707800501a2075c02a83b70b361a2c1d08e391c7a1dd43c78d870f8a422c71b841f08e5361e6b181d69a9f00e438181d71b020fcc00280d100aa0e6c1db859307421dd43c78d871a9e18a40e184731c0a37d4703841f0d0e37fc70187c508a5361e165815d2046152a6a7cd4f1bbd36066c08dfb1c5a1a3c71982cb21c5360684782cb21aa1a642a54d21a17e34826b1c39b08a51cae24f85390fb1075e01c8d6303ae42146c083850b6e1cac1fc81430b6e415a6c2c08703b11cae381803907da070c6fd82c121c5075e3818d851ac6001429c872b1c2e169c030909f03360d4c0b88d8f1b0e1a5c3488e191c3a386c2bf90a10c8a171c36981d70da2232a6c7c3611b0f37dc70990dc8e571c0c01c83ef0e560b0486a472ba11e1cac86a4d858e0616dc6c290eb0d1a1f6c70d4d858e0616dc34c868d02ba361416087db1b2d3616847872b1b0936066c08e1707ee38526c0c3ed07de38b26b1c0391ac6378c1f68de69ac700e43818de307de37a4690c6990d1a377c3ed8df09a3f10543d44d0f8d32377a381c0050fd21c0c68780391a3e346c68883f71ac5347e0028039076e1c0c6878d111b02345c68f85392175347e31486270c42347468f901d1a41360668883ef1ac706b468e4d619ac214e423b4d618c4e18846b0815d203a36426b0c15d1b2535760ae8d828e0700e403f800501a2358c38183f707de374c6e785390fb2128424f8d811bb604dc6e586971ac23762381cd63000a034401c83b71baa357402a859307421dd43c78703219a403a6aecd630072373c87483ed07d243946e681371ab9358e00280d100720edc7008143026e04f46c783ef07ea43748718e230eea1e3c6b18d86a03b16842be86330b8d363e700813700720edc6c790e7201d363e70081432152380409b8d5d1b1e383c0d68de09c030014068803900fe0edc7f783f707de0fd485c8e2321da1dd43c78e010a72379c0d48dfa9c03001487087d908ee107c30a901d035218846ff8e010afa40c280ed01d21a637aa876cde1035237d2693c51b1621348e34786951a4a348c3ea8d269ac7001426b90e108ee107c30a8453091640c42be8d628fb31f644cb4d999b32365a872cdd521ca374a875ce170d3237da80bc41f202d403e80790e2a16742cc23950e99b9e0fb46e95085a1d20fb484250e99c2a0fa47064d5da1aa1a642458d5d027a152a6aec15d1ab9439e0028e230eea))) (q (q (ReplayFast.packedGroup 6 0x43f43fd8fa50d7e1af47bf85f70cca19a445188a112ca2adc71980a50a6213d427b8d4f0c9a113c2f485e5075e15b287ec65121fa437454050fd8a1e40b43b385d712aa02946a750f9865a0da41a6910121f243f44c4510192ca43f608a90fca1f314a47bf866b101a203c3fe86f121f143fe0c782b2a1fb02940a950f98ca2144c35785d71a9e43ec26b90f8a1f702944c250f78a520d2c19681631f3e2c242888b1b0ca243dc710836914820d3405a8ab91efe19ac406880f10261ff4378871921ba057c540811b022a052426490f985ca1a7a87bc2f305ea2ae484c8a80a1df04140ab50eb84c219ac0c782b30e96203c7bf50e98a56137c2a150b98b7a203c378866b0caa1a72854c4f51f553f6e2de824105ca3a52648c4df1f550886294834b065a3e7c70c851902ae044c08680a50136045487786d70be2088471082d905e617346488fdb13122a1432a8259212716f47644fdb8ca23f6c406880f0ffa1bc4875832714c219ac2de869c9fb70d3c0e886bf1efe17dc45188a1201a08ac207c0670049088687786d70a320cb40ab81151c3202947cf8529081e0bcc1108c9195763f6c64842218a520d2c7f890a90bf208827f8ca45142e289c75ccfdb21b90886294834b0d7e203440887fd0e6e08845228abd048e02d47f842218ca243ac17d8327142e091c05a82209b4717e47f5440f865a0da41a690ef0a32055c08a85f10dae38640528f9f0a520d2c20785f70d7e20343fe8c912152368c5428a7d0ca2144c2ec86ae9b47195486e8a45157a091c16f8e9699232c2c5418b1f0a221d9a207c32d06d20d34877851902ae04542f886d71c32026c0528f9f081e031c02e80650296137c85c8c9115062c4c55d8b1f0cae047c6d24c918a520d2c8548c910bf228f484984651b45324675c80e3192142e62f886d70a520d2c85c90e9215326048548942a1d3038412380e72126314a85cc98715062aec58f80e10cae0b7c650440f8a5a14641968369062a3f3c1898157022a386404d810d0226103c8748205031217c436b8e19014a3e7c2c190b8a1d30cb428c8157022a17c436b8e19014a3e7c2f6857d217343a485c89871506290c7168b1f016a195c69e50e9a1d2261c11f8a42a1d317c4878824121d143d626f8df5876204a4261440f8ac6159c20780251bea11641d88482a1e7120c6fa50ef8a320cb40ab8371028214b42a150b98be214a41a590f121d243bc2fc90b8a1e317c454282eb0caa16f478050ef8a520d2c87480b50bf21afc40688110ffa1cdc11082fb20ad43b623287c8a1d7144c35950e9942e16f432982eb1e01439e28c909ca1cb20143ce853aa1c73dfc328880d0ffa40b2870c1b90d45437e2f580a9041143762898766a1b3146471950d59002434e37890cd8b7a1a8a85fc0a51c3142a62fc90a8a17717647f5cfeb0d7d42e64c090a98d7e262440685150bb21ff432886aea1431e0c216509d8dae420284ccfdb0ecd423e40687fd0ecd422e1508317040942161a886d506dd415e28990498ca21aca811cfe10d65403e34f90098de2203a7edcfe11efd3e5e3cc84909f270d3c1b74f918a322c427c5c6710d793dfe1a28f6d8cd61af27aac2610ea13cde37888009e071e9c4094ed38eb62012741c58d030939264008e418de21a8a71dc6511ef938ce05281589c5b0bac5414e1d808a060a70dc5830309386628c8ff49c2b06140c18551001a066a706c51902b138161a682f306d938062c18dfb8076061a6fbc3ef21b137d60a8850681f7019407d4d8f8f521e5424c44a380ce128a6c6c58f0092061a675c041030d1cae2c6818680a701146c740279b1a3e2c395805319d63b4c0138df5036e39026fac5832061376e0c38dcf8336318c84f4dcd8f46129a6e2c043072536662c780490731365e1a68fa28e573b4c013872b1f1618dc7cb472b80a607146754297808a0a5c3954d93852606226c8c58f009238aa258c4b1095e141a0cec4470339363e2c18d57852206222bdc57b2055341e13382d0986f16041f885ca8d0b0a9417b40279f22014c67586851b1a3e2c6ab80271a0e010461b40d78b06172a013cd8d1f16009c0298ceb1da606ac0e081b701ae3a0c7818e411c2601246e28f37009a01cc37d878f1eda014c67580d70c4210842394d579aae3d540298ceb0ed63cdc1e88f6c9b1b014c67581c51da535ee2d9819a81b3165c028802901b2361c1d04d5780a633ac1e28f6c8d0b014c6758685186f39040db8ed28d0b014c6758c371e061a1474181ab1da530de0298ceb03823b4a342cf911da63db40298ceb186e03940e28f8b0b06358c0c4804b00de019c1488f551aae35ec1e2802b0d0a361e824807280a7014c6c381431e05361e7698d87036a39026c3cd871da630dc68981a91d05361e7c581c31da5345e3cc84f08e5716340c4444384ce0d4c16841e789e6130202fc1250205014e0f38c3700a639046898e830076160c0c4805f1da6345c6ab80eb0e56110c19880531c820a440a94d17986e014c7208d131d063b4c0ae81a91b8a04dc7814d13807601846b147738b06061a221c0531c8200ec7bf81870b0616342218f8a8e5706a478141e78e563e2a029ced30ee6014c1fa8d1280a73dfc02f80531eda1dcc0758177040e3b4c68381e71b1a361c68b4d8d807a0fa422690d71da63db47c886211f16) (ReplayFast.packedGroup 6 0x456621684ed0a75455e126817922ab07c48a9c30305094546197914f820a054a8a6c26105be0a128a5c46521f14526285914789ae14ea8a2c0a71fed450e0bc873103f13db62908f6ca283135c24a513f839e08ec0fa513d82f20a1289dc5df0a2a1ada89cc515086144de205843883bb0c0c0ee8284a26318240608454a25f133c328869ea25711f426784aa9fe30d8c3ae8fa51fe1449637a87f4a2371e6424a46e788221b9a2f4c5f11f0917962f485e50ad9445603d80f4a2270cfc850c5251fe136be19f86bc8e130d3438446a18fd61a82316cfeb0c5a13b485087e09a7b16f431847c984c20b7c88346858bf21f22110c5211efd012e110868500960cd47cf8add1a7a2b8489581630a4625cc88d80a51b5e054a87dc335014a054c086811300ea074c8494daf94de2b9432b83270a2217c426b86b3100220143cc879d093614ec2108d03027e03d269ecf9f066a22e445a85192252055c082811514de2b9432b90fb15be137c094814b00ba17c41758daf02ba34f287dcadd08fa195c28884cf092a1e6440090dca0e711f47dac4cf0cd2125440486bc99b3181431e40a18a2e150204bc0a1012d238e173825706c520b625182d290530bb41b146ed8bf21afa04bc09700491b9e05d808e8b73151c2a0852f0db510fe3d4879904cb105424842638cca444a0bec43f087605ee2c38e2a80970584110833511c6436428c815722620454025896504c23362025c16104421a1447190d922620cd428c8157022a19547cf89810a2220ac417912500960c7c082882d10520cf466c825f060a09941318fb50992137c09f89830a4e11f417484950f2a1e7c3d486f50812101c145817b02fa1b9c37686f90a9e01cc2c885b91942421c64e4fb5824e2604288831f0296018483982e71f6a08f44c490bf9fa61aca66cc65505ce44bc4c448e3866a05840b2833d142e43ec4c2815902a6142458d8105022a044c0868a810cae0b9c19186b3100e1d94400873f11c6441c145836304c205dc55c90bf047a2902342c2d919b244540b281610d0a43ec19a815902a6142458d8105022a2a0489ac2610cae441a899c5291efd44c619a90d90a32055c08a89548d0b1a1419885191f6d3eee1b18fbb0d691a1666c82210d0944be4aa83351f3e14640ab8981020a1444883512d9da6109a88ac221222a1944572512b86622b8408a816302a602944b951298a324492893c6d10a8d44967ce8157007e026c0868024a237041419a815702a614640528ae102c625ca88ac22119b20b6488d8f9f15ba144488a8ae102c625cc052815315ca041408a8a6f22470984883c327220d416e03a905aa2431d2c38a511f8332382c3068452a23b16b40cc511b854a0cc417b51198a32055a88bc60706ae08ac033822e9f9b19ac35e90090d3933661108fcd19b225cc0b18ae1222b0cd428c815702823eaa7e6ccd905b20cf40b28161130a259419a85191f3a02ac04d82f102ae2554082810d027a0c7c32a8fcd131217c486e8801100e1cfc3b2828b06c606840db823d18fe064c7da50d9866a436266cc33519b1444e09584c099b3088486c8cd8a2231824115510b834a394a85fc1d106a6080c04b8025032602f41144ff18cd21af266cc33519b242fc0b28ff1154d42fe55c8ff185e2424a66cc0c903a2336455c8ae121f62904178833d1f3e054c5408b090be22c6c374823d063e194467d8ea5084a3ef266cca1702ca2a9c17880a514de054c32a84d70be2044c0868141027a3b0466c81d301da06ac0338e7a942f22e40b288e684430cb47f8822106a2421485683691f460b6417985cd142e2aec5308abd0ca6424c2de85f103a23b241208a26942f442c50b9093814a42fa50bc5cd039a07448498a83150a285c12085bd0ca217c47645093868617341309111148a17c432a8b1f0482424a888c6a50a1e0c9c3a8910f8ff61d9a885c34316322a0458d832704c21a9488581cd03a21bac52087350e92063c120910d8562057410d510b819243ec85fc1531fb708241018113220908867f88221221642fc58e4abf957e406c59090751fb5442e591832d0a1e02940a98105022a2a1c19386570d66200439f910b06d20c4c1a68203157e05dc1308288a2170b64179828704c22afa884c203220b16240c44ff184423fc4196908504423fc4882832d0a32055c0828115065a381455f8a8704c22c8c32b83270a260b7c883c2870e7e200435951058daa1b5c590898b16463e7c58791038ca2144c23285d922031abc40186f321f316f412c86309fe33e7c7f8835121761b4c7d191011632261412c90f8a20317342f88163130e26244c085bd0ca211847b150fd9ffa40b287ccb19130a2c6c58485bd0ca2144c23285d921ef3f1c35750bb865a0dba7f8cb1d02c6262a75cc11505392ade23290ba8c9b0cb47c9422184420cb487b864d1c0a0dbc1b88313069e0bd416c852906962adc55e8a8521d6291255bc2d9156e2ae44b28a610a1e029419386530ece054c1018801020a05dc39f828a956f14a433585f10ca23fc47cc87f71147063c746464d844243dc110832d0c9a0bcc17a8529114625944c48eb912a9228e0528153027a03d2326c52906961ae419686d906d20d3487c864d16362af4542866b05be1af440786f109ae228632a869e8c9b43e4294834b065a0da41a683110be2)) (q (ReplayFast.packedGroup 6 0x3e8435e49838a320cf4025898313e242d464889f513da14a44d6c66922e61af24c1c33d0f2209241b14791a19a1d7a331c2570c2a198c28c87910b7a2a141b187610de216e426489438caa1a8a3c8c51904ae185433183630ec21bc43c889bf0b7a194c35184c90b711e46331875384a2176c1b1875f0ffa1cae32886b08d83029c0aa42ad8bb63ef20e6c32f00961e44156851902ae1cac17982d9022a04148ba909d13e22c845418abb0d4e0d2c29483250caa461433582610e761cfc1838fa50e8e07340e786c10566290c2fb818d069e08aa395c51902ae0454089818321ce27c47168a830caa05e42f88e02855b0cbc4c18709135a0ab41b8836f05b20bd419b834f0e562c7455c8a41150214a4875472b93e6250a156c709150e0d3c1b28fe506220ab4172816312ca2af451391450652143c17581cf046a2ad44a184310bbe045440182990e6205dc0f842ad8e122a1c1a783651fca058c19b831113e6250c1568965022a3ae40a98299013e1caa156c709221a29145918a470652073c11a818f1f8a1d4c72582ad032e01ac6cf4a458cd63db440687fd1f8a42e45224fe5963a2ae4520866b05ca3f1611a818f1d32392c0ccc5b103312a1e38483691f460b644a1832513e62c6c58e8ab90ca614a41308179050a3f947bf49f382c60c9432a89f312ca2af48a2850f02f22ad435985df1002200c39f873122d92986048815293e71954192834304c244f439d873f1f4a20047b68b23139f143c3b349ad8e120d4485683691f462c6455d8b1f05b22a0c194850f22c5260e4f889ef065e135c856870913ea273c1a582e51eda19ac40786f10d3e19444f9494395022a1c5428a610a460ca42878f7f0ca2408a3e3c1cf04721f1a417c10d0f6311fc081479180961e444d687b1105e058c58d482f8f622622415c325049a46523d8c7b102c627bc2ed832920ae194440088030e7e1cc437990f9065e1194584851b02ae04548ab8a808f630cbc4c2892f105620bc28785db0652135c82b86511002200c40287990e621e748a389810f62146c7fb8fc501220274082810d227e009424a8943018a11f44c190f18a620ec42fa49ada2ea26b27f3d171204d26b60258791135a3f9c197851902ae04545438105064a2c8c32b918b20ad3f9e0258791135a0d2c2948fe721e20cbc28c8157022a041419485db0ca21ac43fd88011f4a1cfc35e86691f56137c8c28a7ea1e30bcc30a832f0a32055c08a85cd21e13f9e0258791135a3f9c4b28253065e146470c8157012204545308abd064a176c28986b52287450c401519582f207e27f3cfe700961e444d683290a523dfc8b9c80d219b1ff482b4fe78a32012c3c889ad0a520d2c1978157020a0454542832504c219ac16f86551fce1af24d6c32f0a32055c0898115137e45d44d689f49f4f14a41a586711f4d26b6294834b13e643743fd8fa51efe1af44e786650cd20bcc4f684df21ea04ac040814a8f23012c8668791135a45d44fa49eb86560bd41b649ad93e645cc4d685f9231e204437985bd048218ac2ec914513d545ce294834b13e646044df86530c2a17342de82eb1f9a273c17985f11e012afe03381968f2343348af832f219a1b5455f880d0ffa1e4459190b98652415a3c8c8110de620343fe853701920d6c85c85db06521ad40b485150e3a1e442de824d08e218c285cc7090696204439b8abd2172291411d81cf0bf2063c10e50b98e122af48c0905d150a0b6485c4abfa19a1b541978abf16460d2c29486bd0cd61c2455e4abfa19a1b542ed8abf05ea0bcc1b29173231e46542fb80c10462465e8638452a2e718542e69173150e06147f64abfa19a1b54197905d157d446e88d8800957f1c248ca8abf148d4656294918f1efe17e451351938bf2463a8c8c12b05a1463e1a585290d7d45fe2978542a2f314b45d050cd865e43328b8c80110061cfc398915785d6455a866d17113de45144f5851109ae11848a387bb0f721bcc37890cd20ba26b42de824122fe18c2866c2d905ea26fc32a90cca2e345c42ee85db228a2c328b8d171231e45e482e9145147a142c1a3905d228a28f40e7823b0c2a154c58686a506521ad432885cd0ff6200c2de87510e623e2412f81f10be205dc08a8298a31f45c417982f505b245145848a7d156a195426b83250b7a05e41308285231b449435151878e7e0a128b8d18722e202448c68b1b150a1444230914723021eec52286f3047634f28c6c3290a2a10c440188050e621e7489f91471482460454051478a4611848a3517182a6056408a8509150a2a0419490570a4611848b8518b9002462639f9184a30f09d42f884130caa18542a9824d1da14616192817905d60a2a047c411011d460e08a8152a3030d3c7d1517f8bb227ca84ac55d212945f628a86b49fdb09347f6517b8d4e19ac13090630d7945e68a28b08a2ef191c24151758a321ce28b9c6150b9a09342de8ec4a2e320143ce9146a2df1a7c80486bc9f4f047c3608fa702bd1ce636a8738a2db0a2c14281050606054c04881f6a29f02448a7472d8ea21cb40f8516b80d6065a8b4cdf31daa06162c48184a21b1a9c3528b228ea70d0c18387530e961cdc8865167831e086a8b2c5172101458e13081790ca61d9c8b0cfe90509457e28c9080a2bb145c85a515b8bb60ca432986b11002200c39f873122ad) (ReplayFast.packedGroup 6 0x112a8cac067213d464601f80b0a31705640ab803f20d9460e135831ca2fb15542a8868295c70e0457151718c8e15b28b6c061032d022e04581d8a2c7096c1278a08a2b70a3418e46758cea15b28a1c5df2285455e19a80af0411455639886629f8f17642328fc722a717648be51479b1a061c01d8402a287024c0fa51418666055a301c53108a917f62fe86030ad93f361a28fcca1f73f2487d4d218772348289fc50b2281077619281dca1c7148487146ed86921bb2866c40b219934a628f8d289483090c5204ff186aa3fc289ec2eb22b53ae61998eb881b30f1406c510d8a5244327c5c3451f1544ee28b81208af700d42bd512b865244ea719c3351c653ef61918fbca04f3f4c81347f180de1fc2714c0491c5144a68a981eea21b0d2c35e4f8b8a4a3e2a87cc52f06aa1b2a86dc5af09720ed2866d0db087542be19a9128a0b309a42074fc9814a2a1a698c6e3201534ae122902e9a53132c7e4440f845608bc042840e988f0c8c82b42b985721152622c51b02b10ae68378069089d0ade15c82ff056d07fe2c481ff030d310e6218c45038a06cc6944c459a6206ac6954c43988631140d68c46a04b16148574573a00615ca804c065025d400605485ec9fd30f3c0174fe7803641627f2c639200110d62c38043086a0e622b9c57320553efe0208fbe9fab15f48584fd18b7e00ba7e2c58707213efe2c48201030d3ed606a80729b2716346c94fb387ae00ba6cac3bf005d361e05984509af70f140174cf987ba00ba584c06f1af52b9e8598cf295c70dfc2274a7f8afa18cc8124a2f945e2904496823b12f5290611b8245126d28be493894b04a2250241ac4cb1069285e2b185f293bb0e9c01747b39b0e1eca3fcc18104051de631c85ec8e470ee401746e58ab617ca1d2c7230ef20e922f3c3db005d178e3e890152055170625982d0841705c410544fb876e1b92242c5e30bce15b223cc1d5045d0eae1be838108710bee2ae85510cbd07e62e083ab07f107ce0fc82fb03e50d760598458855b14c43fc845884633c6466483bf1e7907361dc83d11931012e05f83b108a500be0e6804b06ba08c40b28161130a00bc4f7833d055a17c432783210666045454381570122029c27984f716122c6c2ef913b10061cc4331913114810ab632789ef06422c6412882ad0122029c58485dd08f22a041998115163644ec40188070e621d940fc836302ee0b6414c826705c62ae223cc9ef16322c243278b1b0bba0944190914322750ab654385f0805f08c40b28161130a27bc19e802f08f213ec58c8b1b0642094419e82ac88f32c6c4f78b19014e2c242ee809104a20c8428a86b51006201c398876503f20d8c0bb82d908f205e45404479822a0a7a017c16513de0c840b08985005e02440538b09090a2c6c2ef913b10061cc43318a4108f21e4e27984f7226111e60b28161130a2c6c0538b0908f205940b089850122029c58484851636177c190913b10061cc43318a4106120c3453f4663864208dc331447988f2055a242c1650ca22c6a017c9ef005e121458444fb950e2a02242cb1b0bbe0c84124847902a60ccc540865705ce05e489d880110061cfc398915488f30c8408281151502195c173817922763fa4145402f963618544f784130a360554089811503062a0417381790cae380c67c8005026604f423c8d9518d600bc3c9804d0dfe01ca118c9dd15c2058c4b9848504622b7428d80a702aa0414089811515ca29bc2878fb3030605e40028539142e1d9c27d8801070a1e6424d4a178a1e462c35b48b582f6404227dc5d7087908c64ee84850462177c572448586522b92118c23115c910c629883b108b1105629986ca84632b84286816312e6148c4ee8a170d4a10541188ae308c212142184231916a28bc060860901e203cc2298095013e01d4012810d045a1fc4863812506a613ea116c231062608b2242c7fb10061ea43c38427090a27d2517cae7145d3ece08a8fb295cf143457384309f67195c5374ae790061cc40e7823503ea07c4048817914de2a1e199918294ff0304304822e882b13bc570850d13ba105421888010f32194426b8490882b2b8429189dd082a135c4fac50d21ca10c2331c1cf03e90d760e6804b06ba198a4f6c2eb1ded26b6293834b08fa144432a8fb48cc727745228a6f064a198c5738ae50a520d2c28c8c91135a2b7a331c9dd0cc62b924c1c6d10ea7181c5434663948a29bc32983250a3242d457185db1fcd0d760258a450a320cf40b089ed06ba2554497898b063e42d44c48fbf055a3eca1aec04b13da198c59189f506420d7419e87528cc7012c4f6835d0a3242d4331435d8a323244522835d1faa14bc85a8541099217c417489bf150629fc54285db0a4e1a94328851308fa415c3fd88010f521e6420284911f8a3f942a984151ed5198e0258fd1067a29140e6866313062c7a7f8c67b23213f961748a7c9f8b1464053817d0ffd3db626f90649c5b04a40a549ed93da4192590c583031527b6025833d0a522c8426484df114219a44f684df063e0ba419e8b150ea71d4c4c148a18d7a4024450417d822605f2590ca45137e0c8428c8fab148a137c53f86690d7a20343fe90571509228617488a0956b19a48954a8786ae1b32523c6070cca4082522c5191f71290e267847d092a1e7c37a9184944f14a47f849f386c6)))) (q (q (q (ReplayFast.packedGroup 6 0x46ae32b8105220d2ade0b08a3515d646ac93d85f9156d45a631691690e7548469469138a2d305847e651638a36044c94d4fcda2c6278c2ed8fcd0aa63b527e6d16313c6176c6868a7502f245a27d8cfb11f151cee316868582c22bea316cfcd065a19341b882d90c5a29641a485291c0a0bd456990eb153918b61b88fcd0c9a1cec1798f9f05ea484434283270c5a486450e46858d0a48649528a4aa43317e40c792188c5b299c5148ac3150e14542ec80910c59486605a918f1f5a087a342ca290d0a2b0a55bc529156d3f3639d837105b20bcc17a921915a62a7429485bd0caa3f3290cd255138a14a490c5255a27a4954533525fa51a437290cc65324bd1cee39d832d0c9a381490c8a9b25530bd41b852198a52295c56882dd069243aa39dcb4514120cbc7028ad10e762a6c17a8115150e27ac675c31119d51cee19481790cae0b74130828524321cea953c327254b16f47e352a3831e28d2950c1b31cb54a7e0bc8a08a53b086472d4fbd8bb63ef294dc0ad02a94a6619190ec8d770c9c35d50338b5e40ca94bc47d070e1242928c34306962b528abc1cf064a1baa35bc5eb22ad09ee19386b683e31cbc375827b03e1469e8d38b2f141617745a251a7a4a217648d35251a4a2282294ac06720dd4a4e2c485ec8033007c00c80c6a52319bc267869ea47b0c0c12f923d04353d561a08f54a51f192c23f8272a51b3f84899528b84c20a12944c4f31bf1120624081028d77098435d528785b62b4a8d5d1ab048e2bea942c26d05a11aee353866b0d75461e7d290a0860f461c1835283901a42828ebc35523ad4a062d2856ca4ff0c2c168527d88fa124a93dc33b06922bfa93cc64505f619fa13bc30304ee07ba93bc589044549d60e88fd724e70814938c04124df160c0c442238076062210fc2230602087a936cfe1214146562d39194a4d7074490486111fc549a60cc911d0d9d35768479132809301246ae5267a4ce299c1738aaca4cf0b741708a748d0b1194342520ba4ca482c56a52658cd619bc59e52638cd6403a0fac32103e9498600a800d0161497e50489d50b7a3f3292ec33324ad496e924803b053149668e6869aa4af04546758a86a4ab14a4909c5bd0ca23f32769c5df08be0e1c215c42b1da644e225cc611097108ce9098232974318245d0525380c60202928c5df165907960f286b0a49f160c2bf829ea2c7458c4f1825315f5465e8cb822c8ab7158c2ad86828feb1b7c74d474f8e9e1fd2926c5b10d05492e0b981710455490e3b89242a2430ca412985db0f7e41e435842b1a2420ac2924c2992466061a923c57d0b8e156c2f752458bee463a921c22d08f2064c01251838d56460a114c229045d48c629a9231057213dc2089190a4833c0c253523f88fe141a91ec18d059948ee47888f5004948e67e7851b11e933ae9198ceb053148de0828385093548d63fd9056a4670a642c6829ca46314d4302840b057148be3c18797085248b62778490a33b0ca40fa90790d6d1d1e8ce8747146948ae5a49143166146de8a191b6a45302447fb4747848608e44f146bb86823e943a386bb0ea1487e1a8921ea44f073c0f7522586a21b4c4f552238d4e1a945a4457b883e15ea318c5bb0c61450e194912b20f2450a255c66f08fa133c08f84aa86d70d44369836a9a5f063c6975221837a394a62ccc7118b206f463d521f8da646ea8fcc5a123f118b62328247069217e4316521d84aa096457d5213a18e1162885d2131bd2442c6465213a42606cc0df8dc8a437447472d42298c1e427c11452199f4a44ca90bc255047e28d290ac20102b5480e64a8e5b034a37ca146c331051a480a909cc5b034e31ba6ccc3991b32010c10146758a6a1b34365860b0ce9484611f825914ad483e0e081c503563982906c1a918e5482e3348acaa413184412e85b1233d481e1de8cb6a40b320464a81ad19c9480e0fe831ca4030cc408c80ab02a547fe3fd8fa51f1547f68fd8b5303862d728fdcb511796071c5ea51f98b461b3a8fbc18f05ca392a8fac3a723e714c422751f1862e080a8f7c6590541476e8ed8c80a34314c48d051ed8b7618ba8f5c34921410db61a8836c9a5f0b9469746c9a23a066436451e9845e08a42d691e780c2427a8f2ca4b031e2b0a8f1cc9522da396a8f0c6050c7d477e29883550cf646e2156c06b0559048628d8120a3bb0664705819700d6130a8edcc6d034e33928e5d1cb15a5476619186b2a3af19ec36751b98c0a1b3a35dd1b90d7547562f58206a3a7119459251a1a34212fa8e8c3a707f5473e34e91cd8cca09728ddc6052375472e0c78a58a39314d430282b8a38f04a41d684c2a0b30c4418b9058a38b181c25c51c382ea46928e0c3111d7146fe02e8080a37b010405851bb8a6a1b328dcc303042e0aca8dbcd0d15d51dc606287709f8309a47e042bb84360c0c15d4d2f9a5e2afc725417782ee0a6288fcabf223d46d6181821aa0db41bc006906c8537196414d51b380d6066a8d8c659053946be0888119004912e629a840b0a3612e422751ad8b1a19628d5c24304b6295a8d4c86310ce15b2487c90f122615b28d3c5db13f146961348024a3473efc15046758cf219d28d0c501089d467e1159195045d191e2d7868289731aa481085070b5e191c25c8682a323055c8c88158a33b090c12789b2a33701043b9519980ce) (ReplayFast.packedGroup 6 0x42467498ca92122335290ec5510769483e11c89e89373090c12789b8a3f706840db8c76a36305bc8d8428fa2160a3c5ea8b5103662eca8e2d1c523f547f627f8505089d322e195905c98cb319464551e587ae3c5a1d5d067075547168fe81c1038a2fa28dfc3830ad2157c33f84bca37b46bc0ab4e939d263c941df8f48a36305cc10251a59d2632a4848c3bd19713a4e1e583d71e15322e7498c8b0376379a63cc5890be5262e4ca845b1315017e23f805e98df31e46374dd38b0a42442f9411982320e4a64ec93b129e08dc4bf411986660464021815298f3483c63c81ad038631c263cd20f18f606a464e4a178aaa285a632cdd318f206846324dd3836e06ac6e951a38a3610e28adc55b22fa17ca88fc4db15bd440e0518024a1d716246fd405f84d2017a372c5510dc93ace0338eb2a19f143c28689928903048c24050c586121b3a845c07f01e53ede79d8f590796331a759c535223e152c1aa86ce9d430cc48454dfd80c600ec0404dd5807646fa147c28f22b5319e3548267219d31666338dfd1baa069c0df8c589bfb319c0e381b118b1375662e81b31b95319e6338dd5034606ec62c4dd59cc2069464e4c679bfa37540d78c669ca7162c32c4c6f9d42392c72981c718dd3a867508c8d0362320a750c1b3035e3a52728c3b50aba120a6fcc269021e040a6b3c45b13e93596287850d15dd2c362348b0c988b3f648d2831c801314d43028009066637e47db46f98aba154432c464782de03de0ba80f685370ccc323411189ee4722004c00921d60a6c19980090222191e7db84f723922a1a256c5c30731044690083330c0a14d405280bf01762b8c0a98111235e074c0b7820285370d5c935404f8b7e1a8a004d0eb06661b4c302853500120c4419b8357218a013c085c0a7188903de2b585590535013e57180bb017e03241998275022a2a1c7db9089013e13d427b844f0736382c92b8647004a040c08d813b024a042c29c804f02ca1344881404f9aca3224727804f01ee0e4c01783d51d3d042e059810b02ca148c0af87130e2a1ff47fc86f913c2273433784ac8df308d451c91391461191e0b7856b0ab247ba085c3331f6e13dc5439089022a09d43238d671ca2322c02780f707263a8401740f780560edc8fa8073025e1be407b810a9d433acc64583d11d41440e519823513c143160048357234500de3fe9138801343ac19986050a6a1aa47ec86cf001200da323c115150e42240a340098666030405f80bb15c6440c8d7914102a613d427b809f0c8e113c01280092189191626d802e806f181429a86cf06661aa47ec90eb2346471406280c3006e15a432240378a6a181487583330d523f6436791a3238a031406191b10666464427b8ae3089e46bc2d7800902a61a0c05880370966051a8d8c333232213dc3238ae30c8b09ac32291af054246f40a951a3866618149188a86a2070ccc2b1808b2305191e8fa8647089d43fe1a090fea1d70d5430285350d9e099c199811505e23f6e14e86451a5f48cc8d84ab78a3e129a513c2351a5d1fde4d5832914711cb6293811f02bd18c622e86308d930cfc513465f8ad2155c32f4675a53219d210ec235043919d6197867515362a7c7c98a1d1c0a2adc5334675865e18b433a8b4713463e4c52d83470fee3f6c52d8ad504c209045068179064a073c8814675865e18b43fb86751fb619344b5834521d6252233ac72d065e1b248a28f932556468c0bc89f91366282c29486748d9318b4364472d8d4e0cbc316899f228a3e4c1a58a570fee2b44130872d1fb702940a9900706263f6a396d29f14120c9411a81cf234e1cb28d1d1a70aa6390a10ec1cf04392ade12085f9156d43ae29490eaa207488c5a485db0e5943ae16e90eaa04b36340c2865d08791fde17983708d9326844ad913d12691a160bc89348ceb0c9c3768fe122a518b6957833325363edc2798115150e34349148685243a18b4805867525461b2418887f71cb6472c8f285d91daa40948d147f78fee447436346c98d9a1b242fb8e5b2206472c8f2818f21da0c8c51a52a38c5a4abc199929b2452045433a900b243a01ac95682ed1cb64a8c55646758d520d5413382f11fb248cc33a52afa536487494352ada536487474d52ab8cba38740a952a781221102952c1791c054a6e316929986a2401a943c5f124563b7293dc5bb005d49562c6865aa457194432a8a9c9a97352c163436d865e0db27f3c0191fce15b2880ce290316162421c5009a2024022914c1611195486e9438a9ca427188c75f5171815645a60898152a2072ab456992991585440600e8017018d41667e791710a0d3f9e7f38021018d1cee32482728c5b18b439d816115fd1cee3168b49168e1cec7cf910316613f3632891008e7718b45a48b47141a094c2ed85130ca21cec0e78a5b069e27ac89e8a9e8e772d249159229233901ae0cb916d00d60512316c62d0fea0584316873b243a3f347cf8aeb0a522bec16c905924262ab2887c4f52105416617892a714e93f367e68afa956f3b640c7921a8d771aec887473b8c5a1cec3fac16115f91cee0b0873b0c5a45a47cf8aeb0bb21194294834b118e232c55b8335243a3fac2fb92550fea3b549338115150e480482c8201053149567cf8aeb0bb2074419a835317be3b54631831d14ea09bc32b8edd0b0a198290cc2eb14e9)) (q (ReplayFast.packedGroup 6 0x2f440e281c316b20dcc5f24031873647f40018583206218dc60f40038d5a1aac0b792f90006160c838400397c2000c20f8421006230ac7df8b7680634be45f0800308422dfa001d2f917e60e6c1408003252600c46158bff17aa128c3138bbf161606a41fc83fd02862fa2018cbf300064a4c97c8be107360a045ff84a315ce33cc3b4876d20521e3c06e8e2308e6188c5e04003a5f200c40018fbf16ee032c5738b68800700c430a92f917c20e6c1408b8b18562f545bb80031702128c5df81ab03522d745f480eb25be3752001c57700aa034c23980830f1a1e2c00184fd200640a438092c5016e153411a85e097174be40188b7f8736141427f845115cf0e6c2518ae700822e2c5d981c503862d3c5bf8bb4971701041cd81b3035a06c45a88bcb16ff017407592e095cf2dbc0d68b6c81970e6c28284ff1b0d00c697c8be117162b9c320861501960a043558bd717aa2dfc2bb803109461da45d99029036606c482a8b51179612741b987cd208d2b9e5c58be10c2a032c97c8bf30502037c3208ae701220c6c18782090d561aa46158b810aee00c40f584a30ed227fc5df902920aa127433487cd18612e2e97c86350b124be497d8bc9171606cc96e4b8b97922f7c0d68b5d035a06a45f483731aae30bc86f8b8a819701540658d2096fb2e045be8b7ea5f70e6c96cc50509fe4b62949c6ad25252f865f092f9873647f25f0cbe117ea160c0b786ab0d5a41c62d0856d0026062427c8fb897ff14148384be1979a070c0e281ad17c22d545db806108962ffa970c08125bf050c1fc52d9894611425ffcbfd17fd4b5e2d091fca0a341448fe403180624b7a969c6930d322faa8b6c22922d9437e2478bf4a08307145d945b18d561aa42d882c30cfd355e0228d56980b1a1c9708c2497e3211c2ec8832896700bc140c3b7096630141ca828120820f141df8bf0a0832d641dc8b54850312cc1db8c05072a0a045ab8bef07a2300a602c3b71b222fce28284f908763efc21c48b391662d5c1de8b54972741045ac83cb180512ce259805d09fe0a042828450944b301c5fa83b9182912ce1878319096628945c9804889670a04259813f061e13e40ab4a25876e00ec040828106360c3c2598d8d072a437c2e68a2517e6300c1e38c1497e70f641e08c06944b301461083c3182512ce2598a25180a0ee46094a25879a0eec60144b397de2fc41e08bf285030a042598a2525ee4b5c96c81431bca4b4a96bc4b325ae28925c9d08d17254bde97792d717e94bd6977816f0b1e48c4978cbbf25bb06ac5ea44b389664bbc14092dd17e912ce14083b707be364435586a917e62ff42598bfe97fb1a3c3438be124aa2ff230bc5d10c2e1782512c28125ba2d521d9c68716c50a061bf86ad0d5605bc512856d0766289414083cf07a60f5c1db92f116b14bce5a781ad16a14bc60b7837f06360c64281803b1bfa061c6098139027e040c01280970dcd4bb65e981ad17792e4e09f81430539289614083cf07ae0e142c68b5925b2306c0a1869517c9153e0b68643055e153c392819085034bbc9768b5d144a16242c68c2f18560e14282830f062a13e418c8c1508720f3420f8c21027204fc0a18de517260b445c5923317d230c4155828114c5289697792ed16ba0dfc35685050d5613fc18a84f9063205bc91890330ada30c42d58c15079a308409c814317260b445f482ab14494bbe0b7858325014bb61e88c148b83431c2e087f0a4631ab4355837f246146b635591aca5d71aac35485b10cf94ba635586a9096716bc259867ca5cf2ff43498bf2a4ab1aac1499254a5031ab4355837f25014b96356850509fe13e45ff8bef25c70dfc81952e18d56196296fc42520554b761db8d9091670f2c1eb8bee915322cc33488a8a5b70c3c18a86a906d21b6a96cd2d917e60f3c60952d987a60f645f852d78b1e131296acc1d0d1e2f92969cbff0d1e2f82968d2d107860f3c5f752d198060ef45f84a2597aa2efc18d8315045630b41098bd517d20c3c18a836906c22892967c54120d54b3635686ab02de0df42c7856c96fb06b45be52cb980e2fd41df8b5ca5934b244d285df13214b262ee85db13254b1e1978152a58b0ee420f85770742000481552c3926e09244bd4fb58346396a014c0291f6941562cf90548bc7109401885e30f7935ae0028ef705070a0c6b552c18c5a268294fd29f1535261e960898708b62642960c46908c62c2a4c0c46708da2602813c31f04a2176c81352bf8b7a0b9435152bd8fde476295dc4d70ca21454352847d0a3e45243da87b70f2e1ff424886af08361ea295cc32d0e114ade12883628fe70b6c1b147a78f4e1fca95ac535089d1b2617486c8a4470d2c85050638d4e073c83186eca237437432b911aa033019c80c517b8696057a148d22308a50a3614684f9052112ae29384aa8e5b0d0c396440fa496103a894c325225141ce2929072868b0d148bd5093866a424a041c3b90105228619f88a0a567155c2e552b186fa0dfc1fe44b586fa0dfc1fd406d896a01b2654cca9079e3352957c3290d654ab618482d0821f18dc637405f821e017a727cc89034a393a906d20d1cba06ac64b520d83824832951cc851c9a06bc747529ba27224b294cc4ff0a0a1152935c531097d01b603683b4a46316cc2b652238c060ed290ac2cb09790a4619882912429) (ReplayFast.packedGroup 6 0x1ea2225c5570ad219621d9c637075314b457143958a5a141a1b9c3b70abe155c2e242bf87ae481a15ec07f07f50a5e2e383f8852714fc29e8fce851f1814227428d8d5214bc7e74281a41a4a8a0f5c2bf057903961fc802e809b01343d940df865e3e4a06cc3290bb6143c35a40d380fe00ba05bc1b900aa06f474840559dea06d475a40318b7a16fc58c400380aa00c46098003259a01240698be50526306c3498689016d034e3488699016f30742d18c1480ab02dc0188054816f000c1f88d90806302dc001858f06fa1ab435584c520a2000c2c780b7206e00c497680030b1e00c406980d9052e355c96940d38006163c01886ab091a196406940d9970e06b45c240d397b606b45e24031816e00c400180491b1a0c5425983f518560a3405b800309660fd45ea80d30b1e0df435686ab17d206a48288bbe81a7000c1c292f6816f000c06c80df016e4bd400192cd180e169c5e781ab177102de06f80d901a6000c02480df02de163c91885b7016d037e001804901be0a4c06c8b5716c64bbc0f58b5c81bf0364001858f02de037c5ab92ef051d037e06c800308e64bd45e781c117c503661cd86ad00060df4355858f20a200c400192cd01ca0a0406f8bd717aa3efc2d08b6f01b22f6206fc003259a039414083730b42037a1b9c03103562f045e18fbf01b22db2140c39b25ae2d72072d2f30b6e000c05b80488063000c966858f0a0a13fc0b7803101ca0a045ae8b51051e113c2d68372851f2d445ae923106e50a060018d8d0bae0c6c1878209051e0a0400192cd0a0a13fc228860f00ba1f62147c0031b1a175c18d830f041247f4140c0031b1a0fa46fe80a90729039600192cd25de4b5a065c4ff09f24b3a018c03100e2000c96680cb25ea4b5c20084b2819712cc2db803100e2000c96683a9080100c600192cd006216b425983f1009202dc00192cd006216b425983f125e102de038831b062a47140e2828e8063000c25983e523f9000e0b78003076648c42b780b725de032c018828108962fd45ea802d083e40ac07286272165112e0b78003076648c42c690c725de032c03881c517b6471416190448767032c00192ef25e206cc82040df83562efa05bc0b700064bbc065816f17aa2f5c0d9858924622eca05bc00325de0dfc0658bf30d5605bc0e281ab18562efc94980b70b661792001c0cb0006037c0698c0681bf032c0018bef005a00c45f9828102de160c1d98c090aee107c815876d0f9e037c0ed816d1816112c30a903082db18643ee40df80062fbc01883b31812107c065802d050215dc81587690b060dd435686ab02de386c3b980130ada169c0b68bb9181a06bc1498be2819700c45f9800302de032c2c192ef17de037c1d98c09083e47f4225c6ad0d5616842b688f70c6e30421d9c00325de2fcc94986391821037e00180cb25de2f3c0188bf30c2a189c9498c088197032c06f42c1828604fc69740df8006301c5e780df25b247f206fc1ad1771032e0b780cb01be0b045af858924624bca1b9c1ad169d0b06160837f17e61aac0b791ad06e61a4c3468c3518764a4c05b85af0bc90dce1bf86ad0a0a13fc27c816f184630942c486872066309a160c2810765037e065837f00622fcc14086ad06361aac18a816f18562fd45ae8fbf0b122ddc918856d17aa10845df85ab01be30b41158213147a01fc4a240cb86fe0a0435686ab02de032c1b982c117ea30b42d5856d0b1a30bc1d9848918410b0614082c117f20ecc0b786ab0d5a0dfc2d5856d0b1a4b9a160c3150632112c86382c11bca04e40a182d0858305bc22592310b1a13f45ed8c39094605bc918858d1706070c0ae8beb05822e5227ec48f09122e2409e8bd303862f9a225c37f0d5a1aac0b7844b0b5615b42c684fd178a15343498bbc8a9b2f1409f848f170913f60d681b117b62f2c349814317a5112e5e181ad17b10ece1f6802e86e7032c1bf86ad0d5605bc5ae8b610b5615b42c68b6303d71a1c3498b6525d22d6a065c0cb16a200c40658b55083e2d7430c85f70bae2fcc18d831506e618ec526861704564714034844b24aa0ecc5b240cb806218642fb85d706fe2fcc140830f09f205bc01d806309fa15c42a6863b03d6107c2f18b0b07da185c2f080cb16ea16343498b788c2f17dc18d8315045e2c24526821516f907ae03186190bee0dfc18d830f062a13e40f585e1045e2c240d68bb68bc30214012810d02ad07ae2eb831b061e08245b8842303d627ea2a6c03117e60a042a6858d0c3217dc2eb8bcd0c762f6c20f8b0b07da12245e9454d806218642fb85d706fe2fcc14086ad0d5605bc2b68bcd0c76107c1d48b0a8197000c0b780cb0076061c0ed84ff06fe05bc27c86ad0a0a40cc2b88031083e185c3e8901519e6405c5bd80330d1a301409f8b6a89fb00c430c85d717ea107c5ea8bf50bee2fcc140863b16160fb461084fd0b1a122461744fd85022fcc58585f7062a05bc9189147177e3f8c1098a4c82db16442d085a30b4e302c6078bb90ba2190c0b687c088e716dc8e24373841a084c5848b4e81a707145e740cb97fa4b92018c00318064bbc60a80310006300c9778c1506fe1ab428284ff09f205bc2c6903324aa4b5205bc6ad18f100c660d86870d2630749748c128007000c0188055982a015460d8bd1038a070c0d68b5917ca2eec3ed904280ab))) (q (q (ReplayFast.packedGroup 6 0x1c0603f85c725611716196908486e717141b985650aae0e041be86138bde468a2e2c8ad06e512de0b1802886e7157c2b286130f660dfc1c083730a5a114406084b709c600bc38088f71082117c2e289030526050c96d47018aca155c2f6870110662fc422e85bb1ebd1c0600d801301021716147845f08d623da25bc5570abe138c2e2439d915219ac337890a86e71c041b98029073a1f6c1bf837d163200ba1cec3730aca157c30987b306fe1b647a38f670b260e744898f76873b0dfc7a3820d0abe0e042b4867d0cfe127429884b7054a0e742288dc10ef6089c02c8725032239e2489c5570ad21a1c32c8f7486e700a447383730db2240e1bf837d1e463d1c1de8f6691cf119c22d88f6916722cc96548cb80060c6c1878204915b0e041be851b015e10ea449c163109920d62908163231e20d43e7482782ca209a3edc7db1082118c47b486789ae38ea14bc55f0aae0dfc1be82968fb711843ed483b8646454a413c163104d1c6e286852302ca14ec4fa87b710ba1ff47e490dd11151bf60b288be8df7059446a44fd8a6a0dfc00d8381004240e422744b5930e11844c0428f86fe0df41478231077a0af61e58ca6851f0dfc1be8f09057e3cf2145c3570579062e00491ba816f13942d64055816e01520b4ce471dba068474641518a363f3a019c37f070214d414740298036157c14588cb065e00a47028f93033e22b437e891880530a2c465815112321944369891d089600a441d832f0066157c2b48709115a19fc3358edb1afe038408a8cef027a12d20a8c0291076008c00d80130042244c0a8923b0a22119448c84fd1f990546489855f0aae004c6868f9f1126219c0c585c71fd900a65b0891916b620043cc828b119603240b4871b0df6004c011802100360cbc085923b0a2200cc2b2855706fe0df422586511f96240c5b586d90bda13f435485331af23cd47a98fcf070e05444738d0500fe33a4028802896d70a2c465832f16b62d843fd8fa50da62474384913311592d8648c828b11960cbc2af801b1c0a3e4c456819f0dfb112c32886fc96b72464328828b1196004c011802100360cbc085923b0aca157c2ab8569225646a47e490dd112523d60018d6085170a2c449835b245220ec08a88f516c10a2e48c86570a262dac13a835b00660dfc1748c47220e200417f82610e7e1e643788ae7115a3f2c1458b5b1206199409584c296d720ec1ad922885170ba418f8033051606e434e4b6582f209246ef4b618b5a0ecc4734b5787020df428d80a7087521f62b2855707020df428d80a7088238cc2f742bd8c0e08ba019c105057a00cc43e88f5919613242ab837f0ad20e0c360891911ea14545b088ad06720b8c5b288930cb6194c3b392bd10021994337866b0de2240c48e86a30a662d5c5b4c13b098d2d9648c88f50a2a3f24433865116c709245854b6192321b0447a85150ad22d6c1788267066634ba5adc8cb123213242ab837f0ad20df4449865b05d2194c3b388010de21a8c2db8b57028616fc1fe88e696af16dc1bf837d1de23b9c1de88e7163301fc1fe46c18a361b0251ec2af1de5243e3288b0a90fb20ec01992288dc31b843164033857a21f401948a385ca063c732487d91460dc436989190aae004c2b4887d0e12365c19688930cb60624433865305d64a9243ec91d0abe006c2b488ad0cfe427c33582e5096a39948c0818f10f9228e48c855f0aae006c009856902860bd417988930cb622b484f81890ca61c740bc8867065a42b448e867f0cd63b6c0db8cee8e3b37bc6ec81ab18d51bf67c988a310f912d648c85570ad2224c32d865305be3c121aec3111a5d00ce082832f02ae146c27e85650aae17b427984f9247215a42af890f06fa00cc473838708ba3c6a019c105065e055c28d84fd0aca155c2f684f309f248e428489190ad2157c487835b06fe0df41db86590ca23d4c79a86af0066200c379835d19d2014425a80c902d201cc38e86fc896b452c41d435d80fe20ec2328f6a857b04142b2855f0aae006c009856906fa00842d688e7057a0cbc96381570122246427984f90a3648e41d9883b016212d40388a3d121e17b427e825906ba0c9c44982f51c42031c43e80b51a86122c6a6435d88ca0dfc1c090ed22a617dc401870706ba03a251ec32f02ae13cc85687090aae0dfc2b48659237e28f215ec5ad11ce0df41bf9229057a20ea585c323217d2b9e1938fd321b92b8e03f814c947b22b42af856906fa240c34184cf0cde3e0c6bb848f1e55226679184251a011f7613382ef069a0b323edc46d10651f66271802e8fa3063c73547cf9a7214ea1d9c37f06fa0af2072c7b301ca0ecc2a347b381ca1c062af85570b8d0a3628c828c8c1f3f8462340e58b5a0dfc1be80e48b570d3c81f43bb86fe16ac30783bb07a60f3479e45ad8b5a1c042d5860e8edb0d8474e47018b5a0f341e983bb076e157c2ab837f0b963cf230bc5190a85183e1bf837d0c1e3c341ec8f088c1f0f1c1e08f188b5b0edc2af855706fe16b430785cb1e91183e1bf85ad06fa3c2c1e78f3a8b5b0edc2af85570b9616b22f0c32d215916b61be85ad1e2e0ef47ac45ad87860ee479245ab876e157c959458f9d260f241ef83d51e1915c61dd83c71955153632a889889fb15942af85570ad2243c47a85d9123113161e98cba8967498c7bf4473882e) (ReplayFast.packedGroup 6 0x8446c40338066004c02a838101ca47d433488c481cb443440786f101ca00cc03f801300aa0dfc1be92b107f6419c2db84c90d363ee432a888a806700cc14680288067004c01988d9117216b426f820a851b004c0728b57117e22e42d684c908b60a4a019c013117216b4264828d09be00a401988cf08ce03940148033002621f445f82938e362352146c013117216b414684e4833f1e643c240e5802613f446c819f01ca184a0cfc013033e184c105c013118a1ae42af8569148a19f4445865f0cd2195461d82931f31067e00984df0c2502de328851320e502be29786c6804301541bf83812569004e21b8013016e146c0578ff4802700840cf8841016e0ea401480550aca157c2ab837f070215a43ed88330a1a004c10c8fe7103211643018535109a17e441a4023848e0d246d14021875212da00dc34d05dd004e05b80550abe004c1a781d10582467a009c0230036004c010820a889734dc94e8ed884330d3c7f1419f8036157c37d86fd033e0ea401480330ad219fc21b80550aca155c7f3844b0e4a224c0b188210cd619446ad88190e06396410c8ed68e07157c2b4867f00aa033c1088215109a20843358e868dfb4ae405b46fb816e0cb402a855f00360d3c7f18709213d1536052820288831f3c1104437816e01541bf80a50a990bbe1778d068757194495741a3a3b606940df8e80818f3fbc06381b50372068473040c7818e068c9104297844234e48a4422d8692418a112c0c1045902de05b9145044a02dc2af855706fe0df41d5851b065e055c14b813f11510eae1d48029006602dc1c0837d2346175c0a88163109a211c8718820844b02dc02a837f075602dc11283a9005e16b405b8441086e3f3c29884e4873b49fc384422580aa0dfc1be870282a30cbc38440b7875205441c0805506fe113c29880b7005d05460108151065e01541bf9067232107ae11281ea82a30e740098557030e001402a837f0046006c010906708a603047fa820b211205421cec37f06fa015422990671fea422400986fd16220cbc06080b30702113c29a91f50df615942af85570046006c2b48021041619f42f9870902820e740138281083e217c43c8a27114d1bf61bf805520ce004c01080b11fe91bee1be837f07f60154229908900aa0dfc2a6d0671fe9110602a837f23f910960018ba3173e12245d643a980aa0ea21ddc3c307ba32921d9c3d1005d0d760028151a3f6393a02ac15100aa00a428c909d06b90dce7f0913886bb0d7402a8029148a039427184df051a132445c88ed111a2384334852511410d761ae805500521464072815106fe0df431b8293061e22cc09f815686bb01548af8028851f372c6ef81ab18b9031e72581a71d2901560a886090a1617dc147805506ba0dfc00d83810042031c228853110690d76285828f00aa14842fb918f10261e7429d835d09920eca1aec53b077600ba160c2f31c410a3e02a85f7231e203c378880d0ffa0594160845b005e14e4147815106fe0df403f83b309c20ff42db863701ea0dcc052835c86e7241c37d86690d364aa42a6435da272437442e92a910a50b0602a83730bee15a437e918f101a1ff419788fb21ba223c17a8fa3022a0d72147c0550a4205442fb837f003600840b1860910320d2435f880d0ffa031c6c58fb9088101560a8803306e623fc2ab837f0ad20df40b288d900aa0a3c31b892507f20ff440e884d08c61824160889d0cb6194c2128eba85830cbc2b482c106223e8a40ec151051e18dc40e8054851f01540a8803302ca23641b988ff051e118c426881d104e00cc2ab80130ad20dc417a80a5113a0624851892510e219440bc8e46904f01fc07a481d86fe0df458c428f82a200cc1b988ff0abe155c00d801306fa307c75f828f11323dbc3198f67037206b40028d611cf10a3e147815100660dcc47f85650aae029449285f310e2177c7b7428f82a200cc449405582ca0544019837311fe23b422d805502a20dfc1be828f0c6e3c8c7a383bf19a501560a8803311da23640a8803306e623fc22d85ad02860dc431b881d0abe155c00d801300aa16fc0028c151dea35840d48e74903b0dfc1be845b1d6a3a7c1de8eaa8f6713cc26347019be638f40d68ddc8a3b0e1c79c4441903a43744234425909a08fc4414383996a1094662437387020df48d181510bd6175c0198b570a36224c3929245101a1ff428786b5064e0ca47dc885282a30dcc1468150840f050c07a4151805215942ab81510bde22b42f6415182a2157c2ab838106fa468c3ed88e70e0200ba0a8c3730d521ecc264838106fa05441038383051a00a441388f71f9e147448180a70881240e37d86fd13ea059442e48f78df6209c28d871b0df91536328854c870705441c14613904e00a2212c3bd19c90e0e2b285570bdd081e0a885650aae0e041be861306e60a340a887b3084a13941b9832f06a21aa42b2802107060764103831c87070dcc29987b306fe0e0c7c9905d0d862da2212c4250abe155c38044258f660544009802101620cbc2af855706fe0df42e383fd027e054a103c0230ad21c247d1827282a30dcc21283510d5215942ab853502a217b410384fc9153171c1fe4207866a02940a982071aae3452392c163108d10961b9828d0dc60df479188ad0aca155c2b484fd014a19642f68d011eea3dbc212865111f5)) (q (ReplayFast.packedGroup 6 0x1a9432884d7158a14444eb8553255e177c4fa87fb1002116c3cc8abb00fe179423d847d159a13841d3908310ce0e3420045e58a2216c613287a8810f021c56c91750b61021e19788af0696058c568851902ae291456b810514d2144c32b90dd20e61fec5668fa509be14ac886866520d243d404345c18c2240322cdc3710b82179409e81410b36336a2f2c5c106e20bd45348655065e055c2f8851919e22b440a184d71f0917061b882f514d2195416c832f0bca055c9638ad70a32146c86e8ad11002058c26b86f112da1a8c05281bf255617022f2c37105ea29a432a81410bd2166e26b84cf15a2166c56645e3837e391a2e0cac513ae2b5c2a985df1c8516c60b18ad0846719dc33980f883e307c413d40c3874e49aa047c1d10136030c04740878636275c56280c90a321f1c89c8a2b0ff63e948c785f702c22abc70c832f069e46440438089231608ca2d6c6d515ae2abc32b82e90a260cf4585816112da436412489d68b3714ac30b45998a462b442938f6d1599165628c917e8af71e6438a456f8c1a182c07c456d85560a9c72c42a99b4e0aa46cd443b80fa01e4012403f878611bc82587a48027021401f8012815b0e3c056843a8ad3048c093809881f71a0c633867c8027004c07d4565802646f22a5c013238514160098c44890b004c8d744398026490a212c0130ee1103e009840e8637004c85743198026179218ac0130bf90b460098484812f004c04b41d3802643ea0d8c01303a503e6009856c804b004c012404d805a0efc02640cb8db218b2022c0451ac5016607c80cb036200bc02c80f9084a0b4418a831900c204e428242d181f2032c212854b1725016602c80cb0b6e03e48e24227a4da311a02cc05901f21094065802f0b6e152c21c803d25b60b44113817b0c750b4618a830f06d241ac18a8319063604e416884df25d5157e23e85578a26446a2a5c5b306320c5403685c08a0b152c1688196884b032c07c8003084a2e8c0de8be6884b032c07c8003084a1a645ce4425819603e421281b91795109634c80ca8363000c0d88425173906c600181bd03622e62212c1bd034e2ed2146c28d084a27042ec89c6884b177c2ed8a8c851b2a3c4e485dd1541032e07c80cb051a000c5e58b9b03762d42146c003051a2d4c0da8b4c851b000c0db81c11739032e212805901f20c541878369051a032a27fc03d1c550a3602c80f9062a0c3c1b4828d0a0a18dc27f844f00b21aa436e84fd89be37da22cc57d08b112e62d391e688b318e42f7442581f2000c5d28be9036a2f5218dc06106360c548b6438187be00ba07cc02f01f20e045ea838101f210945e883d917a510965e88425079e4ba45e68bdd08b21aac72944598d0e2f6a01bc0370ebd10e69688a24884b2f545e883c3179d0dfe0dc837e87030e0418784f9027a055a1c0c0f9000610940dc8380884b2e940e28b4c875306b400181b917310e060db8b5c86ff06845df42a380ba41ba148cfa5231d03e6009805900061ab418d86ab061e03e40b885a70b6215b42e68fd5210e15bc2c08637040a0a4480c82a3005e13e4282843907020dfc0018b9f036e2d521c0c01309f2141421c86ab0d5a05c42b6856f0b620e0460b8c1b183a190c60c8003000a05ac1ba85d10b2a1f043e587bd16e606dc8448b5887030f441e683811846050c5af43818006141427f841f06fe2d340f4913101ce24c21bfc30f09f204f4844815a8547000c5e88b9b17b22f5c5e68bdb17ba05ac2e883750b2a190c3d790150af6123c1e88b87027a2d42148c0590b9a18dc94c40f980b203e482785a506fe1dac7ea908705222f4c5e6848917b50a4618d85a50b9615bc001830f040a13e4282876b08720a8c031829121120e041d4800503422eea1d4c00307522ea40d08bc287530ea40d0842487532f045db8b6d079a178a1c0c003174606845de42a3854610921bfd2e903921694001831b061e1dac7ea90870b9608142b7837f07022ea45cc8ba7175e2e3c5cf8bad042616642e8805706ea153a1c0c4f90a0a10e418c831505ae1aa40d08bbb178e2f045db81e9083e27fc33589d086ff13e4282843906320c5416b8bb317a22f5c5ee8bcd17222f6c20f82af0ca22b1a151c1a1036e2d3a07cc0590b9a18dc8fe405981f230a41c08b8d00b2122c60040f980b203e41bf8b6681f3050c1d44059897230cc1d480031762016461b85a7179206940a18b6680b3004c22c8c11097230cc1d4858105aa31042cd8381171a000c5d886ad0d5613fc2818c29097a127c27e805911ba1ddc2b682a30b4e2f240d2805b16ce04dc5cb82af01f113f6614845918220f0460f4059a0aa0e8c5e480591c262e5a272c3cb005d12e622c8c11183e12de1e1802e88b3000c5d88459186606e45ef445987022e342d29087187e11642478c0088b32e3461f8c37091a30a21d4cbed00060ea45d844438be230fa21bc5510cf90e060018bb107022fb41d4c1b517bd0e06009800317621ab4355813d16ce06fc0d28c33179205c42d3856d0b020dfe60083b3183d0df6205852d0c22408425c9179089e19e433d80c507690bbe28c80a70d82102c0be4293862e0c3414c428d8d521b6a04cc0130132440a105c013013e40d2072c2f10885015618f88e280270ea40094033870e3c7a014c6691141008627083fa802700a40b280130066) (q (ReplayFast.packedGroup 6 0x156485840378ca2234200cc0190ab215ac0ba816f066604548f7401982e600dc3808019049a233411a88770752221c0bc85590ad6196c443865503590ea60b980070c6e0bdc1a9924a82e7001c2b0844b065a0ea438e4037800e15642b5865b006e15840b9816f11a2221c3d88fd5106a37bc0bc8d1d10b11ec601b88d10ab215ac32d883502e205bc6f78e57034e3b2238ec00706ca1a0a01bc55902e215ac0b780370cb61c7201bc14306b6001c17b80370dc61b6c29782d78a32150201bc137027a0d6c16c800705ae1aa436883550fd21f2c19187b10d8200da16bc35b000e15840b8856b02ea1b7428c815706120b5c648867c8e03092400c46fb836e3202115c1ab18d9001e115844b03b605c40b780190df6480c09e80068457211c40c85610ab200643808249046a171c11588769033211c00c8249046a234446b8877065220648b9910c908f1bec003817102de04f49014843893e3ac2420c15d1b49001e6b4817102de480c38085610ab2172c00383f71d52122c761483d86923eba41bc6e31da920d63298886906705cc0b790ab0895208608a9248903f0ccc0854817814e04823e5c165122900de3e5833d02ca0d8c478803712291f2e0b288628f9339f471a81a519b5068e0d191db1bba06cc71e47b1866a3f62392c50f21ca437200fc5590ad6007c08a86590f951c6e176890e8e070cc463346c9a046488a363c4e31f55007e1998115003e2a1a35bc2e916150a3e0b8816f051e208439246b1a18e485233cd11d03321b1a2e9c63f0ba619020c0c1810a95198613687b08857177c21546338a1e194c3f787668ae30bcc340456d809210f22b2c4df027e075c33e435f86a60d7a2a6cfc9212502b628d80ac808b000c02243cf879215c215fc3cf057d11661ab8678887314a48bd437f8006344a111c58304450dbe0018b9a85ff0bfc91e42bb86820aea1afd24b08710be61ab920884ef0ccc2b2421584a23ef2108c2f904ed05a60e886b6803300643818211066a46c410a836f106a1c6c44088750ada21fc2ac856b10e6198486e86570ff63e944208168842b05cc0b78203014a085443b8161102d08568d885d70bd605cc0b78203014a08ac3f484590a3229141a981570dfa041410a88d102c2210a10ac21506be0584358881f0ff63e948998848842b22ec443889f0a2a1f22108c5ed0e05006600c8702841b02a48ea40198032083411e823f104508360b9816f0a9900660b78173065a46c410a854d0bae20d4106817106de08fc4218849103e0dfc00c82110c661c021bfc6d721c620da1b7c6c9069a0dbc31c837e842b0cb4419823f048220f2108c2151ab2084474448418dae088443d483582e605d4354835106391c6e38d88cb02e2086431a80de8eef0d5c18e454d866a1532381c44b10b2095c11e8869109e112c42c822b067a21bc2b081710ad605d40b288630a322914648885110c219f4850880f0e960ad442a835305ae1c0c09b87769067159c2ac817302de080c80091b08a8f138c2a3470182e21c044198e5b034e3b32419c1a103723a02410c17102de0a3c0d081b718e108ae0b8817304551c6e1a7871a903b0954125885889bb13747d5481982e205d4332866b0cd2227c460812b06a60b5a3f4c7e902ca058c41147e9918e058441b422b86ae08aa1d4d1b11faa0ea23edc33105311f3e22e802e8f9705d40b790a68f8314bc4c147bd8a26194426792bc8f4b36a41578ede8457181c11546478a421afa22cc17102e64442225c44b08b20c242b6c2f50c8d0aa63d2856d0552367a2b6c2af0ada392a3d2ce990ada369a37dc17102de37cc7da8e9a889711641a7834d0ab215ac0b786fd0cb6112c42a888510ea08d433fc1791bdd112e22c834f06a219fc44d844b10dd19fe2ac856b0cb611641a8834d0ac219fc37e834f02de1bec427887302f219ac72246fb8ab215ac32d8171031e19ac745444b910205c40b78235031e05e46e442158bee112c10a82131a5911662ac856b0d060c3c3d2865b0df60dbc37e856702de2eb45ed81e9186a11640dc8c2e8df705bc3d285590ad61a0c32d86fb175a2f6c0b881a117891e96341830f05ea0da21d4c17102de0dfc5ea8b9b034e2eca1bfc17102de0ea41bf8ba482d305c40b781688eef15642b5865b02e205bc37d83008e3b1bf4180c71d0602395c0d28c92835b05c40b781ad1bdd1c060b8816f0e0106b671c81ad1bb11dc603f85ca8e4b320c0d28e4a8e3705cc0ba832d06390c060db81a118fd07d640188070e621d940fa830106c517b62b385591f3e0cd42f691b08e0705c40ba907a803f004400f87e901611bf632a865111291bee428865310d50df61be84e320d11b261a68683865e3f6233cc6070d9d19ce9648931126e176449c465fa18e086230bc5711949184e29883a70be90ad608f82df0cde0d0c15a460d84ce0bc414e460b8d4a144c3aa45998b32021e568808702ca2aba301c4d9070e144424d45e5863e1b222d6c237205d166e2888387085d16665228a690a32166456c85ad2101166656b8519148a29a486e8c91159a1fec0438aaf067e461a043c32f010e25b48a28ac50a22166456c834b0b362b4428c815715ae0414648865120e62b322cdc5370b321b642cd4599810e25b42cc914522ea2b442f285fd814a074c07a45efa1ba3ff48a445e595ae) (ReplayFast.packedGroup 6 0xf8417e419f860a0bf414482ef06ea0de4963809106ee20e4479819f08521194488921f1236054429288ab023e13321bbc2fd0512058c41892bb08c220fc90f870e860b0bf418281150efd0c1608a82ef02c61eaa17ec84505de058c48b428985de143c28a88f283a7048c093820a833f1e143cc856e81db1f3c1ba837b06ee0de429384e70ace142c3be80ed11f2067c963809103a612a440e87a312461e0c2148461243e247a0e9c11f02a222c20cfc37506f60ddc1bc8105022a124c39c88970f2a1e6c3cf86a705fa0c143d087870dea248c55b83510cca17b432a819f084e07b414440ed8ace142c273837506f621b40e980a502a203b496388b101660414396857b09251df63e7856709ce206a2f6c4610ad6247a2b3c4e705de245a273c52705de0dd41bd83790d4a139c7dc8a871f92142404887a90ace1df43c087fb0cca046c08f87e91066059443285ed11e520ce1ba837910b617b445e47e98036229489c885689cf1a94293837b06f2139c28587a90f2a15ba273c2ef09cd1f3e177851b0f9e45147dc87e9122e149c273c4e711211fa628f87e91037059446947e982ca1fa2387c70f10951dfe3bf881a8f9f1f3c4198163108920ce28f8d0d02c6139c40d47e989ce22223e7c2ef122e0bbc68687ab91221dfe289883289cf1a941ba837b06f2144c32b84e68e730dd41bd83790a161f3a317c161107117b62ef842e899b1a9442343e185de17b446442b7831e0ada177c4cd07c20bbc39c884f0c5e146470c8b1101220414424819f86ea0dec1bc819e8c5f45d442744cd87c20bbc32d84c90c5e13342ca88ea8c5f0f841778f6d0b2a24221f0c2ef22ca0f84317865b0efe236c266851910a11dfe1f0862f0e72213c1ba83791c320244214884d0f010f8617785110a260f82317c6a705de3db4294877f0a2218ba3bfcf6d109e386404882ef0e720dd41bd83790f561e1c214862fa2ca23ba177c84f0a322c44082877f05de149c38e42ef8efe3db4177865b0c5e237a3bfc84f0daa3db432d89050fd2248a39ccf6d0cb61dfc28987390fd2241239cc84f0efe142439c851312451dfe427865b22be1b5442988eb0efe11ac22e884b228a23f2429cf6d05de196c42988df120a18be26c862e90a7133c3874851909e0dd41bd8b11020a124c4268794909f0bbc4698f6d05de230c32d88b7099a149c278484d86f60de435385250f5121268b288fc8acf0dec1bb85668fd323a41a587e8908f14543be48358b761a6a387c6a706f60ddc1bc85250cd21c3a40ec6a70a4a1df20cfc5110852067c24947e5820a125a2b7c37506f615ba3e5c52909e11dfe36b86d512411df61bd83770f950f868b288f885df20741f0851905de2074491833f0fd2324448242ef8efa0bbc47c881d07c313642f642ef85de132483442ef85de1dfc3b287e50bda3e7c43682510642291444b82e9067a0d8a177c5ed103a1f942dd865b06ea0ddc1f0846b05de21123f2d15d0a2e14bc3f285408fd3134c3f4483386ea0dec86e88218cae40f23f5c4d9005d1df683287eb0efa132441048238cca129a2b3c5671b991f9626487e48efb0ea4264877d0fc920862f689228fd7137c26487eb0bda241240cc3930722003490e47e58bda247a3e7cd1709251df640e87cf0fca16ec1ba83770a22136440c83e10efa1e1240ec65b005d1f961ba83790fc91f3e32d87ce9033196c474845d06ea0de421384290bba02447ce886c8fcb0c8c28a87e48fd70cfc3f4c37b06ee19a4850852524811f962ec912d22a5090e121902e8fbf1d5494147cb8ace1e8c25447b18dae42ea3bcc3a71a3247d23b8c7eb0d3d1c76352837506f60de428986511b1d1c063d492348dfb1a941bd83790f521d543fd880d23b21a2488646838cf6130a32dc4e320c918be46186d509e214a448445ed86ea0dec3288513207a311a278c51309e115be3288513092113c61ba837b06f21a9432884e79f2e13c224bc49709ce126a2b5c535237109b60e8830b04da08147eb804100210f2e1e58f33077e3d421e5c3d707963c522b4cb0d165d159e1bc837b0ea9158631787df231d15664b181631559121603487e4889700f41fa90d688770c8495b44258a1e423c11043a98a3242d218dcc95035e396a18cc51305ba44d218ac3111fb9004e29687d6800f001c00942d1800e10ea147c0070ad109de003856e8467001c119420b800e082a04cc007013106b6003928082eb001c13b4173800e41620b8c007090905be00392e281f3001c21240f7800e0c6204bc007062900de00382d0804b001c04b401f800e0c6a00cc00701f100460128007800e0bb4008817102de006406385610ab21dc41474011800e1c040b8816f0032031c2b5801f2146004437e8e9680230bb4003c17102de006406380070ace1564008803701ee112c41991b101521de207bc173006e05bc00c80f6806f00440b8816f0032031c2b085590ad60c2418786830b9601fc32c8037060105ce443801102e205bc00c80c70ac215642e5807f05d60a3a008c17102de0064063856b035a208c4688011066a0ccc42c881d0751004600c801102ea05cc410817102de006406381ad104623440b98859103a15ac1d4c887214605e441a8dee82e705c40b78019018e05cc8d841ad82e205bc00c80c7000e112c19685ed0c7246c20b9c0070ac2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e1400b8609018a0d7c8cb45ab80460ae63cf8af68203008c065c543167502c62aa8fc28113138c050402381960404011808900df291470c8f9106ea458c7cf809d0cba043400885170a5a41a436380f90bea050409f85cd00de3162044c0cb0202008c3288f91021a044c19783751c32291428c834f0a5a03e43638dc500b2173415c80b103aa022418e85070c96120a15cc5f11c4216ac7648ea5028204f43f8802f07a64692011c0cb0202008c35b8f91021a386428b852d21ce102c36382b900b242548794023819604048ba80cb020229142f883191f22044c52286510a26146487386c7072617b40118b271626117c01940238a52008c5248b070bf216ec235856080471764232802321ee16ec51f45ed96562a645a08b17064e0aa62dd8fc682031e7c3d580cb0e1e0aa457c852922c6145c57c852d081641a48b284e30db617b402c860917421fec2838013018a03e47d290db0fe2043408080ff1efe055c2e48aaa8f57032c18c8519148a29cc3298fab148a2ba427185f115be0e1c22f857b1e3d0aa618c81610f822bd4154837d15d10aa65228a73064e1464154470f8f3e032c3878af914660c6428c8529016a1eac57491631f3e27840e7883d0a5a3eac20585f709c61eb615c817a8f57291453986530a3214543e3876713c220047d583350f321324271815715be0e1c3f2470f8e1e0ea4065479f82c20c62387c0cb06321c3c0b08a4514662bd453989e10ca6073c89080dd0f3717c475d470f86323e7c0b08a450a322bd45398ae9064e0aa67e385bb0d8e2b7a065c5430efe0d6c154834f065e032c1b481511f4642b42b88acb245617c49328eda8197150c3bf831901962ce438785bd14020ca489e8fc715263434592477f863205843bf4785866a45c2154c77f0a860aa23c0d0790f7d0aa652886a50632144c1a380b50552280419481cf0ca2450c592851b1fee458c6868b1101220274549810d233a00442ed8b39243e2cf42949057068a1fec56587330ea20d34179812705fd0aa65288319016a1944387815115961a049328d351db640242f882f5150e4a54154470f8ca23e7c59285130bc22ce438785d90b7a43da3bfc31902c62bca3bec6d30ea51de6354840b04ba14d48bb85068d7f184417c82188017002c35f418b86ae062a39cc5bd05d61a8a38ec11502911c3e23691d28dfb17642ed89f68d9f044c05592c68bf717ec85e86ce8deb1aac69d454f82060042076c0ed0a9d1b3e07687ac8d7f03b43d7400b81da002a0bdd13b02f6404a35bc6d522c918be20585f7057117b60b490b913c115ee6e286e90ffd15be13090fe81f7460c07d454382c60c6200dcfdb0035139e11f824b1361133632986b6881f16f48c282eb23190c6618c8977099a29144ac82e91336133452289590a32150c4b4826109ce13344cd840f133a0c644bb83a913320cf45228959042a24ca2a1c31912ee266c266833d148a25642a189990acf095c5734543933613345228959081e2674329852f0a320c644bb86d122ba150c87c898d0992199428a92bc881f159c4cd84cd148a2564329831912ee0ba419f85191f3e0cd400f8f9d131a055c00b800d0a2a041457390dd220e1fec1308fa512d2463c2fb823d128e07441a9840e8acf24cc18c897713361334522895905d20cfc278c24915cd139e7cf8335131a055c28a91aa8633266c2668f91020a29140a88959063225a2266c99709ce13344cb83511336143c19790ad133205447d1896912b2413426b87671e6e4afa136c0f704d913364cb84cd09cf05944bb44cd933a265c197899b099a2564212870912d113362908d9712d2135c32884a985ca12ca249d0571fc208821bcc679031e0b8411e8e4a86eb1b5c06f42ef841645a213bc3550cf6067a131c58104ed059e33d845881db059c177891702ce0bbc07688c902ce0bbc131891b06a20dd47d1889086eb12a404882ef02ce144c131891b06ea0de43b38493100604143c38b110a3623cc90f84cc89530bbc0b38513150e4b1c4488105092503b617781670a2603b4267890109b2239426484a902c2224441c849300fe04140a38129024a082c07a437b8dc618b20cfc535033d098e0b382ef01da14a448b82631192144c37e426382ce0bbc07684c906f60de426789010a521c743058105101a2c44899910d09ea13cc13188aa815b146c05644cd885e176448844a985de059c07684c906ee18ba056c40b0a62184c0568507017602fc23f801089330ec4935449386ea0dec32b90dd207612621f0c1050cca443c5884377822a017c543820b025201d40a342fd8d7a1afc33285f70ef10a260e7883c82cf135c076c2fd05120ddc0b382fd01da24141f081050a421a9c39c43e18a421a9c1bd837911a62c4427b85090a360d2c47c8755101a1edc35f853b0bee116c8fa88e886ef059417e430589c200ba17ec16705de1f2c48b416785de059c48b850b02ce248c40d837506f60de42918163108a487c8a2891f11f211848a487b70f061e5c2148493012245420b3c1670513148c278419f8d961b3c30286e282cf0bbc48d83e105de059c90f891082cf144c177856f0ca21e6440092af0d5e21942ec8f9f11e503b63e780ed05fa0c140cf837702ce059441241678a3e0a241ba837902ce22f4231853b13ea1edc42d8783066a29842144377833e) (ReplayFast.packedGroup 6 0x6a477a43cb8796262a177c00f05dd03b602b80ec8e3b20c406487768b3b189c3cf43e985ea1c721c5c3e9218107d619081f481db1674076438980c224c2005c38b0712002a419cab1227227322d6cfa1064216b2290c02501e111062908440906320c451b8253135520c6123823913c920969078a3a8eef096c520824f13691cee1a781d1093249ac32f822884db0744136426f83a209bc8cf431b86363a6c73381ab19450c6e18d81c10eed17d639d85f4903b26948c989a8903711ec2ab47e9838a06ac74047e58c4a3dba3eec63f0c7a114c2be83a7075e172a141c42d018509fe13f828284db064c136831c84df062431a820484db09bc0ca826c8d072c248ee812b0d05040e18b810303611f3e29991d68f97128c75945cf8aaa173a330c3a71b1504b609686608f632a443358a62841349cc10447af83a20cb48848ff28f57154467b465f889a197a30fceb70f3e3d7c30f8f688f3f186c3128f608eff10d420142ad9c162afc88e819703320ab23bbc1a91901140e281928f063911b623684631499030e27080c284f7458413d43d387be0f4c653477198c6258a0fcc1f901ed1d4e5548387154d1c3e29987528df7259422d89668d8f0e9c8d041678a66059a276c4e109d9111622284b08cef1a2c7bb46078b020e622d9c6a903a21dda131c3a723ea4744131840082b70cd405581b10226056a2d5c60520cd147619a815689db0e9c28e44958caa194453c446992fa43744a941e789ea079a024d26f00920ffa15ec651092908c611882bf057a3c221e5c46908c62c3a1c1c3cb0705130e04d842d825210b2055c09b015512fe09484bf00c6051a259c4e1238d12a617290fe80c3018429b84a90986193416084b2852f135c14b44c382c612a419a8f9f02ca25ec4ba84d7052e25f2259c5ab0db112a603084e702c6148c2548e2123020b0416c84b3135225bc26b904d098619ac3b844b380c212a48c082c102c6139c71082d91f3e433c29184b3132a25c44b084d7209a0984392910708b604140178609074e13b2259c0610952460416081631c420b6429184c30ff643744a884d7209a12ca261c34b058238841a781d10e223e94886918f0cca17dc8068219233e02cc2d9815f0236130c0a084eda0ce2c42254c16302ca25f40b1816509ae3e7c4ba806109ce25fc29185370ca21b742768fb909f2318c254855889db194426b89530be21c947c2845b09c225ca275c45b1aa1139e0e8853306ae181c22c91d70cee467a216c12500210f8604d8202852f118428686510bb240b44008803100a1e643c3879d0a7613b4275842d229e44fa030c4e7066a1b3c14b8fb9022a0bd402f8a8709ea13cc04d80110252051403080630fba131c7ed831104d627ac8309066852f0a5c0b185231f3e0f844c9895f134a135c32a86bf88c245243dc84d585d6434a1f0c29702c6148c7cf83e112ae257423085d9209a43f48a443e1852e17c47cf865721ba200437883e10a7212d427083a705d618cc3518efd0cca16dc261813708010f8686e88050f3a148c8a4429789ce058c2f08151052e253449e894f084a24fa14bc4e702c60d1c0a885e10a463e7c86782970a7213544ca89a912c225c422d865704c20b7c0178633220e13841f044d58a72139c0a8816309aa257c4b786b78caa17be110866b05be403a26ac53909ce058c1a381510a461b3c7cf84d512ae254422d904d21c612cc01785d705b213846a781490d6d135686e87fb1f4a1354017845b084a259a26ac4e105f90a5e14b89a90bde258214bc6bf09aa0a5c4b746bf852e254235bc09b0a850526092810d0291150e27085428c970bac86a45f583620c722a1c01105a238b2273cf9f02c61e142738fb900be2a1c27a8091013600440b28129219e25d44be852309ae19441d8926b09c200bc22d83871aa248bc3db44e782ca3e7c0b184d70a46254c4ba897d0e4a118422d897b12e6138429883a709ce181428ed07702524682273c52309ce05944bf44e782ca25044ba897d12a60d1c86e87fb1f4a135422d82fd12e504460ab811102a5135629090dd0e4a1fec26484d51f4a0bf4017435f8726147215cc6fb1bb9084626c89428197005c1da40c58e5e0842055c0ab0021008e18c8023018a032c1258a0481970ae4062802306320d7c1a780cb0f62139a065c0c50195139e12c8b3e86bf08fc52a42b98572031601183190a8603141af84e706ea0c6401180c50c9517b657c866b15550d7e12a824b13c103162a1802306320d7c2f68e2123023e4400f86510be204f406780e1018a312a2f6c02306be0c642fa80230a86406c17a83191f2219442f8813d0d6d0d7e2f6854306be008c18c825504b22bd22f6c0230bda0c6235bc0e101ce333a2f6c255047e28ca2a1c023063217b42a1824b1401192e12c824b140517d611f825914a517b63bf80230632150c2f6823f14a117b60a88acb230219442f885ab24ca1a042e2c0e71ee516ae0e886be8ae307443548357058f181c18e8fe30ad6040616386492499008e01181010ae228145228a970b560cbc95585f102f219546f74571820216ac8738023020216ac2e28b43065a2cfc2f691811c420b043268571159e19ac2de8ecb24ea3f5480e85a7043117b60118b3f063204042d585c5168629542fc8f9f1652119428c86c7162a16ec2b0435f803e)) (q (ReplayFast.packedGroup 6 0x264c1c483290926259c00dc2670256006a45fc3511f4521f607980f100ea0262437c05f022a2a1c04a809f041610b403a81448f0301ec43e4007800e052a0fbc1cf04761e0406c41778ff6200c3a8873104be05dc0fb485582ca1d6e3ad88550a1a008c3fb8af71f922a1c4f08091039e177c3288235233921563ad8d0d02ca2ba23adc1650a4634343fb8163066604540a988c110de22fc199811502a63ee46b2805f0eb60ddc10584c909c201d4094802f028a116c16c853b0f7216fc3288e408eb70244496885520da177c26b88050eb6116c4ee8d8a90df0ccc08a81531aca017c4ba84d70ca20ddc7e4820b09c2277c03a812915ba4abc0a2880105b221ba460c333022a054c7dc805f12fa2bbc1bb8fc9041613844f38075025200bc0a2845b1aa20bc43da8ab10e6608742fb83b120cd22fe0528060916b073c11a9166902f146c40b80a7116922ee26d8ae4871f13841c7442b891610aa1c1c05f150e0ddc04f820b09c20e4c03a802f0b9a0ec41c142898bf20a22228c0bb08a10e3e1d3807f0c260fec05f80bb071d1fde1b58165142a1fdc50d88bb143e487c51181512446284c45ec80f1ff212aa45dc36b02ca28540b1893d228a286423087f714364aec51047f786d6059450a8163127a451450c850b0fee487c511815109ae284c220845b107f00bc256c3a709c201fc41391d10802027c25647f786d6059450a8163127a451450c8a1f065e0a5c510446d907e11b23f3c26706660454543817d83a605f21c7c38f00210dae3f387f706d63f2445c44678a1e036423390e491733e8c18882f50656495a423c2f50a6e4aa436c841786a234521b5c2f50656143c3528fb91a1a0454963852302c6251442388b900c205441b58023127e253c95d870d082e438a45cc65109ae058c4a285230a1e1a94493906d227227d4400880508b61e6401782650cc2008a459c4d100451fde3f381650a1e1a94291816312820ccc08a81570216054c7e484d709ea28c404a809f13561fdc328905713ea2004402845b0f3200bc132828314651f9e459832b05ea058c4a68fb9228a04549638fc90a12293c0488095013e26dc26b87e7243e297c7d18d970d4e0c445168eb902fa0884220864f085a20344098a55116f1e5c13247e78fce2972459c165147122c64e38a8d22722a82457c2470472271a456c0c71a4631ba455c24123d922a6268911e8bdb19a42f6483390662aa23a1c105016d1d06171866f0f7915b63388f8b1e0634a2106c0a90bd615b410641e5814e03c20f0c261064a1d7c0f2873d2515077e28881df03c207743a087430f0e1e242cd474f856a1d3c94848a7865e4aaa0f2c6a50eba1d7c3a887fd03c9153e03d813d0a9d19d636c86748563047c158872c914b048c94241f1864e1a943fe81f0910b1b9c44280ee914302fc1da40ad8a3602b20d3c1a718d638e40d98dd8913f0f4c44f45c986161722097c00f001a04ba0d3c8a1034e06fc63f48a19cfe069467041bd914222940dd81bd19b9229664f81bf1dfd22866ff8e37038e31a21e9c8a107a6185a450c3cd07b20f6c65543c799923edc1e38cb6913f32a466347cb96121f2c229489da4563c1a44cc8991137095c11e8a56913328d41208afa8e1b11f438684aa912f14c421684c6912b1fb43514211a24a0842254c8110e6e203c3a58343046a12a2112c6090449224e7d6821c817302e423c489189b22b82447c0b31115223652d818f15a905f692d814480e70edc03940ad814e102c056817c90470e6c411488b895634fc39648898cd2403c8f5488783a2153243dc2f110f5221605f80109107074c0a2474d867e3ec215bc66f05ca047c255874d056d220617b8f0690ff054c082912290fb01d4008487b84ce497243cc091150d1a8633784ab099e1e8435046c789c21b1a414c33d06430c84414487785d234aa2b0c5f9048e158243ac10510e70d2c05b48718ca60c9c364486f8de2013a436d17324450af623e82bc8e0311f4380486b869621922cdc38709b248b42cd48658652428440687fd10c9089e19f822690d33f44351482b8bbe20ac89c4829849220a2432c515209120d68ff9138905745544014809a142202441544d3a44619a4269880f0de220d2132c527099e11f413244a985ca063c15b84a902ba46d2431c5bf04211d660ee875890c3024421743e38b460f8a3efc6a708fa1f7a415c4cf24f9185e78c8f5907aa3322149d0910b1e185a0fec1fd05251fe6337863288db11b44a247578122176c06c90791055037e36c80de83ab0754008436b865a0daa38ec235244d10fe3fd843f1001141638e8a2e84cb09943ab428b8d520d5c7e081d106620a2c88b80b9004a1fe4282485f8b5203ea42ec317061a0a72428d04d0d3d1eee42887ba90af0d3442b46018c0218fa03bc0bf00ed059e27481670dc5216e190831f138107160e28c6a90b31774580484d86420c7c49447e78bba11843ad87e7109901de03b80f290af1b648034855a53625f2429c35320a502f605c80bd002109b6001826c90a31bcc426484f818218248cb484d849a34f23bec5330ef91f7606086090fb9212e23089f4909339243b34847929a0a5c4a548458be23b4210ec341031e08723adc50d0f3a1d6c8ac483f88c2118c4a5483988b6118c497483188b6118c4c4479f935244e449d47779cea) (ReplayFast.packedGroup 6 0x12c26b8523038a277c00489bd13c211f44f381ed8caa143435289cf087e1c920f1c2eb02f2092c894404b89ae05940258831038a03bc108802f227220043cc87fb0d4a143400485370be2125423184e10a46058c7c289f512a61b742d8827703c61562077c16312e9012e0b281c5001214dc077804b0bbe07b416f807f09c217c424a836b0a721d6c7b58f750c721dfc07a436b892a17c4270807f10aa3df47c282070c72043484580f5080201a410542df805e135c108c45b0a4627d20f6c4d70012059407786a50a1e012c89c88010f32148c0f689f5100a12541088233a272200c3c388010f321cfc3fd85df0d4a16c42778827012210bc243918483c713bc89c88030f0e200439f87fb0bbe0ca4352834305be098489a914d0ea2121c0f1842e8423099453941ed8a4600bc4548d66809703bc0b281c5001229c44e7865310021cfc025802f03da2ba410381052309081e270807f029a051c09582f683db00240e2816514e20ca429b81ed0a1e21c4578836b15520d5429184d1139e1fec3d086a50a6e1c0423e84050a6a18140cf8823089d07b6538865315da154c37185db0be23e52025ca71139e20143ce87fb1f4a194c291850f0a6e136c233853b15da07b457482070dba012c08285f11f0a04fc24d83d119e1081e29889cf0ff60ca4352853704ee2aa41a182df04c218cc3a88665039e1164518404b8a6e1b74578834b2266191c8868aa90bee1994095812d0fba012c105815502a6419c58485c883db143c53889cf09b62004378865306d621c45548af106aa15ac332858e81df05940e280090a6e03bc10881ed00fe13842f8849509ae3e1442a86dd0a6618141d391f51f3610041198d1883db059429182110a1a03bc0048537005e22ec22d853b0f6e1cf43c1879714f20c941c386550be2124430184ef020a10a4213809103da05540a9830b229a2ac409586e70dba19ec7f8820703cd1b9e79c8e291c8d16ae28687ba842305940e28aee83a7195417585bf04224612077c165038a0024577884b10b22bdc53c850d0a6e195423e85f10b561d3c5588355033e1b9c33284d1064a01fc077809103a6051416182d9044a1a7c51c87ed02f21cbc38e474f8caa0b7c3a745ab8a1a14dc36e8b05187a3dd4195922281df134429b80ef02aa054c060830905d628e44448b050b56067c1cd86650d3e1e9c55b4859801207140b28aef0a6e21562a986e3104217c424a8f94909700240e2816515de1434291802f1152116c29d87b70f2e29e457b88398caa4a5a419c60923e5118e2918023227220043cc87fb0d4a1434265847d13ea118c4a986570b6120c60b1897c9043177c42c47f9864a05e48a647f384ee1b723f7c1b9036e33223adc5530dc63e523a6c82122711bf63328355033d1b9e0828a428c7b0ce43f941c58ad207140b2846982c624b20e2d1630ad2146c0048165081644040b18469012225f44a990dd10061cc440086f10e7e195c0bc85f109ae0bac71891291c061a8c0a181c488d3254c4be90d108d2041440086572311126e32b90dd2076126a2b4c10b061a1b040869163014e1b9c44282d1102d0b9e1738b648abf14dc418856913250a26129828886e72a241b98f7e875719cc7b5439d85e60e721b5c4d106d50e0e11b82db0e990dae16f87f883ef132c2af418b89961c92004c50b0011045e3b2832080fb14e41ae401b822e01f40a6400982ca1bf40b1801b150e3ee427b87ef1066062c3f38d0d03ee127430280091c4a456c31e41f782ca1bf43ad801a8317059437e85371a1a058c291801b150e3ee427b87ef10661b8c1c185530fce024408a833310720ca41d5818b06d607dc2cc9057108f3fec255483993be0a5c4f248339a1a0ccc4ba829712f6062c8e447ef8dfa006c0b2816312fa1f9c55881651f721fbc3ad888b01661814944475b84ea062c3ad47ef82ca3434577816312fa148c29b86e316020e0c230883915ed1e4e3f792ae8dfb22fc00d442b92620a5c49b43ab95d22bd42ef884b08c210ac6be401b917234340b2852304ea211c3f383ab06961bf400d86690d7a20343fe856d10651bf645c884707561e4c3f385370dba34340b283830aa60d2c29185ed0d021af4013880d0ffa20cc2b68af70dfa2bd21d5c8b9108e1f9c7dc84f709e634340b2852304ea2c144f48af10756135c559884b0ff62c0c3d091310956006a423c16502c614dc4be892d12fe0ca4249887b0ab1210e04c9115002120e62558fff229115b608f856c8f77177423087bb0a751fa60b1893a8f271e4c7dc43ab87562c123f3c2f10fcd0bf61a582fc8f3f18248fa469ba18e427c2d38400831714dc0c58d308b1f16fc34d44c59cae324c0d98ec8879f1a3c7b342338b8608ca1d5c3ab13d10a4e84882930b1e0f3c2624661878a3d2222bd2050fd24a8476641d583aa08a21c4cec310863b7a195c80d116e204a110c6a90a6a115a00dc855003622e47e48022803721543fb838905ea211c437806108260bd41958fb9022a2a1c048906d00360cac17a922502c601843cf86a7068e143411088c109ae24ac22080610cc220e2110c163127208844b7479f868e24ec08a8a87039e02443cf44a989d600ba110c2210cd612a2460c1cf118244e23cfc9a90f3e1a94460c3290bbe05da1c4c85502c6211c686922505ea0cac08a886f132a))) (q (q (ReplayFast.packedGroup 6 0x14c42764083862e040203ed223127501de149802e809701dc03e809d02c6135c0418655009602c490f893a8163020c02585ef02a224aa04ec4d7009601f4291850b00ee45140a8809d0caa02c42f789d913a21c94438845b107e274a058c09d009601f403b8151243e45142918a1113fe276c392874f08b620fc503409d809601f403b800902a2487c8a2850b1382272c4dd856d0882270c22d84ad137d01f626b807d00960cbc03b8537013a058c49c80b1064e1b643f484931c0a24aa058c9390856146c0ab8221020a206a04ec07d00ee020e0048163125101f62918077009600248a280830be2154c03e8a0f13f6195c26b81ed0e4a11ec23e845b140627c427080c310ce049409484230416340a03ec0830a4601dc26b804b228a195403e86550d7e27f2041c04b228a0cbc03b8009138e270414b89c880fb192c86e404f85d6013a03bc163009601f404184e1001217c404e8077021202c432b90dd0ff620047d2873f0a46135c7c286d305fa034c3fc8970816300240258077013a01f404184e102120cbc2f884d7209a3e1436989a90bde02c2084c5f112be135c82683291f0a1b4c4b0849302a22542069c2f305d63bf2041c16300960cbc03b80230996147c004809d0c2a142c069810903ee1c940828b110a361094041874f132a259c3698e0482130ca482690b90d921fec4b087a10da612ac702895081a70cbc2f8895f209a1d3c058c96f02f20bac17992ab1c0502760b181d3001217c4291804b00fa01dc29b80d309c2027432b90dd10021cfc26b8130813b01f4004804b00ee148c0e980d309c217c4197853712ba135c82682970bb630947c289571efa1b6428d8ff7016210cc299809d247e0b4413140d3865e008c45982110212034a108c50b12ba42e414b880112ae1e6428d90ef0579074e0b181d283bf04343bc41d380ee002482689a509ae257c2f8804b03a6154c339899308c23daa0e9c32f0a36055c082840e81a7142c265847d03ee1c94082821101a504c67c281310db1037e32a840e80fb058c017807709ae012c004807d01be487c192852303a6077c2af83cb0926054437d41df8a1614ec0ef87b884cb1994119c3b1112d037e291850b12be413419492af0ff620147d2879d09d6255c90f91631fee02744b080df0926443418c89510cca10b41a6839c80fb00242f8807709ae012c291807d209a074c2a984b50755074e197851b03a6055a06fd22312c103664d4856d12dd034e693899080fb257c233895c80ef012c03b84c90012036403f908b01ea037c17980d30cba01f2003c0070299037e03f800715c50366322807780ee012c90f80df0096036403b91450466273c400873f026108ce2a983290a1e00242f8828d0d6a20143ce85230a7608cc546845b10ce1384541423388ce00bc27088668263194c194817905d644f43fc82850b32097c1798ff081bf012c03b921f0012012c06c807701be17c48a2850b114e148c32a813109c205e47184131809604c40a8823283a704140e942338b321eec56341318caa08cc25481310f6d08ce1198b3282631cf43fc40dfa43e148c8a2826480ef036402580df228a01dc2568131005e273c40081df8de20bac43141318096036406f9145095a01dc0a880090be2229c09881df0caa17bc55e817908b600120efc6b7158d04c61928b3715b605e4175834304c219545d58def1c620c1c0ef830481a7019c34d40778a46012c8a2850b00120364197815100ee42e4402879d0a761fec7d288a701a604c4886918f0f6217dc22d86c7005d04c60a8832f024a04a41058ff502a613d42798133026a04c43588c6481a7002402588a701b2037c8a2832f02a201dc29185f11522213c32889f5055a116c069830080ef142c5528a6b151e110422d8a8500fe13841d3807723a21004177860681bf036402580090a6e451419780df0db23814453852305be14dc36c836b00fe13848ee87c886d714dc36c85cd02f23f4471e42df8a6e1b642a98009051a3e04270802f04ca0ca42338aa3092629a2132caa10b562a3a119c7f9224a4afa06cc04b00120364286836b0a46487c0a882df04ca27d422d802f0ca208ca132c26516861adc56742658a46143432a874f04ca2b6a16fc5230a1a104c213913913ea2004402879905be2a641b98a64884f2a5c552856d14d5109623e821084cb1a9c911880d10261e5c3ce82650a750dae06c8413009600242a9836b0be2229c21284270bbe194c214c1791c7d109e59f86550e9e0bac0bc859905e6380a212c5230b5603621b5c0d90a1a104c00485230b562a844588a9513ea2004402879905bf1a943288264842344e43fd86a51a3e1d3206cc0c9009600248a280d90c2a487c0a8821105be2ca4595842515810b7e285874f01062b2206cc04b228a002406c8a89164e44f459440d98096002406c804b228a1d3c0a88599227a2b1a06cc523228a142c5468a8f01b2119c3fd880114fa1e843cc807f057a12ac0828a63258e0bcc441410983ee04143ab92c6810711f428f86550696488c3349073101a203c40981090f2e3fe43ce8491156a129c8a4811d010508465318a890ada2a42103c2eb0d3d0716175888880970594025846904220594004804b137a195426b8523038a277c28689e7139e1c94400845b0f3200bc03f84e1040e48dc8e8421182ca) (ReplayFast.packedGroup 6 0x91e082823a843f037c019851312f614643b3823b1006041439887ff02ae024419a8505125a073c3df40df801200cc32980df0212295a06fc033043e002431680b501bd08ee23e84cf0aad037e01986e30ca643743fd88010e221bc439681510012037c568421f8012194c4cf8109a1ba133c32540338066058410f81090066149c1d4822d805226a210fc009036600ca084c109006605844a641098212058401941098066269408487610de2269413a904d01bd071600481b382c22682074c65501bf133c39c404b89aa1d82019c0090066012c0d990e714b103160bc89d4809700cc074851b1f3e2c44082804b14ba037c4db404b8066012c0748ff701223e7c06280b500960d2401980e9038a3e7c3539223101a203c40888130e961cdc38c82b50872046c1458599141e0d34179823905fe455a062c5250d7209d44d28939103a0c9411d880d209a133c06241c5801203a47cf804b0a4a26845a28a59141602d414440c5845a031444440e98066012c0748f91020a06cc4d68a4e8367071402540e98012012c29286a7165e26845a28a590a2217e41238465069602d423e918f0ac23fac40688110eaa1c1c39b841d01d206cc10f41c5899e19540e240338096149401991631f3e01844f38a39039e25f411c80b5107a17dc205865b0a5a1eb2019c27512fa002457e8aef0cb62b942bd845f00650a2e32d91930bf2204401786f308d622aa030c00915f9012e00480610a360a2c1978f9f16220414158804b14222d2452f80b5058e1b5c702888b15b50b1e06f8b4a8563012c14bc15104b50a2e004806104ea2bf44be8b0522ba14bc7cf8b010a0a0224572825d88d612543cd40df899e037a12dc00922ea29640f6cad302c702d444540d9801218b44bc40618012018406c921f02c5059600489a314b6223456a80b50561058e8738b4881b3002457e83a91609018603080d9001209d42a9804b02c62d245088a5f166e2d2c70c85dd016a196c8368dc5005e0e1c6a141638012154c8ba91a7165e296450585f1245602d40498d0520da355206cc0610a0a09d42a98aef13ce208424a884480c3018406c816302ca45d40c5c74f15b50596004874f15a5058e13a82f302c638648ba865b0be22c8c59b8dc50caa0bac1c38ee682c7002413a8b2f168a11942f8922b13d90366004833504ea2bf45808aef1c1a196c2328ae51b8a00ce24a85f1006501864be804b801226a48ba89a08013059412e80d90316058c025815123023e7c168806100460024268829704b60b4402580610046147c28781ed051615b44a841ed85a2012c030802308fa147c00481ed12c10a5e168804b00c2008c268832d20ba0b640a891811f3e147c28780090a761edc3dc87fd0de2437495d87b1225d062e0b1804b1f3e09741688061004600240a8818b04b726542b689668317062c12e804b01b2054429c82d100c2008c28f850f08fa096c14587f7052e20343cb87fd058e193c82682f523823e8a163c491083e1aba14bc2d1009601848f58022851711f414d425b85a2012c03080230012253c15b825a8317012c7cf82d101b20184011851f0a1e0024268853b0f6a3e940c587f7257647ac4ca425d81b209740b1804b05a20a2c0308023001225fc2b6808f12c50a2e0b1804b1f3e0b4403080230a1e00244bf897512820d242b68963052e0a2a14dc6a521ba195c21f42978d4a4284328832a85170b440258061004611f42658f9f12ea0cd428f850f0d4a062c29d89530f6a1edc08a8a870f521ff430680910c9e48bc136c41b0d5d097606c816300963e7c16880610046147c287800912fe25ec4ba84cb08c21c9429d89530f6a3ee47d284f90dda3e2c3b8894081b3058c12e82d10012012c030802302a2036212ec2d112f9096e00482d112e1065612d8251127503be19a8fd68007045417887c50006214a047c335011e18240e883530dea3f8c0ca826d01ee0812004c6a901de09740048331052e0d5c14581d100c20b1a14bc25d01de0b4414d4219866a15c2077c2d104ba08640b280091f3e0cc417c8831052e03ba12ec2d105de08640b2816312a503e607c825d0c220c520c5c51f031502b605686c085f3058c4bd42ef8432012c1778275064e05947cf82d100c2008c28f850f0d4a135c24a86b30ff6200440287990f3a14ec077847d0b610bbe0b2821905a220c210cc2d105dd020e196825d0c22086404185b285df0bbc02581d1065a1aa42e0825d0c2208646a582f885df012c90f82d100c2008c28f8f9f0a160bf43fb846d09961c9429d82ef14b90bf61a8921f0756058c168806100460f2c168806111663e7c19682fd1f460e9a1e5c2b702a216621d5c16305a2018401182b702a225ba1d3c29712ad0c560418314873b169c16942dd85ba15ba0aac65d1c3a055217dc2fb210d0e3e216882f00210dce18592ac86d719a43378ab2862f16bc4504307870e00ba182c22501821824229908b0fe10bf6329864b139d0bbe3dc86f10caa1ce216fc38f001e0a0a168c5fd00950ac613082dd05610af680383130a990a0e23f82828053133c01442b186860ac2149c6b90bd90a1628982bc84c7144c89a422193722092041d2eb0105084618f863c83ef0d0445a41d389920f4a098c20d2049042618f887682033f243f340d3865e4172061c0bf21e102c63fb8a1c813b)) (q (ReplayFast.packedGroup 6 0x20e0048093010617c4915849d03c20cbc8568681031a3b6c2e281f0810700240ef80930be248ac1978083255607840c281f1049619fa0efc1df03d907c6004874f12d507b600486d92581077e0418033012612740f6851b03be2c420f6c009065e4aac5058553234e48ac2f88428810700cc049849d0c9a020c36c41e182a2024a0c2c009064e2824267864b20ad057e19381e106c5024e0d9809302be058408d415f82be061404981b302c20024019833d05d205a42788934830b06140b08092830b00240af809303660c9c4c786530a2a002435988070eca00cc04788291269057e04981b302be058e00486e30c5a267c19e82151f3e24d20afc0090dc618b44cf898f10761fec7d28009006634c419e90a11345024e00481b3064e194c0af800903660364329897902c6278c1758179012617c42678e031c62050c635817b81c600120b2c3270a2a177c8a1830304f5024e00489e3030a3a0c32e809302422baa049c5df012634120b1c033093a086206cc6e301b1044600487f4816f00244d0403380660444522816302ca3e448ba810514460d2c05b8a2082cb00cc0888a4502c628540b0893c82c70444522803302ca3e448ba810502c607b47c8810522ea29140a8817b03e107b64b0817b868e02da0b1c033022205940bd81ed148a058c53541f182c629b20f6d175065e29147028aa50dae0a2c5504165822200cc0b281ed03e2058428c8a4514f60d1c850880d0ffa07ec85c89bc83f70cd43a1815683e30444522803312a607be113896083db0444019817b02c2291453c417b82222914019895e82cb05940b0817b02ca04442978a45006607b4538915d1f3e02244578a7704ba29ba0f6ca4503da1f1c4de41ed8a2a291428c833502ae125408290b51f9629dc3cc85d910021aba0bdc16502222914019816114f10596088852f148a00cc4af89530646059449481ed12ae45748b1808912ba25542ed85bb02f608dc04886630e5e1f84317862a83db0444522803312be0c8c0b289290a2a20ac89c809110021ffc3cc8105209a3f2a0b2c111148a00cc4af8519066a3e7c0ab8957209a041428a86b3099e40ec1424111801200cc08880b11292002452c8651099e1a947dc85091a1a292c54380910a4e058451a81511452222c38684ab01a21e8c91787fd04d9046e00481fb12f10446019811103e207bc17a8d0d022a07b424e81650d02063410b8201023601ac45142019f72142454382f51a1a0454197849d0d0206341a38fa306220c4c91982991b320804013849d0d02063400480b50a4e222c56a8ac30fbe106c11f8ea6842f00244b589a3117a44ca0f8c1ed042e07c20f6c00903da2682088c151006608e410d8333022a099c178860d0c9e00cc10d8115066605947ed824706460442123c0090dba2bfc4bc8669242e3b7a11cc151036508860048a9c836700240d98060843700240e2c11f14e90596019816503de071410b88bf03e107160048165038a07c412d89a083df00244ad816314cd05960b2803303de08840a8821a8443047c199811504ce319c1788d2f0ac6087e6c28a86843700244f1897914ea08e40e78651236d07be019815100c221ec08f4165806605940f7821703e20d447d18009056e299a10bc16103f700243a0896a83df00241aa81fb03de054453a41fb866a045413382f10c1a3f6c16786f92366341a0b2c00902ca0a5c4d04165801205940d981f1801225e40b18aac82cb00cc0b241ef866a047c08a8a870e060bc40fd87c482cb0d5419a8061023e045413382f11fb6067a08fc00902c2256a08dc00915861f1c4ea40df8db617c424a8f9881b71494014403381b6058408d85190066036c06f833d0a4e00a4174835b04762b9c082851d1939046e06f803301b60c9c329811182c2046a06fc0df0752036c06f851900660cf4174835b04762b9c082851d0a09037e01980db02c200241ad82e90e9e1ef437e896a81b7044406d90e701bd044613a8033092a037c06d8111023e0c9c28983a902ca1b2411041658066037c06d8513075205944388a3a82cb037c06d8033023e09d424a85f1016a0b4208fc51310e20ea44bf411180660b1c06dc0df0222002413a80330be248ac19381ef065e12740f88151023e42b4340818d01b5047e28982170012047c4458a28823f0cbc13a849d243e1a040c692ab02ca391408f80c58012031210bc009016a487c4388a5a83e3487c08d41ef801212742f0922b0be20544340818d1db6046c06dc0cf01b603846ad8d09054633ba0c6c0092415046e004811b1345047e1a383270d4a047c13086710e5a3e9c38987170e2a1bac39b874b042e0aea088c00900660c9c329811102bf2bfc08dc5130d9104460198111001225e43298a3513c608e40e7914315d6146c1a380b50a4e144c267888b155a0d540f787130e6a057c10d811b031a091c28d815706161724166866505b21e4a0f7c4cf0a2611f40e78653064e1a94397879703e2455c3058fcb0922175c13c8405070a4a9c0f741118066037c19a82470221037e06f8289043e037c0198a37058e44f44d5421f81be087c144c2890065087e10f80b501be00cc13a84950be20b1c28282d19a663aec06e80e319f60a8c64942c78a320ac619a824702ad087e06f8033043e25047c89175020a21cc4a7421f81be00cc10f82899f22) (ReplayFast.packedGroup 6 0x8120a4c335036202ac101411b8d9e0cd40a48d150a860c4c1f040d1801219d200ec00901f2005402786cf1f3e033c2f8922b003e008c33d8533009e0d4493486a90d9e0cd402485f5003a0a0a03ccd3301a23aea024c04900f20c0207cc009002a013c3678f9f003e008c27080cf02a217c491581990b9e062416a80c70286069a067c0090bc217c491580f8802b013c367801f00460cd400a80e9021a033c05581b11fea079c09991091a9d033e00a801f1bea008a00ac009002a013c08d85f12456007c01184e102aa05443678335032e02040af82d9028204ec0ab815309ea142404d906f0156040c44b838f04e20ebc07b820902c613140678c4282c700244ad89491342268c35d896a82bf002400a804f0d9e007c01184e1010217c4915815502a2065c19a8d1506e20c4c0878c6e802b002402785f12456007c01184e102aa1b3c00a415b825204fc031815709ea1eca087c6390411005600a81510a620ec4156823309ea14045888141027e0dc4087844e82ab1b3c7cf80f88237002402786cf1f3e007c01183510bc217c4915815101f213842598083210503e60048393006217347b18f2f005e0ee41e88f4f24a63382024c3ad00f20122074c785066a055c0a984c303cd024e004895b1342098c4b540898012486a041c33509ea11fc0ad850280fb00244ad90dd1341013e027806f8a32007c6488022809f002403786dd009e01f402a808f24ce48ac2f8888080fb0024037804f12b626844d1852900fa05a4047898f12d6145484c407d801226844ad8979067a267c0b1898f0a2a095c266406f809e007c01184e71a61013e0378161001229d457e8f9f21ba200437887fb1f4a2bac03780550be248ac3c2801f0046013c36e8aff231e17dc04e835f15c1013e0048a750c0a027457084d9009d01be004895b001225244bc833b13420ba411e8ae680430ec403c802080670024943401f803e000c8c0803280070024001801f148a06cc0378d0d10f6058457589e30ab21944423912a80df007c52281b3000621ec08d4003803e29141998033093a074400181b3023601542b8818d0d021b7476f80e71eed0156004837a803f00cc041805500de00cc0418055065e3e4408681131c320dd400f851900fa462c0aa92610aa60a3432d834f0b9a02040de82f303a901f6019808300aa3e44710814120c9015602a807d0112058400f81ef12bd0226041837d006501f604180551f3e00cc00f907d14f20df44368a7a80ab007c041803300aa1f0403e8089067a058404940df8cd22a92049c95f12c2255c4328928811301f4019808300aa1f0400f8a71137a29ec4358a7880ab01f400f805501120584146895f12ae25744948955107609447d48630811341f44a98a7914e229dc4de8a6f04a60aa203ec055003e020c28c833502ae0414049807d02c225844ab8955067e0e1c288880880fb29c453d8a6f070e14441a5880880ab196c041404b849637ba00fc01f0066020c7c8810522ea0dd40a8823b0316488c407874b0de20ad407485988053093c0af401f8052007c019808300961f040b0833d0a3208ec62381050ff6201c0ab8fa50eca0cd4190807c809700cc04187c10a4e058411640298052020c02586530a323eac911880f0de219a426482068097007c04180290096194c19380330f82146415889e90476415c082880110061ffc39f87310122078a025c03301061f040c2897e805300cc041801f0f822c14293834b160a19a424a84cf05d645ba00fc0550096007c3a7852702c200a44b84055803e012c1b5849d0d02037a00fc0830096015400f8519067a0ba43a0823b15ce1664082816104a2055c19a892a803f020c0258055092a0c9c019823b099e144c82b874f020a200c4b185990ffe1cc400f8091139a094c2ed81f304fa47343c9405580aa1d3c0b0896e80ab1d3c558404b8112012c07c816100aa089c4d340558112012c32980f902c20cf41748055204e089c49d40f98106022402586db092a03e458181858a2621c207cc0f909a6151c01740f98a320ac489e89e8809703e40448527009600a40b089a6821319542678f8502823c1a025c0f900aa0cf429382e9063e022432a84cf00520654025836280ab022401983530106146419a81d102ae041432a805504be0c7436d844280ab0cf4174831f0caa0a1c39e875f00a903e658080890106195426786db160a17c47c284d30fb102260c280f90112020c0848653064e146411d9057020a200440187ff02ae1cfc3988091066a078c4f24109821203e20e2c5270d4a144c38041098ca6042207cc0f9030b058404440f981062c040448033003e279c12985190be212540aa867e8113024c07c8089030a0cf4174821525862b9a0c2c33d126e0ba42b340898106024c07c89a512720ba419e843b0ec21bc4044859521f2132433288508113020c04980f9134a24e4128852f00660d4c28c81551fda05e42e691f91faa02249648dea81f325f44bd913d1259024e0418033003f127419a801f0f0a16cc00b80f881070024041818514ce19bc04980330a4e0d0c10d832f215a41749158a9f05b2133c8b741858012020c0a88a750106047a049c0090106256c54d8033012616f40c28a6705ca1a820c2c009153616f4267862d0582271436c8009153a48ac85c88010de24962049c009038a)))) (q (q (q (ReplayFast.packedGroup 6 0x3ee4011812d1fb613d4279812b0156131c0318144858f0b940fc42c18df2421a15dc15f031e07e2158c59d0c3e18843148f868553058c2ec81688547370c0ae8d5281af035c31d42998c76417c320410f8fe6043a14bc3cd005d0a3618591f0851704dc2a74289867a0c8c7dd419b80ea066a143c0a90bd610f2142c3f509fd0026004889a8507002444c403f801200fa13cc0090dc100c6004803084e7002494f426f801218b2136c00924550976004925084b700248d342538012499a127c0092395091e0048aca847300244b5423380122522116c009136508a60048a588437002423842198012243210bc009133d08560048b44841b00245974209801225e2103c009131d081600484768407002451442018012299a0fdc009158507e60048aac83e7002456941f180122b520f7c009140107b60048af283cf002459c41e380122cea0f0c0091679077e0048aea83af002457041d580122bea0e9c009138907460048a8a837b00244ad41b380122a4a0d8c00914e9069e0048934833300244ea41978012282a0cac00913f1062e00489e2831300245044185801211d20b8c00908dd05a60048a4a82cf002452841638012295a0afc009146905560048b2c829b002458d414980122bfa098c009168d04a60048b30824b00245a441178012268a089c00914b502860048a0c81030204004915f153502060048a9b0a32020436a8f9115423244551810510e62a52040c08114ee00245508a9b0a3238cc4e3833d2172045c403408194ee05844ae400f8db63e4436c400d8a323ee40244007800e0034572400780fe001c079400d80122bf428c83b701422bbc86c89e7001a0e4c1c380811602457c85a8c91001d02861db800d102d020630a845d0bba154c78d400f95ee049436d400d80122bf4007800d010225f410581130ffd02060408af70192007a040c00915fa146429585410012137c57e404f9f72013a003c0070012196c57e400780122b940608a3915fa14b407a8007025202846e28081203249c42f88495060104a60048ae515fa137c2f8849515ee16fc0928b010b9a0904764400780122b940608a3915fa03d4059800709be2bdc2df888b024a2ac458085cd05e209046378eb5191a2c241e28eac800f002405f808502e22b940608a3915fa14b40508007028e2bbc6e282f1070e2ac48b584d90fa104960048afd0ad22bbc32d8ae5099e04a458286690a22443440687971072049453c41298012127457e90b5224e1b4427186051c4a4a2418b9066824b00245228afc823f1aac35680188207160c2e340f980c60ed2068c447096102760048a9d041a04c41738a0a812701fc2e64083810200ba03ec009138a4374505404980de005e00a8017010601f40048e010be248ac0244083801248ac2f8807d002e0054678801d1c36391c0db8021067a03440bc811e80fb007c0118017002a1b8c36e86370f9e386c17b81028053038c75d4017801200a400b814300fa0b6400a85f12456020c0498f8f1f0a03e404e89ef1502261458d8b1d049e0cfc573409d87b23dd2049c0830052007c01184e905ed020e014801f00461fcc17b40178012005c03e80150be248ac7c78cf1005e0f5c0df86e6802f002400f802300fa00a400a85f124560bdc36e8167002e324c7648cf91d7501f60048083002a17c4915807d1a4601260248e4680fb002491585f10106007c0118029002a3e3c004922b0be2138416c807d19e204ac0a38e1d0bc501f6678807d01c63dd2041c029003e008c36e808309c204dc09e82f702ce19ec34181e70b92055a041c02905b2007c01186dd09c2020c37180930a66027422c84bb0801027600f80230dba1b8c302809c823700244f18afd15d61f1c51a407d8012256c4bc884d126a268403e896b067a1a94400880715ce098439f87588127007c01184e1028e04140498161001229d457e82631559020e004922b0be2005404140298052043e00e8076805300a400a8d230207002400e85f12456380c024c02102c21a1408f40298012012400f8023002a17c491587f324ce00a46508f0107ba3bda024c009003e008c00a84e10296053409592670be248ac65080491e0103e6004889081a300244e28ae7141500a60048ae113de2a044c28b1b15720cf401440cf8012278c4bc8ae115fa3b4c5754083803e008c0b380170d061312040c89f03a6020430b83d11e4902061ee91e480ef00242f8889c809306fc70e8e02804300244f1817914e9005e00b80090e8d007600482ed2431005e0048979126a08dc4a44015809e1b3c00f8023066a00540e8834f02a2140c3d7809b085a1cec02780150c9a38840a88335069e07443678f9f003e008c26f84e10282033c02c81570db20c7427b801d04e6005c114865f106500762aa855d04dd005600f80231eda013c3678f9f003e008c00a80f9003a00841c981510b9e0624040804900ee0dc2040c01f004602040a4810d024a051a024c021009e007c011801d1f3e03440a880150b9e03e48ee86cf0726012403bc2d502520ec424c84f5162204f403b40498d9e05442e78189066a3454189810f018d0086004801d01f2005402786cf1f3e007c011833502a249e48ee85cf0732062491580d1009242ec18883130406026c010838e8093046c367833506ca01240418149021a04940eb810303f2) (ReplayFast.packedGroup 6 0x2d40af833d018b144c26640b5816a0314044913d0459031690f8008816b044c05a815f05d21b7408985290ca609d400b85130ece357443880c50ff6080c0b3822d1f4a04ac71980a5066a17c46d784f509e6054c783866502821302062c15f05d2044c1a5865316c502d60a8925f040502761548228811317f43678089065a005400f8115150e3ee40a882f50046026c27b805f085a00441f4814502b601747ed826b20c210c2044c2bd25520052043cc8b0465020619183290315012e0628200801707cc005811100960bd46458229047e0bd4645811500d647da025c00b01920054110819702f2092c088832f255617c41368dee801700240f980b70016018402586dd01020ce47e48fb9150e065c27984f7012a027c190875d0f4212ac0f1805f002218141d8844e8103002c03081f305c602dc004822105ee0274040874f03c5020610684ad0be209b40a685bf070e3c0470f8ee68097002c05b80090096213c03082291f92065c11b8fb909e6343410681f3049e0b8404082b70cf2078c1bb84e1029a04641c38e4c8103018409285290cd616b46d7404b801602dc004804b03c6018404481f301020494294822104c2018418f83390cd636bc1a2880d101e205439e874b0eca0acc1b1820f0452221c0cb826d03b90206299870f045201840f982f706f1012e0f9874f0441002e05b81f30bfa065c02582210016078c04082b503e5002e0f980b700960024043880f001644cc1a4400b83e6002c332866b024a0d4420a400b844207cc2fe8197001602063a4873d0101002e00581f2810f07cc05b804b044217f40cb873f010309b43fc400b85ba002a025d2a91f460d2419b85290cd61af44078ff90956078c17a886e8017213c11440098012085c137800b010e0bd41b38081042a194c00a92ab031209cc2f8804a810f002402a82168013085400582d90012020417a8fc9103e2a1c0ea818904b60244623824903e9002600582d9016a033c10a86570a260c9c004808704c209d400582d9228a09cc12d827a8017002c02a821701a6020400581d510de041c0f340d3801602d60ea821506461a9400480870672098416d80cf031202d43fd8801100e1cfc3b282110ea2195c0ee40cf842a002404380a5066a0b440a9400b882e002c0f3801f019e002404381310016079c0698215106a451408e40d3842a04c400581e70012021c0ea832301a6058c2fe8189070620d40408d0d0239034e098800b03ce07542928009010e19c46d7880d0ffa08544438189016a20d4040881f0239002e00480870262002c4378081251a02d686e82148017002c10b816302c2034c0ea400b8016046c05a82168237002c0598131042a17f40c48329039e1a9c0048087023617dc68d811d22721fec7aa886f0101046e2fe81890012021c449918e81b312fc05540cf8bfa0622005c009010e04c436c826f042e17f40c481f70e6e204489940098012002c06c80cf0091036600580090259002e004800b019f0d3468a400b80120754371810702fa079c04084e905d201da004c0cf03aa002c06c82170dbe0bc401980090492221c0c440d9801609e4067c8570017002c17981d48017002c1ad82f10091002e1ad82f10dc613a400581e68007142427984f500c2082428d81df00920c740018115012207b402f82cd0ca2033c05584bf099213840eb845f070e16fc9178894819f000c0f68209063a024428d80d909ee046c3cf80ce85df0bc4096428b80ea0a2a15fc2bf06060bfc1898cb8804f009c177861b0c323af21b2c555086d0d7e0e9913903a1037e06f8a9686af3b1430c8ec68573115c70d822b8572480c0d0822a8077060c32e803b01e90cfe179833e86930d2436b86d516950d2609286d304290d1e0da81b91dc90cfe1a98d148657145c2058394864b05840ef431d81922a1c0244319a0ce420218bcee31dd60efc64d43158dba09b42f442b98572396a03bc6dd00ed0c4e18183c319a90c0e15f82ff07b20f0465d42ff87ba0f6c33042bf878e3edc1ef83c91e7908ee26e8e2a84630ff4017823b04620afc1dd42fd8962394212bc5130e3508ee118823b07a20ee465d423b99560f14786421982be07b415b81f882ab0cf41a3815e823b04740b0821702aa041c59341559eda055208ec1551eda05545768b33164e45d47c888751669041e083852706b6047452290d9010217c410c84e3163e08ec2b48b3284771954267847d082614441c385530af620e45fd8f351e3e11cc3ca42198a3216e208ec107148a4364191808105d215a42a98653067a17c423e84cf15ce08ec2898c47038a041440087ff0f321bc424886a30cba09244fd841b021306e471f4107867a0d6c3718215001634345438fc902aa02440c48865105604c4805816280170854191835b0dc6086404082e90ca601dc2f8847d099e08ec3de8513188e041c0e281091f0a199c33688010d8204ec3cc81551b8e12442048407023a002a10bc2170a32007c6488318849b095c126818a85f33b549098ecc85270a4c1b58af885df3b5c3138f7085cf194428992bc85a3041413142cf8a2e44da041c403010506f605b8513002a069c0de82391aba045c90f913d042d099e10b80b70bb2081a0bec267150e04547e4833302f90b1e17682c6859b0bb416c801d05ca07e4096c267003e0454199925d150e)) (q (ReplayFast.packedGroup 6 0x56c08b80228137016c0168de100e203346ef839b0002379c04d85810d2e40146f740cd9be6016c0168de100a2023c6f780cd019209b417a86dd0dc61b0c30a8ded000a165c103904b040903360bd8086811f162c802405b80a200046f38df105921dec34886890dfe377c6f7800500b6023c0718086811f032403985f100560a546af405b805a37846f880011bce1a346f48005093e0b243448def0afe1dd43c7839b00b6008c064882700860e64209820880b714ac083402d80020e6c038838507f5000604784e3011e00046f183ed18b600140168de906de442c0e38ddf00b63444066816280b7431c1618b0906a6001425181eb1a16002431f8367033e1b72000c0d31bc20014016839b0462056401c800119ea03ac0a1813f1bbe0b340448d27211100060168de90842016c2518d0b0001016e0168de919e61da48148593011e372402d820282b3138404740d3811e0fcc62d83e51bc601440168de90b26001427080d30282357c071802b02b1034e0028de91bbe1a3c34a8df31be237bc3ea87c31a16034a08cc7f105a5023e0168de9011e316c67c8004811f00b46f480051fd212dc6f08de3211a37946f786871be100b60168c5b07ee023c6f180050e46112c6f0402d800a023c6f18d7b09c6023c6f18d7b07e23784016805100e2038c04380f30232056603984fb0ded04662cb859f1bda128c6e440db8e420642047c3eb011e316c06d8004811f13f400283eb011e316c06dc3b30ed63782047c3eb0b4a421c0a181191bdd01563718df2802b03141ad820d00aa07ec00a8fc9064a021a00ac1d10ca60b8c19a80151c660294284887e80ab03141068055010e0cf40478887047a05a2047c055010e0cd405281590a123f2426681d080ab0c8c1ad80c9059a01540b48791048501561ad808f00a9031610089c1032a07344d780c5023a0ea47b680db13fd07360ca8a45032a073408e87c113fe27047b680da839b07dc4ff81cf039907de0fb8201948a06520e7c1cf101907de4fe81950a5e0bb40fb89c10ca6473c93d84e305ad07de0e787ec818b0654122833b148a270406289fc839f1ff40ca8a4510b6415c4fe40db81b627da0e6c19522263db44fb41cb9fa23d9a0d1c519003e43a401140d99616062c0af81cf01b104f667283b31af63ccc7a88d8d218e068a06cc18b03be177c43c919c801b0364006813d1f2106e642f86cc831f12dc0ee8f1e82cb14b4228400d81b2003409e851902ae0c2c3ff8143012a42a414540d980960bc4179804f00fe005a03ec36505a9013e02582f305e2013c3f984e902861fac18a404f8fd6012c17881431fa217c41368f7b1bee112c7a58f290e463d72025c1430096021c03f804f01120bd469185f104da3f443f58f7b097238c473d81a11d81013e02580870bfa012c043807f009e030409b884f0062173437182a2809f012c043807f05b201c4027818903f2062c0af82bb0102073c11a8fd103961c9c39981f7043a17dc0598fa506821a9489987510292097c29a839f08aa1044145404f8096021c03f82d900e20cf40bb80d900fa013a06cc257045101f60bb818f067a478c371861500160c8c1b187630e523f440e5404f84ae07ca025c04b02e201f2025c04b01920364027407d80960bda027c0c90006013a025c0c900960b6404482f502ca092c12c823f03a60024005822d064e194c03e88010e7e1bc494581b90d3a19ac33780a10efa07ba03ec08900f9059617a8089026e04f49638d270be209b484488411a65012e06c808703f2022417a8199009608041258165001244f40f94165810e0bd41008089033204f416c86150016194c0b28d2703f5036609e814306b6021c18e81cd003e3ee401184f509e605c402f80d884130edc10d4205876e0812103c3b70745080e1db83a0805f0f5401741f5879200ba0f3c3c1005d07761de802e83af0f640174001878600020bec59f02f9075608082ee839b0d6c024404f9c66013a0dec2710901040e2d38102834f032402440ef814a03ba0c4c00712f905ce09c8564823f047c0b9417d80b60e940c840af8da202ba0bbc249047a08b20b8c17105ea34541998a87022a05c417a8cea82e3032408a914102c2000a0b1c0f3010d0536158861f029a0d5a0adc5490475053630f861d0c463b3a098c231089a18fa068c5a501a20ed2055c0ab005d04b60ce811b8b9a08c201fc5fd010d00060b8803f0f1a00042b94119827e0a7c13640b5816a08a208bc285073202de05380f481570c5c0e68c97078a3b8204dc401057e00ba043c08705de0462043c0b7010e082411c8339022e144c3a08651188e008c4008803100e14cc3cc87870eca026c08c805f022a3ee46868a8709ea081c048859b005e138425f80ab0642069a04dc087041202dc08b82390e82008c29982cd0232017c08a8fb91a1a2a1c27a82070bbe069c900809b015612fc264826505cd021e08b811b0da608e41a180b70d4a0464199808905ea045468681a7010e2a1c13383292172073c04881768237045c08c82f506d9045e08b812d0235021e0438118825b02dc29482391efe20343fe90b90112069a08dc1170a5202dc11c82090c1e3dfa08cc04902a206f2056c10b061e02b2089c7a51cb504463148f8c820f42a425e40d38c760022067c0b504ea005c06785fd0459033e05a815f0492) (ReplayFast.packedGroup 6 0xe02480c9065e00a40018023009609b42f8905d00f2324c75d805d01ba41bc67d404b809200a401182f304da17c40258c928093032402440038192000a014c06f004602240b8826d0be200a2037c0c900dd005e00b815104ee075400640778dbe07d4069401780ee02d413685f100ee021c011801705e60d340958c93028a09b42f8808700460da40a780d519f501de00b82f302561c240a2814f01e9005e02485fd04ee1b7403b82f10be2005c1368cf11dba07d415c81b70fba3854723407783aa043a006c00d003a01da067c6e300421b7205ec5cb05aa0e7205acd97009102c60bd80b4812b33147a3817b19f23d4486b8091808603d2045c3070251020e31d811c80c3065c11b82288093000c024403b8122007c010d21f0bfa0084041819f06aa00ec1768311150e3ee482d925d041613d40308df881071814045863b010614d48fc85fd0042024419980fb012a156c427821e812b0404010408b8bfa0084302853501220ccc04a8c6701c617540ec808b219502562ad917d0be6102c3eb851b02dd020e2fe853501220d54362855b22fa478466c85f30b46102c28d811e8077487c04881ed0c0a00840808fb903f2223c94440218bfa00ec048921f01060c142b480210be209b4040833d012a02c40e980c50a4e144c23e84cf05d20a6c77b40b18be209b405e80b1036207440e2882b08323aea05ec2e9019e08dc74b409583de06cc0b382e9034d020e027826d0bfa02442f880f5013e060c30283050f960c02027c07f009d01867dc850909ee13cc5438095066604cc360813b026e024409780f300ca152c03085510c0a113c1da85c3010610d414c40618bfa00ec04881870542193c37c871f08b2055406c81770431014621a8130807700ec2fe8050807700ec028c091003d00ee01d921f00c100ee04881e3032e18540058249032e0404110803b02f20142048c6150122477c0054091820e02f4001810d0121041624b8491020a13bc430815281231944199810b03be14541bb8a871f9212b426480910102062c18390570bbe200440187990f0e1244277842e821b0cf405e8fc9017a043429983771f721324284890f05ce291c0bb410d85b221ba083d225017b487c8ef82f704da094c2f880491d2e041c19181c7188e200437880bd095a1fac43440bda2c61b040f28f9f021a02f40d84107820e458c36081e51f3e043405e8020820f12b408381111dcd071e13685f11d2e073428981f7095a1fac7e881c683ef3e7c1248198839b17c41368e9721ba098c40081050e7e1bc4360928b095a1fac87041b1816208dc0e94161813203d2001c08702e202240b08002835f0c7c193806082bf06bc0e640218316057c11a81b10042000470d8e831a46385432b84c483eb093400441eb83d607d47a687231ebd07d67f481dd1e7d07ae7968f0f096e3c6a0c9c1931999079e0f38c76839f073c74f40b5816a3c8a0e6c1cd1e35079e7348d951cdd064e0c98f1c839f32246ca8eaa839b3cfc6ca8cca838f194c42441b9818a277a0d7c1af0e4635ec65641af9e1e0ecc65e41a78a2608dc4874195861a0c248f4822f0f9a22920c9cd9507663d020c8cd951b7105ee0bd87231af632d20bdccc507663c5202dc05b1e86333c6ca8f1e822f35240ae811682eb3d7c1d98cdc82d33fa47d98cca828f14a40a3415b8766179c7934159a49e0a7c37c85ca829701a405d810d0021016e02d8f111af632c202dc3b300b5051e171866b13e504660dc86ca822f3d6c79f806d1b7d04466e28d2501e9041e18381de81cf05dc0af82350315038e1a980c1044a182423c8193251205d2070c169046e0052069c55304b63b52068c3511fbd033677a8ee303ba3baa05accd31b2a3d1a04dc06901a1023e3138110808f4044866903701e9005600a81de8007000c043402b84fa35d2011c02b011e011c04d81150045026e023809b069e3e8c07380e11a2a09b42f8804b199d026e0a88046811f08fc023824b011208b41a7832f02a22c447d18197215a066428481d31aba0282015c2590011008e11f802a803f007c011407399661c8c66140719e423d146ca8cd080b733043918cce808f032412a80038006069a016cde5023100ae05a80b08007000c7dc40018002379c02d8c5b005a011c6f480011bce01c46f886891bde1a446ef802b1bc60f9c6f080731ba2000402d814680e700046f380711be21a446ef81330916357a015c05b0056316a038c05b18b601c40158de280e3011c6f480011bce0f9c6f08073008e0e346f4404780b600046f385b70d321a346ef8df1008e00046f3868d1be21a4c6f785b700b6023c1ff405b80b601c41fa8de90002379c0068d0e80e300046f3805b00e20fbc6f486931bde1a646ef8de1091637446af40719bc200046f3807100e712246f740718002016c1fc8071001a377a038c57f0002379c34890051be1016e0008de700b6378c0f3800480b700140008de7052e075c6f08d811bd1014600084cf1bcd011e3b7910a805b179c002402b8002379c0fa80710002379c02d802b093a12846c182cb1b92442c0d785a31bbe00b41628d5f091a37ba015c05b00a2001402382cb1b9206bc2cf8ddf040e00b43bd8d5f0dfe00ac0718072808f01c4000814b028e00b602d802d1bc200046f3804702661c146c18def0942026c3498de90b02))) (q (q (ReplayFast.packedGroup 6 0x32f40f48c6080a70684630400f80a6114c0798de5027e003a029c053017603042fe808b0172113c28080bf0f02050c09c85cd218637e403588ac817f044408d40b9806201640ce808b017e436c007c0530062003c8628156811702fc029803100b2022c28080fd05fa113a045c03100b204fc374812c80db0234045800302723f1408d87ab00d9023631c808b000600c409a81391f8a08c4036851d0dc9022e045801f00f3022c03c905b018e0ed203cc00301aa3f1431c80590462038403a808b008e014c01880b906ca031c33e80790ac6285c3c08521011a047a063c5fd0dc902e603a813f0286022c31a86390062038c05c92770bfa017c0ab80c70dca03ac1058195033502e603d8075053e43ac0ff80f71a5e18342da8311030202e403540e38bfa285a070c075027e050c023803b0b0a1f0c2f88dd30df219640fe8dcf0662460c169884f06b1033e06780e11fd21c8c7a740e19e2212dc79740dd9d3e3a8c25b8e9c81b3314c6278fe918a9035606885fd0aa5034e75581dd1d3d0346001804f003d033e7b1818f1e85030e7a28f6503ba3c8205ac655060e3c7a057c76d1dc1029e31c87e2814b37dc24280f2805709fc01540a1860e0472000c2cf000102760d18000812705940004091a0360002047c0af0001022e7b6800081130cac000408786320002040c3a90001004e009800080f305cc0004077a2ca0002037ca450001019e85a800080c341d4000405f8ffe000202ecfab000101563a2800080a714f4000404f89be0002026c52d0001012e2718000808f1b44000403f8a5e000201dc6d7000100ce2a28000806314fc00040278a320002010c5170001007617c808f0fca3d9a00dc5e71ef1005600b80630029005e0009069001a404c00a80eb219245e200ac0010a2e4044075880a801b000428b838b101603ac0234009801200346688fe919c500367d983b31ec900267988cb319f23c82003d1190001000e83280018006021c2b48003010e17f4003855304b6000441b800703ea000600380011f4604541a8800f255100060018007010e4514044855304b60cbc00085f104da3b447c492ab021100060018087001a005419f800105e217f400386e303ea00ca000c00d0006021c0808007001a000400a833f0dc6040c004801d1d36381c0db8ca2802b00340a8800700061b8c0008103001200342d38b092366171c1418da90b02015464a8eb11d5206ec0268e9b05863b7a006c00109724654001816280030004004c0070006024c0434001800e0024001808700020054010801701ea0d740548627003631f40d0800c8043001c00482410042009c63e81a118d2160c8188ce70c42332a013c021000e000c043825b01de001c04e40158002001c00481c1036e06ac00a80270c36189c00280070b0640c473b40278042001c7428e631bae1b8c04482f51c35005600081ab036e001c0048003010e005c07a835d0152189c00d8dd68003001c0018087002a08ac37191450001006e0039246800300840018087002a000407a8027034a006c72a40278042006c6474021800e1eac85b401b800e000c04380a504b5005600385cd0006021c2c180172062171c3d585a30b4a005407a919b24e2006c18d86d901a21b8a00dc003010e001c00480270276138404482f1019e044c6d48eb1094a091a00ac003000e160c2e380870b9a005c3d580151c361dcc12d801b1daa0bd4371401583b6001c2c185c70b4a168c0018087002e1eac00480890dc6005418d838900a600842ec8ed4804303a40f1401781ea02a48cd400d98d206ac6eb40078006021c01080068017416c43e80bb1085001e0038031002e02240018087228a1854005803b0ff6200c4028fa50f0e1e24006403ba1ba0d7a00bc0891171003600380310112005c0018087228a0cbc30a800b221a44cc0c6819903f612b428986510bbe0c1c0064017800e00c40018087228a185400581f10112012c3fd880110061e843cc8787095607840018087228a04a428a832f011212b4050808b0bbe1944006c7eb0209001e0a8803b0006021c003800d01e9001e01f8007031600ec0a4834b0006062404380a703be005c43281ec800f000c04385fd0076001c1ad80310dba02841248003010e0404019404580ce0112003c35b0d721b74027863f0c8217dc2eb800705221fea028c64101e6014407a404f86b61ae4027800d8006021c01881010019013e00180870bfa00c408086dd01ea027c590803304da17c467881b71c8d001e1ad800706461caa025c0a1227204a2018c05f00ba000c36e80870bfa01dc16381f500963afc74d85cd0062013c09e405f80ba000c36e80870bfa213c16382ad00c23afc74d82f7009e017c03780c302c101be16386dd000e020403780790456115c28a919b0512108c67e407984ba04a4070814703f501be00381f90292077c908818a80bb000c36e80870bfa06343408edf00ba01860018087109e039a02ec18d0006021c36e86811dbe17f40fa404b8c2602ec16f40078006021c0038125067a012c11081af00ba002c0f985fd032e09440a3405d8006012c1108125010e001c02e85fd002e078c18280610bc9017600180870bfa15a403b404b8006021c080800300161854043881f1f9201da01fc003007d012686b803d807a0242014d10524de1902011c72318a1) (ReplayFast.packedGroup 6 0x10348618780806f03ac0da80388023012c0084031807a38aa008c0f301ea011411880a3051e052c0a2400d800e017400a804f009615542a8800d01ea03cc0288031008e0d940088045006e44da008c1110b0e0a3c416863a801b1544003805d002a0004025804f027e04e407c800d01ba00440308065096e1a3c78a8f13008e0d92032c0650b1a0d1c70740658aaa024479780650b1218ec32087cd06e6183424a4065836a383a030cee5096e3b82008c0af06c212dc7724007802a0174027804b002204fc09c8006808312547088ee7036a3a92008c04b009e02940248015000200bc0298011017a022c030401180960124000804f014a00bc00a805301ea03cc0428127024600440208061838206d462f405d80961734013c04b004e044402180b6804f0054000804b004e04fc09c805d01d6017a02ecfd11b6a05746a04027809e012c11887f105010056025814301e6002408880150b9a08c4226804d001e009a02bc665011e0a4a00ac04b02860024088804500de0052022c0f304620144226803580da18ea00ac04b001204440a1804f014a005401a817a802b01b40bd400982821b02000c3850012000402b804b009e002400a8fe90e460e1402c804503d608c4756814300ea04fc03d86271dda02ec08e83610122123c0da81a905d6033c70b8e7114e21be42c68dda808b015c025804f001200541d98723070a018407a804502823134034806505ea0172034c3850082364c247805a80cb01140a0804b0e460024027801500ae01841d9838500d606e402e82c11d41011602b804b0e4600240278015070a018401783b3193201140da8c60808b015c02587230012013c00a8069070a01840178627023a02441d98c9906c22ba407a80f3010a0104032814518a202243a982a7008a31d2044c04b0e460024027801500ae018407980f5010a01a41c2802f0c4e047404883b319320d84574804100ca022c05e4083a09e05ea032c0b300ca0044091888b0ea501860a1813900c236846d681b5035236241bf8d9c80c3012c0a18061027e013c041857f249e022404a804b0286173409c813f009e001e003808100f9001e1b98006812b298c3a982e90caa3bc2044c2a5097245f404440838096050c03085cd0272013c2e582d5017a16842d3808f0106022604482ab054e39ca044ca3d1cbd020e3a98ac91582089c56340698096006c7578143027e04e47778d7300c20d8424782e51ea61d4c2bf80bc80af012c0278009002a1c8c20f8421003633fc09c80eb1b7605746a24015870a029482d8001219218ec0a680a08013012c7f483b3070a016402780c90106104c010801501ea03cc04480a50fe201a486483b5033a323463d809919be16442d7821301fe188400480d9030a0abc02b80db0f15022600a804b07661c8c1c2808900b602542478c4c812b012c00a83850112016c04183b30e46050464c8385046215f403b80a70d1601ca044c015070a08c404180f501523f9403b40158106012c1c2804f0029021e6fb90c90c7d020e025806d1fd20ecc1c2804f01063394052817a8107012c036804f0106021c07c86010f55021e7f487231ea1020e025806d009e029453f808680bb03cc025801d0036107c02e8231089a0004041405d80961c8c0278035014a0252013c0270065014e029872307663262029cc971af63b8201ac04b00620164079809b00960124079904f0036007401780350e4635ec65785d10b2e014c62f816b0af2173417d803b00b612540da81a1047a325c63985fb2332190c0394053a4e203d201ac049005e03d401a8ca5036e49c47044035809200bc07a904f003615dc1d9841f197e17342f8805b00a6035c0358c6102da00d43e986ef0caa05fa029c5a718ea49c4029402f805e1c8c1d98c86805f32146bd8e9c803b012c30a801d005e173400d86230c4e05346468d7b214a3ab2017c01d00ba0534079844d0462012c6c8805d029a007407984a306b90076021802f009601740f5814d00c6432400e803100b2111202ec61500961732017c02f0087012c006cd25015a0032017c04b203e053401786270c462f54751801d0e4600c40218eac805f012c80f814d00b200bc3128143027236f40ae87770946351a021c063088a4322017c14d0172018c864801d0062111200dc02f003603040af402f803600bc65e8ccb096e3372017c02f19f235ec7a6402f9ebe139479f401b805e006c0b48174805f006c02e8043005e332c14b8cd7006233b2017c01b00ba010c01783b31eb600c47b7405d96be0ecc60b404380ba072404d804318ae0574624404380ba026c00d83b3099216941cd81168037022406980d5018e048400080430196435c00d40cb8002102c01084b1019503566158bf70b0206b2063c0c701a63c6c0ad804f01a63c6c0448f2d090a350c0ad81c902ba36da063c0d30112031c70f801b80363d7a069c089195a3374060c581072216041cb812081130304656808919ae075c6654089818e034c2578b5f0111034e5af80cb10310306060838101a636440df8e2e81a733e40638c1701a612bc04440d3818e305c065c1210112010c71585550aa2032c24140c7809e2062060ccf91e3502fe0318016817702ec25b8fe91ad902ee6b887231add01c6038807380e60ecc6bd8f128173034c75a408b9b22160c118406b990e)) (q (ReplayFast.packedGroup 5 0xc027801f0096013c004801b002a002c08881430122000400280070042003403e8efb0cee00ba006c011019e1a547b34007800a012c027800900360054005811100f601d409f81390286000403384f51bf2003400382c1004a0042003c03f10ba004c003830b06220462009c6410c7e174c00981ff0b1217fc00c80c30c920a72012c2c10b1a40141e780c2801b0a7c0ac86411ba6009414687da800b006c025800b022200240a1807b00ea00040278029001a0014040807d1eee17c40138efa8037012c00581110012050c03a813f0002013c023801b01d600b42f8800d044600c401c802b01be009c3288ef6804f1a2c0da8eba801b024400680268063088c03e80391df206d475e40278be2009c00880cf06c21252016c0090036002c025808d008e04440a1809100f601d409f8001009e008414f802d001a009c008863b019e004c34a80c30eee0d942d488f4805b0a7c0038e0104d20092009c0130021008609c81430002012c02786f9058203e484d80270022030c1b0829301ca066c169401b801204fc02f40138d16033a005c00900ea012c0278016801303d400d80a300960084079805900260134005840b0296141c07f80090289004e025800100263644024802380620012009c04b003608c403b904f0025006e025804f02220114052801b0582016a00dc0230c9e012c088804f008a029401680f5000202c401d8639092a006c2fe809f164200140f48651018a02d44e44023809e012c0888045014a02c4027804b0222011405280010076011c82786390326006c2e885750096013c052802d01e6000403e80710d1602ac09d82f100460a4c8ca823d01da079a018c7ef191206fc75a402f9e723d5c3918f74805700ac6b54023804636cc0c88c528047008c6bd83b31b61008e0118c4e80230044066402d805e073a013c0b901ba1c8c7f48eac802b018c043401180c21c8c7f48eec800f0a7414f83311c010006025804f0002005400380270092029402e8091002204fc09c84b907c600c401682ed1d1e36ac7708e5d047a0abc252817c805b00b42d0805680630124774803106c23a9a018c091005a168c73681a91d4d00b62e590870b06493c0204011802a0174048804b009e009c0528049000e00bc029836100220f8c03940118106015a006c0bf219200d40434007800e005402e8001009e012c0068031002204fc09c802d01ba018401984f509ee430c04987808067012c0278031002204e4016813f009a00c402c8033006e023431d803d01d601440de907f0e161e02028c0970f9a389c169403d806603c422484a30a0e425c1694037850e37ec01b80550a02) (q (ReplayFast.packedGroup 2 0x142e6804b1fa2001c00080d0800f012c003804f199200243f88e7503563ad2004c04b000e08c46c88022800f04e40688007000a000c03f8075009e005c00490c9001d0026003807f0006013c03a801700f200140a185cd0086000405c801103863c6400e80a0800f0274001807f000200142e681ca800b) (ReplayFast.packedGroup 0 0x30096)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30655 : (runProg 6 (evenMask 217) (s30655,get4 s30655 0) p30655).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6391 := (m.poolC false [17, 57] [60] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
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
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h42 h60 h64 h76 h78 h79 h80 h84 h88 h103 h104 h106 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s30655 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3876,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1140,Z5494,Z1140,Z1140⟩,⟨(R Z1869 u104 104),(R Z6568 u64 64),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u103 Z2819 103),Z7518,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z190 u84 84),Z4418,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1323,Z5612,Z1323,Z1323⟩,⟨(R u109 Z2128 109),(R Z6817 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z3048 u124 124),(R Z7622 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4675,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1474 29),(R Z5748 u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),(R (R Z7015 u64 64) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3382,Z7720,Z3382,Z3382⟩⟩,⟨⟨Z926,Z4859,Z926,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6148,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),Z7307,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3671,(R Z7826 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4004,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1172,(R Z5519 u126 126),Z1172,Z1172⟩,⟨Z1937,Z6632,Z1937,Z1937⟩,⟨Z2850,(R Z7540 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z285,Z4474,Z285,Z285⟩,⟨Z1358,(R Z5648 u126 126),Z1358,Z1358⟩,⟨Z2198,Z6836,Z2198,Z2198⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7645 u88 88),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z536 u12 12),Z4719,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1502 29),Z5785,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2385 45),Z7091,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3498,(R Z7746 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u20 Z990 20),(R Z4896 u126 126),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1788 u39 39),(R Z6372 u104 104),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2602 113),(R Z7334 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4036,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1208 20),Z5546,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1975,(R Z6712 u64 64),Z1975,Z1975⟩,⟨(R (R Z2892 u88 88) u104 104),Z7559,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u103 Z336 103),Z4530,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1394,Z5674,Z1394,Z1394⟩,⟨Z2238,Z6853,Z2238,Z2238⟩,⟨Z3237,(R Z7670 u88 88),Z3237,Z3237⟩⟩,⟨⟨(R u76 Z607 76),Z4815,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u29 Z1564 29),Z5859,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2483 u80 80) u104 104),Z7131,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3568,(R Z7772 u104 104),Z3568,Z3568⟩⟩,⟨⟨(R u20 Z1006 20),Z5434,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1823,Z6432,Z1823,Z1823⟩,⟨Z2660,(R (R Z7376 u64 64) u104 104),Z2660,Z2660⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4346,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1255 29),Z5588,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2044,Z6797,Z2044,Z2044⟩,⟨(R (R Z2997 u106 106) u126 126),Z7582,(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨(R u16 Z370 16),Z4568,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u20 Z1418 20),Z5712,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u76 Z2277 76),Z6871,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R Z3315 u124 124),Z7688,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u16 (R u15 Z785 15) 16),Z4837,(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u16 Z1623 16),Z6016,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2514 113),(R Z7207 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3616,(R Z7804 u104 104),Z3616,Z3616⟩⟩,⟨⟨Z1099,Z5458,Z1099,Z1099⟩,⟨Z1839,Z6496,Z1839,Z1839⟩,⟨Z2757,(R Z7502 u88 88),Z2757,Z2757⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1145 u88 88),Z5499,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z1880 45),Z6584,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u103 Z2823 103),Z7522,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z227 65),Z4427,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1332,Z5619,Z1332,Z1332⟩,⟨(R u42 Z2150 42),(R (R Z6821 u88 88) u104 104),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u60 Z3055 60),(R Z7629 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u42 Z479 42),Z4691,(R u42 Z479 42),(R u42 Z479 42)⟩,⟨(R u93 Z1484 93),Z5756,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,Z7034,Z2329,Z2329⟩,⟨Z3413,(R Z7733 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R Z933 u84 84),(R Z4866 u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u42 Z1729 42),Z6208,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u113 Z2555 113),Z7311,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3677,Z7834,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4009,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1195 u88 88),Z5527,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1946,(R Z6652 u64 64),Z1946,Z1946⟩,⟨Z2859,(R Z7544 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z289,Z4492,Z289,Z289⟩,⟨Z1369,Z5654,Z1369,Z1369⟩,⟨Z2211,Z6841,Z2211,Z2211⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7651 u64 64) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z547 76),Z4800,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1509 29),(R Z5805 u126 126),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z7095 u88 88),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3512,Z7751,Z3512,Z3512⟩⟩,⟨⟨(R u20 Z994 20),(R Z4903 u126 126),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u103 Z1797 103),Z6388,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2612 113),(R (R Z7342 u64 64) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4046,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1212 20),Z5553,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u103 Z2019 103),Z6743,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2934 113),(R Z7566 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z353,Z4535,Z353,Z353⟩,⟨Z1404,Z5679,Z1404,Z1404⟩,⟨Z2242,(R Z6857 u104 104),Z2242,Z2242⟩,⟨Z3259,(R Z7675 u88 88),Z3259,Z3259⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4821,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u29 Z1568 29),(R Z5868 u126 126),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z7147 u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3574,Z7776,Z3574,Z3574⟩⟩,⟨⟨(R u20 Z1013 20),(R Z5441 u126 126),(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1827,(R Z6448 u64 64),Z1827,Z1827⟩,⟨(R Z2677 u84 84),(R Z7489 u88 88),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4354,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1286 93),Z5594,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2048,Z6801,Z2048,Z2048⟩,⟨(R u60 Z3005 60),(R Z7589 u104 104),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z376,(R Z4583 u126 126),Z376,Z376⟩,⟨(R u60 Z1426 60),Z5719,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2299 45),Z6875,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3320,Z7695,Z3320,Z3320⟩⟩,⟨⟨(R u16 (R (R Z803 u12 12) u14 14) 16),Z4843,(R u16 (R (R Z803 u12 12) u14 14) 16),(R u16 (R (R Z803 u12 12) u14 14) 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6032,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),(R (R Z7237 u64 64) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3632,(R Z7808 u104 104),Z3632,Z3632⟩⟩,⟨⟨Z1108,Z5463,Z1108,Z1108⟩,⟨Z1848,Z6512,Z1848,Z1848⟩,⟨Z2773,(R Z7506 u88 88),Z2773,Z2773⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3884,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1154,(R Z5508 u126 126),Z1154,Z1154⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6600 u64 64),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2833 103),Z7528,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z247,Z4451,Z247,Z247⟩,⟨Z1347,Z5624,Z1347,Z1347⟩,⟨(R u42 Z2157 42),(R Z6825 u88 88),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u60 Z3062 60),(R (R Z7635 u88 88) u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u78 Z491 78),Z4695,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 Z1489 93),Z5774,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u42 Z2334 42) 45),(R Z7083 u88 88),(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,⟨Z3460,Z7738,Z3460,Z3460⟩⟩,⟨⟨Z962,Z4872,Z962,Z962⟩,⟨(R Z1759 u106 106),(R Z6248 u88 88),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2575,Z7315,Z2575,Z2575⟩,⟨Z3692,Z7844,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4015,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1199 u88 88),Z5533,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1950,Z6668,Z1950,Z1950⟩,⟨(R Z2866 u64 64),Z7549,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z296,(R Z4507 u126 126),Z296,Z296⟩,⟨Z1381,(R Z5661 u126 126),Z1381,Z1381⟩,⟨Z2220,Z6845,Z2220,Z2220⟩,⟨(R Z3180 u64 64),(R (R Z7659 u64 64) u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u76 Z593 76),Z4804,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1531 93),Z5810,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7112 u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3531,Z7757,Z3531,Z3531⟩⟩,⟨⟨(R u20 Z998 20),Z5425,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u103 Z1809 103),(R Z6400 u64 64),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2616 113),Z7353,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4318,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1216,Z5572,Z1216,Z1216⟩,⟨(R (R u103 Z2025 103) u104 104),Z6770,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u60 (R u42 Z2958 42) 60),(R Z7571 u88 88),(R u60 (R u42 Z2958 42) 60),(R u60 (R u42 Z2958 42) 60)⟩⟩,⟨⟨(R u16 Z362 16),(R Z4546 u126 126),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1409,Z5698,Z1409,Z1409⟩,⟨(R u60 Z2248 60),(R Z6861 u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3298,(R Z7679 u88 88),Z3298,Z3298⟩⟩,⟨⟨(R u78 Z715 78),Z4826,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u93 Z1583 93),(R Z5984 u88 88),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2506 113),Z7156,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3589,(R Z7786 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R u93 Z1070 93),Z5445,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,(R (R Z6464 u88 88) u104 104),Z1831,Z1831⟩,⟨(R u49 Z2682 49),(R Z7493 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3816⟩⟩,⟨⟨⟨Z141,Z4368,Z141,Z141⟩,⟨(R u93 Z1299 93),Z5599,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2052 u39 39),Z6807,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z3018,Z7599,Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4602,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u76 Z1442 76),Z5724,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6882 u64 64),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3333,Z7702,Z3333,Z3333⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4848,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6064,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2523 49),Z7259,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3642,(R Z7813 u104 104),Z3642,Z3642⟩⟩,⟨⟨Z1117,Z5469,Z1117,Z1117⟩,⟨Z1858,(R Z6540 u104 104),Z1858,Z1858⟩,⟨(R Z2784 u126 126),(R Z7510 u88 88),(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3996,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1167,Z5512,Z1167,Z1167⟩,⟨Z1928,(R Z6616 u104 104),Z1928,Z1928⟩,⟨Z2843,Z7536,Z2843,Z2843⟩⟩,⟨⟨Z277,(R Z4464 u126 126),Z277,Z277⟩,⟨Z1354,Z5642,Z1354,Z1354⟩,⟨(R u42 Z2161 42),Z6830,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u60 Z3072 60),(R Z7641 u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u78 Z502 78),(R Z4704 u126 126),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1495 93),Z5779,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7087 u104 104),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3465,(R Z7742 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R Z984 u84 84),Z4890,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1763 u106 106),Z6352,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2588 49),(R Z7319 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3710,(R Z7852 u64 64),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4031,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1204,(R Z5540 u126 126),Z1204,Z1204⟩,⟨(R Z1971 u104 104),Z6692,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2877,Z7554,Z2877,Z2877⟩⟩,⟨⟨Z329,Z4516,Z329,Z329⟩,⟨Z1385,Z5667,Z1385,Z1385⟩,⟨Z2229,Z6849,Z2229,Z2229⟩,⟨Z3211,(R (R Z7663 u88 88) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u76 Z600 76),(R Z4811 u126 126),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u29 Z1554 29),Z5853,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u16 Z2453 16),Z7121,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3550,(R Z7767 u64 64),Z3550,Z3550⟩⟩,⟨⟨(R u20 Z1002 20),Z5430,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1819,Z6416,Z1819,Z1819⟩,⟨(R u60 (R u20 Z2637 20) 60),(R Z7362 u104 104),(R u60 (R u20 Z2637 20) 60),(R u60 (R u20 Z2637 20) 60)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4326,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z1220 20),(R Z5579 u126 126),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u103 Z2029 103),Z6793,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z7576 u88 88),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z366,Z4552,Z366,Z366⟩,⟨Z1413,Z5704,Z1413,Z1413⟩,⟨(R u60 (R u42 Z2256 42) 60),Z6866,(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,⟨(R (R Z3311 u124 124) u126 126),(R (R Z7684 u64 64) u88 88),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4832,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R Z1604 u79 79),(R Z6000 u104 104),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2510 113),(R Z7169 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3596,(R Z7797 u104 104),Z3596,Z3596⟩⟩,⟨⟨Z1091,(R Z5452 u126 126),Z1091,Z1091⟩,⟨Z1835,(R Z6480 u88 88),Z1835,Z1835⟩,⟨Z2748,Z7498,Z2748,Z2748⟩,Z3823⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4388,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1315,(R Z5606 u126 126),Z1315,Z1315⟩,⟨Z2056,Z6811,Z2056,Z2056⟩,⟨Z3043,(R (R Z7611 u64 64) u104 104),Z3043,Z3043⟩⟩,⟨⟨(R u1 Z408 1),(R Z4615 u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1469 29),Z5742,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2316 109),Z6956,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3352,(R Z7710 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u20 Z894 20),Z4854,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6092,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2529 49),Z7284,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3649,Z7818,Z3649,Z3649⟩⟩,⟨⟨Z1121,Z5476,Z1121,Z1121⟩,⟨(R Z1865 u104 104),Z6556,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2796,(R Z7514 u104 104),Z2796,Z2796⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3877,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1142 u88 88),Z5495,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1870 u104 104),(R Z6572 u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2820,Z7519,Z2820,Z2820⟩⟩,⟨⟨Z194,Z4420,Z194,Z194⟩,⟨Z1327,Z5613,Z1327,Z1327⟩,⟨(R Z2133 u106 106),(R Z6818 u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3049 u124 124),Z7625,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z455 u77 77),Z4676,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1477 29),Z5749,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),Z7019,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3385,Z7725,Z3385,Z3385⟩⟩,⟨⟨(R Z930 u84 84),Z4862,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6160,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),(R Z7308 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3672,Z7830,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4006,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1173,Z5520,Z1173,Z1173⟩,⟨Z1940,Z6636,Z1940,Z1940⟩,⟨Z2852,(R Z7541 u104 104),Z2852,Z2852⟩⟩,⟨⟨Z286,Z4476,Z286,Z286⟩,⟨Z1359,Z5649,Z1359,Z1359⟩,⟨Z2199,(R Z6838 u64 64),Z2199,Z2199⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7646 u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u76 Z541 76),(R Z4731 u126 126),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1504 29),(R Z5788 u126 126),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z7092,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3505,(R (R Z7747 u64 64) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u20 Z991 20),Z4897,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1789,Z6376,Z1789,Z1789⟩,⟨(R u113 Z2603 113),(R (R Z7335 u88 88) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4042 u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1209,Z5547,Z1209,Z1209⟩,⟨(R Z1976 u104 104),Z6735,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u49 Z2895 49),(R Z7560 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 Z342 103),Z4531,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1395,Z5675,Z1395,Z1395⟩,⟨Z2239,Z6854,Z2239,Z2239⟩,⟨Z3242,(R (R Z7672 u64 64) u88 88),Z3242,Z3242⟩⟩,⟨⟨(R u76 Z611 76),Z4816,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5862 u126 126),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R Z2484 u80 80),Z7132,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3569,(R Z7773 u104 104),Z3569,Z3569⟩⟩,⟨⟨(R u20 Z1007 20),Z5437,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1824,Z6436,Z1824,Z1824⟩,⟨Z2666,(R Z7387 u64 64),Z2666,Z2666⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4350,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1260 29),Z5589,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2045,(R Z6798 u104 104),Z2045,Z2045⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7583,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z371 16),Z4570,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u60 Z1420 60),Z5713,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u76 Z2286 76),Z6872,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7689 u104 104),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u16 (R u15 Z786 15) 16),Z4838,(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨(R Z1628 u64 64),Z6020,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2515 113),Z7210,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3617,(R Z7805 u104 104),Z3617,Z3617⟩⟩,⟨⟨Z1101,Z5459,Z1101,Z1101⟩,⟨Z1843,Z6500,Z1843,Z1843⟩,⟨Z2763,(R Z7503 u88 88),Z2763,Z2763⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1147 u88 88),(R Z5501 u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6588,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u103 Z2827 103),(R Z7523 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z232 65),Z4428,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1333,Z5620,Z1333,Z1333⟩,⟨(R u42 Z2151 42),(R Z6822 u88 88),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u60 Z3056 60),Z7630,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4692,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u93 Z1485 93),Z5757,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R u42 Z2330 42) 45),Z7039,(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,⟨Z3422,Z7734,Z3422,Z3422⟩⟩,⟨⟨Z934,Z4867,Z934,Z934⟩,⟨(R u42 Z1730 42),Z6212,(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u113 Z2556 113),(R Z7312 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3689,Z7835,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4010,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1196 u88 88),Z5528,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1947,Z6656,Z1947,Z1947⟩,⟨(R Z2862 u64 64),(R (R Z7545 u64 64) u104 104),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u78 Z290 78),Z4495,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1370,Z5657,Z1370,Z1370⟩,⟨Z2212,Z6842,Z2212,Z2212⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7652 u88 88) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z548 76),Z4801,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1527 93),Z5806,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2409 109),Z7101,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3515,Z7752,Z3515,Z3515⟩⟩,⟨⟨(R u20 Z995 20),Z5420,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1799,Z6391,Z1799,Z1799⟩,⟨(R u113 Z2613 113),Z7343,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3735⟩⟩,⟨⟨⟨Z88,Z4047,Z88,Z88⟩,⟨(R u20 Z1213 20),Z5554,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u103 Z2021 103),Z6745,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2939 113),(R Z7567 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z357,Z4536,Z357,Z357⟩,⟨Z1406,Z5693,Z1406,Z1406⟩,⟨(R u42 Z2243 42),(R Z6858 u104 104),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3260,(R Z7676 u88 88),Z3260,Z3260⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4822,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5871 u126 126),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2490 49),Z7152,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3575,Z7779,Z3575,Z3575⟩⟩,⟨⟨(R u20 Z1014 20),Z5442,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1828,(R Z6452 u88 88),Z1828,Z1828⟩,⟨(R (R Z2678 u84 84) u124 124),Z7490,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4362 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1287 93),(R Z5596 u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2049,Z6803,Z2049,Z2049⟩,⟨(R u60 Z3006 60),Z7590,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z380,Z4587,Z380,Z380⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5720,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u45 Z2302 45),Z6876,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3325,(R Z7697 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4844,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1654 u88 88),Z6036,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2519 113),(R Z7240 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3633,(R Z7809 u104 104),Z3633,Z3633⟩⟩,⟨⟨Z1111,Z5464,Z1111,Z1111⟩,⟨Z1852,Z6524,Z1852,Z1852⟩,⟨Z2776,(R Z7507 u88 88),Z2776,Z2776⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1155,Z5509,Z1155,Z1155⟩,⟨Z1924,(R Z6604 u104 104),Z1924,Z1924⟩,⟨Z2835,(R Z7531 u104 104),Z2835,Z2835⟩⟩,⟨⟨Z263,Z4452,Z263,Z263⟩,⟨Z1348,Z5638,Z1348,Z1348⟩,⟨(R u42 Z2158 42),(R Z6826 u88 88),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u60 Z3066 60),(R Z7636 u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z4696,(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨(R u93 Z1490 93),Z5775,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u42 Z2335 42) 45),Z7084,(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,⟨Z3462,Z7739,Z3462,Z3462⟩⟩,⟨⟨Z979,(R Z4874 u126 126),Z979,Z979⟩,⟨(R Z1760 u106 106),Z6272,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2578 49),Z7316,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3696,Z7846,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4016,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1200,Z5536,Z1200,Z1200⟩,⟨Z1960,(R Z6672 u64 64),Z1960,Z1960⟩,⟨Z2867,Z7550,Z2867,Z2867⟩⟩,⟨⟨Z300,Z4512,Z300,Z300⟩,⟨Z1382,Z5662,Z1382,Z1382⟩,⟨Z2223,Z6846,Z2223,Z2223⟩,⟨(R Z3181 u64 64),(R (R Z7660 u88 88) u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u76 Z594 76),Z4807,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5812 u126 126),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 Z2420 109),(R Z7115 u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3536,(R Z7758 u64 64),Z3536,Z3536⟩⟩,⟨⟨(R u20 Z999 20),Z5426,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u103 Z1810 103),(R Z6404 u88 88),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2617 113),(R Z7354 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4320,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1217,Z5573,Z1217,Z1217⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6771 u104 104),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u60 Z2959 60),(R Z7572 u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z363,(R Z4547 u126 126),Z363,Z363⟩,⟨Z1410,(R Z5700 u126 126),Z1410,Z1410⟩,⟨(R u60 Z2250 60),(R (R Z6862 u64 64) u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3299,(R Z7680 u88 88),Z3299,Z3299⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4827,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 Z1590 93),Z5988,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2507 113),(R Z7162 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3591,Z7788,Z3591,Z3591⟩⟩,⟨⟨(R u93 Z1076 93),Z5448,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1832,(R Z6468 u88 88),Z1832,Z1832⟩,⟨(R u113 Z2708 113),Z7494,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3817⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4370,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1304,Z5602,Z1304,Z1304⟩,⟨(R Z2053 u39 39),Z6808,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z3037,Z7603,Z3037,Z3037⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4603,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u76 Z1445 76),Z5738,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2313 109),Z6887,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3335,Z7703,Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4849,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6072 u104 104),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2525 49),Z7260,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3644,(R Z7815 u104 104),Z3644,Z3644⟩⟩,⟨⟨Z1118,(R Z5471 u126 126),Z1118,Z1118⟩,⟨Z1859,Z6544,Z1859,Z1859⟩,⟨(R Z2785 u126 126),(R (R Z7511 u64 64) u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3999,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1169,Z5515,Z1169,Z1169⟩,⟨Z1930,(R Z6620 u104 104),Z1930,Z1930⟩,⟨Z2844,Z7537,Z2844,Z2844⟩⟩,⟨⟨(R u78 Z281 78),Z4466,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1355,Z5643,Z1355,Z1355⟩,⟨(R u42 Z2162 42),(R Z6831 u104 104),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7642 u64 64) u88 88),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z512,Z4707,Z512,Z512⟩,⟨(R u93 Z1497 93),(R Z5781 u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7088,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3471,(R Z7743 u104 104),Z3471,Z3471⟩⟩,⟨⟨(R Z985 u84 84),(R Z4892 u126 126),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1765,(R Z6356 u88 88),Z1765,Z1765⟩,⟨(R u49 Z2589 49),(R Z7320 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4032,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1205,Z5541,Z1205,Z1205⟩,⟨(R Z1972 u104 104),Z6704,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2889 u88 88) u104 104),Z7555,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u103 Z330 103),Z4518,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1386,Z5668,Z1386,Z1386⟩,⟨Z2235,Z6850,Z2235,Z2235⟩,⟨(R Z3233 u64 64),(R (R Z7664 u88 88) u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u76 Z601 76),Z4812,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u29 Z1555 29),(R Z5855 u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2456 u64 64),Z7122,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3563,(R Z7769 u104 104),Z3563,Z3563⟩⟩,⟨⟨(R u20 Z1003 20),Z5431,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1820,(R Z6420 u104 104),Z1820,Z1820⟩,⟨(R u60 Z2645 60),Z7365,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4327,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1221,Z5580,Z1221,Z1221⟩,⟨Z2041,(R Z6794 u88 88),Z2041,Z2041⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7577 u64 64) u88 88),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z367 16),Z4555,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1414,(R Z5707 u126 126),Z1414,Z1414⟩,⟨(R u60 Z2259 60),(R Z6868 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z7685 u88 88),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4833,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1606,Z6004,Z1606,Z1606⟩,⟨(R u113 Z2511 113),Z7170,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3613,(R Z7798 u104 104),Z3613,Z3613⟩⟩,⟨⟨Z1095,Z5453,Z1095,Z1095⟩,⟨Z1836,(R Z6484 u88 88),Z1836,Z1836⟩,⟨Z2749,Z7499,Z2749,Z2749⟩,Z3824⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4402,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1316,Z5607,Z1316,Z1316⟩,⟨Z2083,Z6812,Z2083,Z2083⟩,⟨Z3044,Z7615,Z3044,Z3044⟩⟩,⟨⟨(R u65 Z434 65),(R Z4616 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1470 29),Z5743,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2318 109),(R Z6979 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3353,(R (R Z7711 u64 64) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u20 Z897 20),Z4855,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6096,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),Z7285,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3651,Z7820,Z3651,Z3651⟩⟩,⟨⟨Z1127,Z5477,Z1127,Z1127⟩,⟨(R Z1866 u104 104),Z6559,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2810 u39 39),Z7515,(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1143 u88 88),(R Z5497 u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1871,Z6576,Z1871,Z1871⟩,⟨(R u103 Z2821 103),Z7520,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u65 Z221 65),Z4422,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1329,(R Z5615 u126 126),Z1329,Z1329⟩,⟨(R u42 Z2138 42),(R Z6819 u88 88),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R Z3050 u124 124),(R Z7626 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z459,(R Z4687 u126 126),Z459,Z459⟩,⟨(R u29 Z1479 29),(R Z5752 u126 126),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2325 109),Z7028,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3390,Z7730,Z3390,Z3390⟩⟩,⟨⟨(R Z931 u84 84),Z4863,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1712,Z6184,Z1712,Z1712⟩,⟨(R u113 Z2553 113),Z7309,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3674,(R Z7831 u64 64),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4007,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1186,Z5521,Z1186,Z1186⟩,⟨Z1943,Z6644,Z1943,Z1943⟩,⟨Z2853,(R Z7542 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u78 Z287 78),Z4479,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1360,(R Z5652 u126 126),Z1360,Z1360⟩,⟨Z2209,Z6839,Z2209,Z2209⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7649 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4732 u126 126),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1505 29),Z5802,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2394 45),Z7093,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3506,Z7748,Z3506,Z3506⟩⟩,⟨⟨(R u20 Z992 20),(R Z4899 u126 126),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1791 u39 39),Z6380,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2604 113),(R Z7340 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4043 u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1210,(R Z5549 u126 126),Z1210,Z1210⟩,⟨(R u103 Z2015 103),(R Z6736 u88 88),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2921 113),Z7564,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4532,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1396,Z5676,Z1396,Z1396⟩,⟨Z2240,(R Z6855 u64 64),Z2240,Z2240⟩,⟨Z3244,(R Z7673 u88 88),Z3244,Z3244⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4817,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1566 29),(R Z5864 u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7140,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3570,(R Z7774 u104 104),Z3570,Z3570⟩⟩,⟨⟨(R u20 Z1008 20),Z5438,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1825,Z6440,Z1825,Z1825⟩,⟨(R Z2675 u124 124),Z7390,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4351,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1261 29),Z5592,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2046,Z6799,Z2046,Z2046⟩,⟨Z2999,Z7586,Z2999,Z2999⟩⟩,⟨⟨Z372,Z4571,Z372,Z372⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z5715 u126 126),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6873 u64 64),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3318,Z7691,Z3318,Z3318⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4839,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨Z1639,Z6024,Z1639,Z1639⟩,⟨(R u113 Z2516 113),(R (R Z7230 u88 88) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3619,(R Z7806 u104 104),Z3619,Z3619⟩⟩,⟨⟨Z1102,Z5460,Z1102,Z1102⟩,⟨Z1846,(R Z6504 u104 104),Z1846,Z1846⟩,⟨Z2764,(R (R Z7504 u88 88) u104 104),Z2764,Z2764⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1148,Z5502,Z1148,Z1148⟩,⟨(R u109 Z1906 109),Z6592,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u103 Z2830 103),Z7524,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u65 Z233 65),Z4432,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1335,Z5621,Z1335,Z1335⟩,⟨(R u42 Z2152 42),(R Z6823 u88 88),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u60 Z3060 60),(R Z7631 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),Z4693,(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨(R u93 Z1486 93),(R Z5759 u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2331 45),Z7054,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3425,Z7735,Z3425,Z3425⟩⟩,⟨⟨Z936,Z4870,Z936,Z936⟩,⟨Z1735,(R Z6232 u64 64),Z1735,Z1735⟩,⟨(R u113 Z2557 113),Z7313,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3690,(R Z7836 u64 64),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4011,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1197 u88 88),(R Z5530 u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1948,Z6660,Z1948,Z1948⟩,⟨(R Z2864 u64 64),Z7546,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u78 Z291 78),Z4496,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1376,Z5658,Z1376,Z1376⟩,⟨Z2214,Z6843,Z2214,Z2214⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7654 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z554,Z4802,Z554,Z554⟩,⟨(R u93 Z1528 93),Z5807,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7106 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3527,Z7754,Z3527,Z3527⟩⟩,⟨⟨(R u20 Z996 20),Z5421,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1800,Z6392,Z1800,Z1800⟩,⟨(R u113 Z2614 113),Z7344,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4048,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z1214 20),Z5555,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u103 Z2022 103),Z6755,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2942,(R Z7568 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z360,Z4538,Z360,Z360⟩,⟨Z1407,Z5694,Z1407,Z1407⟩,⟨(R u42 Z2244 42),(R Z6859 u104 104),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3261,(R (R Z7677 u64 64) u88 88),Z3261,Z3261⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z4824 u126 126),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u93 Z1580 93),Z5976,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2495 49),Z7153,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3578,Z7782,Z3578,Z3578⟩⟩,⟨⟨Z1042,Z5443,Z1042,Z1042⟩,⟨Z1829,(R Z6456 u88 88),Z1829,Z1829⟩,⟨(R (R Z2679 u84 84) u124 124),Z7491,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4363 u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1292 93),Z5597,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2050,(R Z6805 u64 64),Z2050,Z2050⟩,⟨(R u60 Z3007 60),Z7595,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4588,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5721,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u45 Z2303 45),(R Z6877 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3327,Z7699,Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4845,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1655 u80 80),Z6052,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2521 113),Z7248,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3635,(R Z7810 u104 104),Z3635,Z3635⟩⟩,⟨⟨Z1114,Z5467,Z1114,Z1114⟩,⟨Z1853,(R Z6532 u64 64),Z1853,Z1853⟩,⟨(R Z2781 u126 126),(R Z7508 u88 88),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3886,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1158,Z5510,Z1158,Z1158⟩,⟨Z1925,(R Z6608 u104 104),Z1925,Z1925⟩,⟨Z2840,Z7532,Z2840,Z2840⟩⟩,⟨⟨(R u78 Z275 78),(R Z4462 u126 126),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1349,Z5639,Z1349,Z1349⟩,⟨(R u42 Z2159 42),(R (R Z6828 u64 64) u88 88),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u60 Z3067 60),(R Z7637 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u78 (R u76 Z497 76) 78),(R Z4702 u126 126),(R u78 (R u76 Z497 76) 78),(R u78 (R u76 Z497 76) 78)⟩,⟨(R u93 Z1492 93),(R Z5777 u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2337 45),Z7085,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3463,(R Z7740 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z980,Z4875,Z980,Z980⟩,⟨Z1761,Z6284,Z1761,Z1761⟩,⟨(R u49 Z2586 49),Z7317,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3707,(R Z7847 u64 64),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4028,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z1202 20),Z5537,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1969,Z6680,Z1969,Z1969⟩,⟨Z2868,(R Z7551 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u15 Z308 15),Z4514,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1383,Z5663,Z1383,Z1383⟩,⟨Z2224,(R Z6847 u64 64),Z2224,Z2224⟩,⟨(R Z3182 u64 64),(R (R Z7661 u88 88) u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u76 Z595 76),Z4808,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5813,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z7116 u88 88),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3538,Z7760,Z3538,Z3538⟩⟩,⟨⟨(R u20 Z1000 20),Z5427,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1815,Z6408,Z1815,Z1815⟩,⟨Z2626,Z7356,Z2626,Z2626⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4322,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z1218 20),(R Z5575 u126 126),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6773,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u60 (R u42 Z2962 42) 60),(R Z7573 u88 88),(R u60 (R u42 Z2962 42) 60),(R u60 (R u42 Z2962 42) 60)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4548 u126 126),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1411,Z5701,Z1411,Z1411⟩,⟨(R u42 Z2253 42),Z6863,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3300,(R (R Z7681 u64 64) u88 88),Z3300,Z3300⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4828,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u93 Z1592 93),Z5992,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2508 113),Z7164,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3593,Z7789,Z3593,Z3593⟩⟩,⟨⟨(R u93 Z1082 93),Z5449,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1833,(R Z6472 u88 88),Z1833,Z1833⟩,⟨(R u113 Z2714 113),Z7495,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3820⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4374,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1307,Z5603,Z1307,Z1307⟩,⟨(R Z2054 u39 39),Z6809,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z3038,(R Z7606 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4604,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u76 Z1451 76),Z5739,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2314 109),(R Z6947 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3339,(R Z7706 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4850,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6076,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2527 49),(R Z7269 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3645,(R (R Z7816 u64 64) u104 104),Z3645,Z3645⟩⟩,⟨⟨Z1119,Z5472,Z1119,Z1119⟩,⟨Z1860,Z6548,Z1860,Z1860⟩,⟨(R Z2786 u126 126),Z7512,(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4000,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1170,Z5516,Z1170,Z1170⟩,⟨Z1934,(R Z6624 u104 104),Z1934,Z1934⟩,⟨Z2846,(R Z7538 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u78 Z282 78),Z4468,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1356,(R Z5645 u126 126),Z1356,Z1356⟩,⟨Z2189,Z6833,Z2189,Z2189⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7643 u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u15 Z530 15),Z4708,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5782,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2382,Z7089,Z2382,Z2382⟩,⟨Z3472,(R Z7744 u104 104),Z3472,Z3472⟩⟩,⟨⟨(R Z986 u84 84),Z4893,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1786 u39 39),Z6360,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2590 49),Z7323,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4034,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1206 20),Z5542,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R Z1973 u104 104),(R Z6707 u64 64),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7556 u64 64),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z332,Z4519,Z332,Z332⟩,⟨Z1388,(R Z5670 u126 126),Z1388,Z1388⟩,⟨Z2236,Z6851,Z2236,Z2236⟩,⟨(R Z3234 u64 64),(R (R Z7665 u88 88) u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u76 Z605 76),Z4813,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5856,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨Z2467,Z7125,Z2467,Z2467⟩,⟨Z3564,(R Z7770 u104 104),Z3564,Z3564⟩⟩,⟨⟨(R u20 Z1004 20),Z5432,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1821,Z6424,Z1821,Z1821⟩,⟨(R u60 (R u20 Z2646 20) 60),(R Z7371 u104 104),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4328,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1225,(R Z5582 u126 126),Z1225,Z1225⟩,⟨Z2042,Z6795,Z2042,Z2042⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z7578,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z368 16),Z4566,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u20 Z1415 20),Z5708,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2273,Z6869,Z2273,Z2273⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R Z7686 u64 64) u88 88),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4834,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u16 Z1618 16),Z6008,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u113 Z2512 113),Z7174,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3614,(R Z7800 u104 104),Z3614,Z3614⟩⟩,⟨⟨Z1096,Z5454,Z1096,Z1096⟩,⟨Z1837,(R Z6488 u88 88),Z1837,Z1837⟩,⟨Z2750,(R Z7500 u64 64),Z2750,Z2750⟩,Z3825⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4404,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1321,Z5608,Z1321,Z1321⟩,⟨(R u45 (R u42 Z2084 42) 45),Z6813,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R Z3046 u124 124),(R Z7617 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4619,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1472 29),(R Z5745 u126 126),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2319 109),(R (R Z6981 u64 64) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3355,Z7715,Z3355,Z3355⟩⟩,⟨⟨(R u20 Z898 20),(R Z4857 u126 126),(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6120,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),(R Z7286 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3654,Z7824,Z3654,Z3654⟩⟩,⟨⟨Z1128,(R Z5479 u126 126),Z1128,Z1128⟩,⟨(R Z1867 u104 104),Z6560,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2817,Z7516,Z2817,Z2817⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3879,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1144 u88 88),Z5498,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z1879 45),Z6580,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2822,(R Z7521 u64 64),Z2822,Z2822⟩⟩,⟨⟨(R u65 Z226 65),Z4426,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1330,Z5616,Z1330,Z1330⟩,⟨(R u42 Z2145 42),(R Z6820 u88 88),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u60 Z3054 60),Z7628,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u42 Z469 42),(R Z4688 u126 126),(R u42 Z469 42),(R u42 Z469 42)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5755,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z7029,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3395,(R Z7731 u64 64),Z3395,Z3395⟩⟩,⟨⟨(R Z932 u84 84),Z4864,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u42 Z1723 42),(R Z6188 u88 88),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2554 113),Z7310,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3675,Z7833,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z35,Z4008,Z35,Z35⟩,⟨Z1193,Z5522,Z1193,Z1193⟩,⟨Z1945,Z6648,Z1945,Z1945⟩,⟨Z2856,(R Z7543 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u78 Z288 78),Z4480,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1368,Z5653,Z1368,Z1368⟩,⟨Z2210,(R Z6840 u104 104),Z2210,Z2210⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7650 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u76 Z546 76),Z4799,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1507 29),Z5803,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z7094 u64 64),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3508,Z7749,Z3508,Z3508⟩⟩,⟨⟨(R u20 Z993 20),Z4900,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u103 Z1796 103),Z6384,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2605 113),(R Z7341 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4044 u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1211,Z5550,Z1211,Z1211⟩,⟨(R u103 Z2016 103),Z6742,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2933 113),(R Z7565 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z347 u79 79),Z4534,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1401,(R Z5678 u126 126),Z1401,Z1401⟩,⟨Z2241,(R Z6856 u104 104),Z2241,Z2241⟩,⟨Z3258,(R Z7674 u88 88),Z3258,Z3258⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4820,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5865,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z7146 u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3572,(R (R Z7775 u64 64) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u20 Z1009 20),Z5439,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1826,Z6444,Z1826,Z1826⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7396 u64 64),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4352,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1281 93),Z5593,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2047,Z6800,Z2047,Z2047⟩,⟨(R u60 Z3002 60),(R Z7587 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u16 Z373 16),Z4572,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u20 Z1424 20),Z5716,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2298 45),Z6874,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3319,Z7694,Z3319,Z3319⟩⟩,⟨⟨(R u16 Z797 16),Z4840,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1645,(R Z6028 u64 64),Z1645,Z1645⟩,⟨(R u113 Z2517 113),(R Z7231 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3620,(R (R Z7807 u64 64) u104 104),Z3620,Z3620⟩⟩,⟨⟨Z1107,(R Z5462 u126 126),Z1107,Z1107⟩,⟨Z1847,Z6508,Z1847,Z1847⟩,⟨Z2772,(R Z7505 u88 88),Z2772,Z2772⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1149,(R Z5504 u126 126),Z1149,Z1149⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6596,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2832 103),Z7525,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z244 u77 77),Z4436,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1344,(R Z5623 u126 126),Z1344,Z1344⟩,⟨(R u42 Z2156 42),(R Z6824 u88 88),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u60 Z3061 60),(R Z7633 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u76 Z488 76),Z4694,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1488 93),Z5760,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2332 45),Z7082,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3427,Z7736,Z3427,Z3427⟩⟩,⟨⟨(R u20 Z941 20),Z4871,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1751,Z6240,Z1751,Z1751⟩,⟨(R u113 Z2558 113),Z7314,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3691,(R Z7841 u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4012,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1198 u88 88),Z5532,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1949,Z6664,Z1949,Z1949⟩,⟨(R Z2865 u64 64),Z7547,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u78 Z293 78),Z4498,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1380,Z5659,Z1380,Z1380⟩,⟨Z2217,Z6844,Z2217,Z2217⟩,⟨(R Z3179 u64 64),(R Z7655 u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z564 u79 79),Z4803,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z5809 u126 126),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u109 Z2411 109),(R Z7107 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3528,Z7756,Z3528,Z3528⟩⟩,⟨⟨(R u20 Z997 20),Z5422,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u103 Z1808 103),Z6396,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2615 113),Z7350,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4314,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1215,(R Z5557 u126 126),Z1215,Z1215⟩,⟨(R (R u103 Z2024 103) u104 104),Z6769,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2946,(R (R Z7570 u88 88) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z361 16),Z4540,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1408,(R Z5696 u126 126),Z1408,Z1408⟩,⟨(R u60 (R u42 Z2245 42) 60),(R Z6860 u104 104),(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,⟨Z3263,(R Z7678 u88 88),Z3263,Z3263⟩⟩,⟨⟨(R u78 Z714 78),Z4825,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u93 Z1581 93),Z5980,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2505 49),Z7155,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3579,Z7784,Z3579,Z3579⟩⟩,⟨⟨(R u29 Z1044 29),Z5444,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1830,(R Z6460 u88 88),Z1830,Z1830⟩,⟨(R (R Z2680 u84 84) u124 124),Z7492,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4366,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1293 93),Z5598,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2051 u39 39),(R Z6806 u88 88),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u60 Z3009 60),(R Z7597 u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4599,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1440,(R Z5723 u126 126),Z1440,Z1440⟩,⟨(R u45 Z2306 45),Z6881,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3328,Z7700,Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4847 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6056 u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2522,Z7251,Z2522,Z2522⟩,⟨Z3639,(R (R Z7811 u64 64) u104 104),Z3639,Z3639⟩⟩,⟨⟨Z1116,Z5468,Z1116,Z1116⟩,⟨Z1854,Z6536,Z1854,Z1854⟩,⟨(R Z2782 u126 126),(R Z7509 u88 88),(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3994,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1161,Z5511,Z1161,Z1161⟩,⟨Z1927,(R Z6612 u104 104),Z1927,Z1927⟩,⟨Z2841,Z7533,Z2841,Z2841⟩⟩,⟨⟨Z276,(R Z4463 u126 126),Z276,Z276⟩,⟨Z1353,(R Z5641 u126 126),Z1353,Z1353⟩,⟨(R u42 Z2160 42),Z6829,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u60 Z3068 60),(R Z7640 u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4703 u126 126),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1493 93),Z5778,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),Z7086,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3464,(R Z7741 u104 104),Z3464,Z3464⟩⟩,⟨⟨(R Z983 u84 84),Z4889,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1762 u106 106),(R Z6292 u64 64),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2587 49),Z7318,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3708,(R Z7848 u64 64),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4030,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1203,Z5538,Z1203,Z1203⟩,⟨Z1970,Z6684,Z1970,Z1970⟩,⟨Z2871,Z7552,Z2871,Z2871⟩⟩,⟨⟨(R Z323 u39 39),Z4515,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1384,Z5666,Z1384,Z1384⟩,⟨Z2225,(R Z6848 u104 104),Z2225,Z2225⟩,⟨Z3183,(R (R Z7662 u88 88) u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u76 Z599 76),Z4809,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1553,(R Z5816 u126 126),Z1553,Z1553⟩,⟨Z2435,(R (R Z7117 u64 64) u88 88),Z2435,Z2435⟩,⟨Z3540,Z7761,Z3540,Z3540⟩⟩,⟨⟨(R u20 Z1001 20),(R Z5429 u126 126),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1818,Z6412,Z1818,Z1818⟩,⟨Z2628,Z7357,Z2628,Z2628⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4323,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u20 Z1219 20),Z5577,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6774,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u42 Z2965 42),(R Z7575 u88 88),(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨Z365,Z4550,Z365,Z365⟩,⟨Z1412,(R Z5703 u126 126),Z1412,Z1412⟩,⟨(R u60 (R u42 Z2254 42) 60),Z6864,(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩,⟨Z3310,(R Z7683 u88 88),Z3310,Z3310⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4829,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u93 Z1594 93),Z5996,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2509 113),Z7165,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3594,(R Z7795 u64 64),Z3594,Z3594⟩⟩,⟨⟨(R u93 Z1083 93),Z5450,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1834,(R Z6476 u88 88),Z1834,Z1834⟩,⟨Z2734,Z7496,Z2734,Z2734⟩,Z3821⟩⟩,⟨⟨⟨Z174,Z4378,Z174,Z174⟩,⟨Z1309,Z5604,Z1309,Z1309⟩,⟨(R Z2055 u39 39),(R Z6810 u104 104),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z3042,(R Z7608 u104 104),Z3042,Z3042⟩⟩,⟨⟨Z406,Z4608,Z406,Z406⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5741 u126 126),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2315 109),(R Z6951 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3351,(R Z7709 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z883,Z4853,Z883,Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6080,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),Z7276,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3647,(R (R Z7817 u64 64) u104 104),Z3647,Z3647⟩⟩,⟨⟨Z1120,Z5475,Z1120,Z1120⟩,⟨Z1864,Z6552,Z1864,Z1864⟩,⟨Z2787,Z7513,Z2787,Z2787⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4002,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1171,Z5517,Z1171,Z1171⟩,⟨Z1936,(R (R Z6628 u64 64) u104 104),Z1936,Z1936⟩,⟨Z2847,(R Z7539 u104 104),Z2847,Z2847⟩⟩,⟨⟨(R u78 Z284 78),Z4470,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1357,Z5646,Z1357,Z1357⟩,⟨Z2197,Z6834,Z2197,Z2197⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7644 u88 88) u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4715 u126 126),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 Z1501 29),(R Z5784 u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),Z7090,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3496,(R Z7745 u104 104),Z3496,Z3496⟩⟩,⟨⟨Z988,Z4894,Z988,Z988⟩,⟨(R Z1787 u39 39),Z6364,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2591 49),(R Z7332 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4035,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1207 20),Z5545,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R Z1974 u104 104),(R Z6708 u64 64),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2891 u88 88) u104 104),Z7558,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u103 Z333 103),Z4520,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1391,Z5671,Z1391,Z1391⟩,⟨Z2237,Z6852,Z2237,Z2237⟩,⟨(R Z3235 u64 64),(R (R (R Z7666 u64 64) u88 88) u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u76 Z606 76),Z4814,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u29 Z1557 29),(R Z5858 u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2473,Z7126,Z2473,Z2473⟩,⟨Z3566,(R Z7771 u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u20 Z1005 20),Z5433,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1822,Z6428,Z1822,Z1822⟩,⟨(R u60 (R u20 Z2648 20) 60),(R Z7372 u104 104),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4336,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1254,(R Z5586 u126 126),Z1254,Z1254⟩,⟨Z2043,Z6796,Z2043,Z2043⟩,⟨(R (R Z2996 u106 106) u124 124),Z7579,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z369,Z4567,Z369,Z369⟩,⟨(R u60 Z1417 60),Z5711,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u76 Z2275 76),Z6870,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3314 u126 126),(R (R Z7687 u64 64) u88 88),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R Z4836 u126 126),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u16 Z1620 16),Z6012,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2513 113),(R Z7203 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3615,(R Z7803 u104 104),Z3615,Z3615⟩⟩,⟨⟨Z1098,Z5455,Z1098,Z1098⟩,⟨Z1838,(R (R Z6492 u64 64) u88 88),Z1838,Z1838⟩,⟨Z2754,(R Z7501 u88 88),Z2754,Z2754⟩,Z3826⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4414 u126 126),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1322,Z5611,Z1322,Z1322⟩,⟨(R u109 Z2122 109),Z6815,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3047 u124 124),Z7620,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4620,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1473 29),Z5746,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2320 109),Z7004,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3359,Z7718,Z3359,Z3359⟩⟩,⟨⟨Z908,Z4858,Z908,Z908⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6124 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),Z7290,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3660,Z7825,Z3660,Z3660⟩⟩,⟨⟨Z1139,Z5480,Z1139,Z1139⟩,⟨Z1868,Z6564,Z1868,Z1868⟩,⟨Z2818,Z7517,Z2818,Z2818⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30655 ok30655)
