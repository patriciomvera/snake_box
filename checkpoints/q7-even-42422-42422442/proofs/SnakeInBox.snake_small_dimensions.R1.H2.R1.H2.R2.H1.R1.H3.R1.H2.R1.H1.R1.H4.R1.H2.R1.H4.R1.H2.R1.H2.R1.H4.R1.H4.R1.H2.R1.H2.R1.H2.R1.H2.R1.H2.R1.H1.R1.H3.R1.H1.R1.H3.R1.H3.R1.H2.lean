import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s40748 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309935) (lf 1107994372332896312) (lf 57349)) (node (lf 417827) (lf 1134999474738790416) (lf 417827) (lf 417827)) (node (lf 40136939708425) (lf 9298059832039456702516) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161865) (lf 1071965573368102982) (lf 7584161865) (lf 7584161865))) (node (node (lf 40133852209159) (lf 878300893584719896) (lf 40133852209159) (lf 40133852209159)) (node (lf 59926403915789) (lf 8264925054926368129048) (lf 59926403915789) (lf 59926403915789)) (node (lf 7584096337) (lf 1130493675819008012) (lf 7584096337) (lf 7584096337)) (node (lf 132507192107241) (lf 118756383326216) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 81604190059559036492267526) (lf 107213927809068) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 93091568025198314593222676) (lf 9298023790048298139676) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123709622509721) (lf 1130534358286712852) (lf 123709622509721) (lf 123709622509721)) (node (lf 141304224686273) (lf 107761669537806) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 47830836387863) (lf 1008911876090257472) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362575917) (lf 1008901985317683246) (lf 4362575917) (lf 4362575917)) (node (lf 140752589668568) (lf 1130537657895387172) (lf 140752589668568) (lf 140752589668568)) (node (lf 3244337) (lf 108863999754296) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335443) (lf 3506557) (lf 1044942872669454404) (lf 1335443)) (node (lf 99517413499013) (lf 7379562399781945344016) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745161) (lf 8265105225299742343240) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040960235) (lf 134150821412944) (lf 16040960235) (lf 16040960235))) (node (node (lf 92918464454789) (lf 1135014318682636312) (lf 92918464454789) (lf 92918464454789)) (node (lf 3154468879) (lf 9298059816646293913624) (lf 3154468879) (lf 3154468879)) (node (lf 16443449555) (lf 1071941932861472780) (lf 16443449555) (lf 16443449555)) (node (lf 9224480056519836713138) (lf 7969885227341442498568) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5435957263) (lf 878297596391964716) (lf 5435957263) (lf 5435957263)) (node (lf 9002857884217955877012) (lf 123156577386526) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056413) (lf 1071941933532561430) (lf 2056413) (lf 2056413)) (node (lf 3449251) (lf 101165002326036) (lf 3449251) (lf 3449251))) (node (node (lf 31337759301641) (lf 1135024764781297750) (lf 31337759301641) (lf 31337759301641)) (node (lf 12684992669) (lf 1135030262674980960) (lf 12684992669) (lf 12684992669)) (node (lf 1892515) (lf 1130533259983028262) (lf 1892515) (lf 1892515)) (node (lf 3375425) (lf 16510386244) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074084997) (lf 107212047630352) (lf 140750776565830) (lf 11074084997)) (node (lf 1035920284480454790) (lf 7084252369413516525592) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1044953874296242312) (lf 1130493675550572552) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132507057823917) (lf 1130534363923857512) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1006739467) (lf 963856087936163868) (lf 1006739467) (lf 1006739467)) (node (lf 3154485265) (lf 1134992876326076444) (lf 3154485265) (lf 3154485265)) (node (lf 1098999269854576788) (lf 891797947900542990) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 135805928259798) (lf 82472767504396) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 14161191059) (lf 1135014320024813612) (lf 14161191059) (lf 14161191059)) (node (lf 3825639449) (lf 1080959575597105182) (lf 3825639449) (lf 3825639449)) (node (lf 1024093) (lf 1269840) (lf 1024093) (lf 1024093)) (node (lf 3277077) (lf 10066984982) (lf 3277077) (lf 3277077))) (node (node (lf 828746454143238280) (lf 7379382255796850196496) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 565315) (lf 8265006130714777223212) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 1130534360702631992) (lf 6778560549) (lf 6778560549)) (node (lf 3375437) (lf 127557845188696) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4764852231) (lf 1080971122617221136) (lf 140753863868496) (lf 4764852231)) (node (lf 1044936279962452104) (lf 810740302104395800) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12249124504285802430476) (lf 1130533257969762312) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 132507192058031) (lf 76974940848136) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 86321394720907) (lf 98966985670686) (lf 86321394720907) (lf 86321394720907)) (node (lf 16308936883) (lf 9297933718055750565916) (lf 16308936883) (lf 16308936883)) (node (lf 9076798002144061472918) (lf 16845537300) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1711436585662906428) (lf 828739302619283468) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 10537312403) (lf 878307492533633076) (lf 10537312403) (lf 10537312403)) (node (lf 1548459) (lf 1008923970718318622) (lf 1548459) (lf 1548459)) (node (lf 15101321431) (lf 747687708499165220) (lf 15101321431) (lf 15101321431)) (node (lf 3178789) (lf 129753378816036) (lf 3178789) (lf 3178789))) (node (node (lf 10478164998020038606860) (lf 774698303697960976) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12027664485213765386246) (lf 7379562416274619760686) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449927751) (lf 1071964473856475204) (lf 7449927751) (lf 7449927751)) (node (lf 3318163) (lf 16510779508) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 140749837041720) (lf 1106053)) (node (lf 1466531) (lf 7379472327789397770256) (lf 1466531) (lf 1466531)) (node (lf 57730333745223) (lf 9298167918430513791028) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108608430249) (lf 135253219041350) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 79791760533807327459983364) (lf 900803493190197272) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130303739125901) (lf 7379508360984463310872) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750363153) (lf 1130504670935449612) (lf 53331750363153) (lf 53331750363153)) (node (lf 1153054011731837160) (lf 16509894664) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 96216999387271) (lf 105564391891008) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702322573477) (lf 8265105201110486532124) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564270233) (lf 16845553686) (lf 14564270233) (lf 14564270233)) (node (lf 141304157569216) (lf 129751902421006) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 5838725143) (lf 1135012670153392192) (lf 5838725143) (lf 5838725143)) (node (lf 4094074909) (lf 900818892795478068) (lf 4094074909) (lf 4094074909)) (node (lf 827459) (lf 1130504672680280102) (lf 827459) (lf 827459)) (node (lf 3424565) (lf 129754720993336) (lf 3424565) (lf 3424565)))) (node (node (node (lf 872488965) (lf 3408255) (lf 135253084209220) (lf 872488965)) (node (lf 8412490009117514285188) (lf 7896107262643771342864) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107668906183) (lf 8855446079352376918102) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943787) (lf 17181139024) (lf 16040943787) (lf 16040943787))) (node (node (lf 110512261111941) (lf 92369916755996) (lf 110512261111941) (lf 110512261111941)) (node (lf 7449468943) (lf 8855446045267516456984) (lf 7449468943) (lf 7449468943)) (node (lf 16443482329) (lf 135250333237260) (lf 16443482329) (lf 16443482329)) (node (lf 139104664576181) (lf 1044909887320621064) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5435957257) (lf 864785697394393132) (lf 5435957257) (lf 5435957257)) (node (lf 170428060811302) (lf 810742494416699422) (lf 170428060811302) (lf 170428060811302)) (node (lf 2056415) (lf 11007123492) (lf 2056415) (lf 2056415)) (node (lf 3178761) (lf 130851816718356) (lf 3178761) (lf 3178761))) (node (node (lf 48932092846089) (lf 1135030262339436640) (lf 48932092846089) (lf 48932092846089)) (node (lf 12886466734) (lf 7379481350381815316524) (lf 12886466734) (lf 12886466734)) (node (lf 1990851) (lf 1130537658029604902) (lf 1990851) (lf 1990851)) (node (lf 3522881) (lf 127556637229126) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221601413) (lf 878296495001272336) (lf 1062968266563715152) (lf 13221601413)) (node (lf 128104447402149) (lf 9297861658262689251352) (lf 128104447402149) (lf 128104447402149)) (node (lf 7315480589) (lf 1130504670667014152) (lf 7315480589) (lf 7315480589)) (node (lf 9298240007368016167084) (lf 1071986464089030764) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11476787339) (lf 1008913529384468508) (lf 11476787339) (lf 11476787339)) (node (lf 7583686673) (lf 900812294920405020) (lf 7583686673) (lf 7583686673)) (node (lf 103366625961301253300994070) (lf 1130522263255973902) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7047159865) (lf 107761535320076) (lf 7047159865) (lf 7047159865))) (node (node (lf 1220629) (lf 900815593925050414) (lf 1220629) (lf 1220629)) (node (lf 101716973658265) (lf 963869282075574302) (lf 101716973658265) (lf 101716973658265)) (node (lf 16980386013) (lf 15570526312) (lf 16980386013) (lf 16980386013)) (node (lf 3375389) (lf 7305658333195195957270) (lf 3375389) (lf 3375389))) (node (node (lf 972878684850667656) (lf 9297843639466133225488) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1614019) (lf 8265042159511796252716) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 140749837656120) (lf 15638241445) (lf 15638241445)) (node (lf 3539277) (lf 16510550104) (lf 3539277) (lf 3539277)))) (node (node (node (lf 9597689991) (lf 878287699444989976) (lf 140753999134836) (lf 9597689991)) (node (lf 11611234443) (lf 1080956279747117080) (lf 11611234443) (lf 11611234443)) (node (lf 14966907023) (lf 1130537656016338952) (lf 14966907023) (lf 14966907023)) (node (lf 1080995317913796782) (lf 639585919246123016) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 95117487743109) (lf 109962102112286) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339638579221) (lf 7895990175650529263644) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510288983) (lf 1130494775867523092) (lf 6510288983) (lf 6510288983)) (node (lf 141304224719069) (lf 891789697402585100) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537345173) (lf 963869287243235380) (lf 10537345173) (lf 10537345173)) (node (lf 1564843) (lf 1135030259721961502) (lf 1564843) (lf 1564843)) (node (lf 53332555800657) (lf 1130511269615927332) (lf 53332555800657) (lf 53332555800657)) (node (lf 3309861) (lf 17181212708) (lf 3309861) (lf 3309861))) (node (node (lf 990895282651873428) (lf 900799095143383056) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 14430052551) (lf 8265042160611307880494) (lf 14430052551) (lf 14430052551)) (node (lf 16577798375) (lf 135253084823620) (lf 16577798375) (lf 16577798375)) (node (lf 3514795) (lf 1153012775078117412) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 1153052358839484472) (lf 1597573)) (node (lf 10773348923200854310916) (lf 6641611572038928285712) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874309) (lf 8855337980866691924032) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789159081) (lf 118757658394704) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9740205143287027277828) (lf 1008889885857439768) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 846771849111306380) (lf 7379562404179991855128) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5839151123) (lf 1130512367516958732) (lf 5839151123) (lf 5839151123)) (node (lf 140753663541480) (lf 1153012773199069192) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11745222791) (lf 117660831776854) (lf 11745222791) (lf 11745222791)) (node (lf 101716973625493) (lf 9298167905236374257692) (lf 101716973625493) (lf 101716973625493)) (node (lf 761939) (lf 1130511268676403222) (lf 761939) (lf 761939)) (node (lf 1157563658807279808) (lf 17181032462) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 963853893275631750) (lf 1008916280780783688) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8389107741) (lf 1008911880922333248) (lf 8389107741) (lf 8389107741)) (node (lf 1892581) (lf 1130512369261789222) (lf 1892581) (lf 1892581)) (node (lf 3424567) (lf 17181376568) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3539327) (lf 8781623064364780814404) (lf 1409392645)) (node (lf 3154436103) (lf 8855446040869469945872) (lf 3154436103) (lf 3154436103)) (node (lf 119310502109321) (lf 698134917183275016) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727060930605) (lf 1130533263338471512) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 110512261243017) (lf 878297595318222876) (lf 110512261243017) (lf 110512261243017)) (node (lf 131404458746023) (lf 774704900767727644) (lf 131404458746023) (lf 131404458746023)) (node (lf 16443449493) (lf 10403037198) (lf 16443449493) (lf 16443449493)) (node (lf 16980549813) (lf 135249057677320) (lf 16980549813) (lf 16980549813))) (node (node (lf 79724123619464) (lf 900827139401121836) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362543157) (lf 1008900880973791262) (lf 4362543157) (lf 4362543157)) (node (lf 1728667) (lf 12349300792) (lf 1728667) (lf 1728667)) (node (lf 3326217) (lf 9002839851673342902292) (lf 3326217) (lf 3326217))) (node (node (lf 101715094462613) (lf 1135039060579942512) (lf 101715094462613) (lf 101715094462613)) (node (lf 141300197728441) (lf 7084360466799689891884) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315726437) (lf 882806692436803640) (lf 7315726437) (lf 7315726437)) (node (lf 3227973) (lf 17181491270) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7231862348606289805445) (lf 864780748316999696) (lf 1062977062656868432) (lf 7231862348606289805445)) (node (lf 101716168319113) (lf 810731499300306968) (lf 101716168319113) (lf 101716168319113)) (node (lf 7315529741) (lf 1130512367248523272) (lf 7315529741) (lf 7315529741)) (node (lf 1135039063399366828) (lf 1099009161364930670) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 24740957888523) (lf 1135014318951071772) (lf 24740957888523) (lf 24740957888523)) (node (lf 7583834129) (lf 1134999475544096796) (lf 7583834129) (lf 7583834129)) (node (lf 135804250415303) (lf 1130533258372415502) (lf 135804250415303) (lf 135804250415303)) (node (lf 206715166064696) (lf 129751768203276) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 10182836931263069331474) (lf 1008913530592428078) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 101716906541208) (lf 900825483422728222) (lf 101716906541208) (lf 101716906541208)) (node (lf 16980353181) (lf 16846258284) (lf 16980353181) (lf 16980353181)) (node (lf 3490077) (lf 140747555340310) (lf 3490077) (lf 3490077))) (node (node (lf 253979) (lf 6420169578360718196752) (lf 253979) (lf 253979)) (node (lf 1613893) (lf 9298122878036193493036) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 107762542051396) (lf 16443547845) (lf 16443547845)) (node (lf 3408215) (lf 134155988795496) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10134610055) (lf 92369916723224) (lf 10134610055) (lf 10134610055)) (node (lf 8633859947400709554314) (lf 7084324427007554584600) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 122059348295822) (lf 140754333794312) (lf 122059348295822) (lf 122059348295822)) (node (lf 62129856913489) (lf 7305586267904576503816) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 702640716170477700) (lf 123151745310750) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64325255864357) (lf 7379508363183486566428) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288969) (lf 1130511268542185492) (lf 6510288969) (lf 6510288969)) (node (lf 9445872513899808129212) (lf 1071933684510752780) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 99516339626117) (lf 1008913530995081268) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466523) (lf 864785697729937452) (lf 1466523) (lf 1466523)) (node (lf 1585320401457315920) (lf 1130522264732368932) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227943) (lf 11140726822) (lf 3227943) (lf 3227943))) (node (node (lf 10551960965571011592206) (lf 774711504548495376) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15503909063) (lf 9298122879135705120814) (lf 15503909063) (lf 15503909063)) (node (lf 16040911047) (lf 108862053679174) (lf 16040911047) (lf 16040911047)) (node (lf 3211625) (lf 882796791798988838) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1597575) (lf 3391869) (lf 8560181070686570725444) (lf 1597575)) (node (lf 95119098552453) (lf 8264925050528321617936) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259970569) (lf 9298122889031309770816) (lf 57729259970569) (lf 57729259970569)) (node (lf 1049465172316979368) (lf 129752774836304) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 92919001325703) (lf 1080953530968047640) (lf 92919001325703) (lf 92919001325703)) (node (lf 8707709974640019669132) (lf 9298023787849274884120) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309215443) (lf 1044920335097200652) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 7969876220142187741192) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140973581) (lf 131954482937968) (lf 1140973581) (lf 1140973581)) (node (lf 6936804533563976614036) (lf 98967321215006) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12765570287955020955674) (lf 137998776270870) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3219847) (lf 1071934784022380558) (lf 3219847) (lf 3219847))) (node (node (lf 117657878806662) (lf 1135017070347386952) (lf 117657878806662) (lf 117657878806662)) (node (lf 16980123837) (lf 1080973873006903368) (lf 16980123837) (lf 16980123837)) (node (lf 1876131) (lf 1130522264866586662) (lf 1876131) (lf 1876131)) (node (lf 3440955) (lf 127556503011396) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630683653) (lf 684626312694005776) (lf 1044943972181082182) (lf 4630683653)) (node (lf 127004935774343) (lf 756690509505986584) (lf 127004935774343) (lf 127004935774343)) (node (lf 972888033719779464) (lf 1130484879457419272) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 139104396091627) (lf 138005219835992) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7379454317793297612932) (lf 900809546141335580) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1071952929991475342) (lf 900805692213149724) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 990910679371776148) (lf 747682759824424974) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16577872102) (lf 1153051256106614792) (lf 16577872102) (lf 16577872102))) (node (node (lf 1204243) (lf 1008913530458210348) (lf 1204243) (lf 1204243)) (node (lf 532537) (lf 864786790262095902) (lf 532537) (lf 532537)) (node (lf 1810525) (lf 13288128539) (lf 1810525) (lf 1810525)) (node (lf 3244303) (lf 140747421122580) (lf 3244303) (lf 3244303))) (node (node (lf 101715094446217) (lf 6346364587667236257808) (lf 101715094446217) (lf 101715094446217)) (node (lf 140750441922748) (lf 8855247897879028072492) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315693637) (lf 138001057972280) (lf 7315693637) (lf 7315693637)) (node (lf 3211591) (lf 15972810832) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617319431) (lf 1008885487810928656) (lf 1099008059235991632) (lf 2617319431)) (node (lf 828755251310133384) (lf 1008889885857398808) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12249052440094292082700) (lf 1130522262853320712) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 13503521126143666995246) (lf 140753461534830) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 3020038157) (lf 94562496643102) (lf 3020038157) (lf 3020038157)) (node (lf 1369155863667114000) (lf 7379472334386467536924) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 9076798002144061571270) (lf 135250333253646) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056427) (lf 6789140486433576091660) (lf 2056427) (lf 2056427))) (node (node (lf 86321931657363) (lf 1080971124630487086) (lf 86321931657363) (lf 86321931657363)) (node (lf 417835) (lf 1135012667535654942) (lf 417835) (lf 417835)) (node (lf 6510338079) (lf 2015387) (lf 6510338079) (lf 6510338079)) (node (lf 3440927) (lf 107763145932836) (lf 3440927) (lf 3440927))) (node (node (lf 1286173) (lf 8264843985735028801552) (lf 1286173) (lf 1286173)) (node (lf 13490495621) (lf 7379508373079091216430) (lf 13490495621) (lf 13490495621)) (node (lf 1892455) (lf 1044942876092203076) (lf 1892455) (lf 1892455)) (node (lf 3211609) (lf 16510713964) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13355901063) (lf 878296495538143256) (lf 13355901063) (lf 13355901063)) (node (lf 7315234859) (lf 9297933715856727310360) (lf 7315234859) (lf 7315234859)) (node (lf 1071978770662473870) (lf 698140415009931276) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7584194665) (lf 101164197019656) (lf 7584194665) (lf 7584194665))) (node (node (lf 774704907479523460) (lf 138549404860446) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 93089501971846011145191444) (lf 7379562406379015110684) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101272279) (lf 1130522263658627092) (lf 15101272279) (lf 15101272279)) (node (lf 3129438) (lf 8707836057283482812428) (lf 3129438) (lf 3129438))) (node (node (lf 6641530511650192507012) (lf 900825489529700416) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2056347) (lf 1135001675372658732) (lf 2056347) (lf 2056347)) (node (lf 1153045214564942040) (lf 1130533259848810532) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391789) (lf 134151559610406) (lf 3391789) (lf 3391789))) (node (node (lf 1335331) (lf 900812294115098640) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 7896071253637961613364) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 1044943975603830854) (lf 15503777959) (lf 15503777959)) (node (lf 3244397) (lf 1071947978161913894) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 90117) (lf 3342703) (lf 1062950674377605176) (lf 90117)) (node (lf 1351843) (lf 6420241635954756255760) (lf 1351843) (lf 1351843)) (node (lf 48933703852103) (lf 8265105214304626065460) (lf 48933703852103) (lf 48933703852103)) (node (lf 13282160193960349040712) (lf 1130534361642156102) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13745036271621) (lf 864780748853870616) (lf 13745036271621) (lf 13745036271621)) (node (lf 90673421238057828838834188) (lf 8855220865286147522584) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6510223377) (lf 747682759690207244) (lf 6510223377) (lf 6510223377)) (node (lf 141303419363565) (lf 127552476479496) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9961448974183116652550) (lf 95668787241006) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716973740197) (lf 8265042150715703230492) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441666201) (lf 1130537656821645332) (lf 119311441666201) (lf 119311441666201)) (node (lf 141304224555201) (lf 108861181181966) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 5838675991) (lf 1008913531800387648) (lf 5838675991) (lf 5838675991)) (node (lf 4362575901) (lf 1080959579355742254) (lf 4362575901) (lf 4362575901)) (node (lf 140752589652184) (lf 135250937339940) (lf 140752589652184) (lf 140752589652184)) (node (lf 3309873) (lf 12348686392) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597587) (lf 3539325) (lf 1062957271447371844) (lf 1597587)) (node (lf 125906229502117) (lf 8265006115321614434320) (lf 125906229502117) (lf 125906229502117)) (node (lf 119310502125765) (lf 8855401035659521736776) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726091) (lf 138005084799056) (lf 15906726091) (lf 15906726091))) (node (node (lf 110510650499205) (lf 89620666892316) (lf 110510650499205) (lf 110510650499205)) (node (lf 7449468971) (lf 8265105198911463276568) (lf 7449468971) (lf 7449468971)) (node (lf 14564352149) (lf 1130534357749841932) (lf 14564352149) (lf 14564352149)) (node (lf 2007157) (lf 8707754990291166740488) (lf 2007157) (lf 2007157))) (node (node (lf 1140957193) (lf 810742494416699427) (lf 1140957193) (lf 1140957193)) (node (lf 9002857885867424645268) (lf 131952670539806) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810587) (lf 1130534358420930582) (lf 1810587) (lf 1810587)) (node (lf 3482023) (lf 107762072190996) (lf 3482023) (lf 3482023))) (node (node (lf 48929945346057) (lf 1135024766928781398) (lf 48929945346057) (lf 48929945346057)) (node (lf 16980091053) (lf 1135039058768003184) (lf 16980091053) (lf 16980091053)) (node (lf 1990891) (lf 1071947981182058534) (lf 1990891) (lf 1990891)) (node (lf 3408193) (lf 17181474884) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221568645) (lf 92369916657680) (lf 1153040265150922822) (lf 13221568645)) (node (lf 1035923583015338118) (lf 7379400274593406222360) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 747682759421771784) (lf 1663051) (lf 1663051)) (node (lf 139104396091565) (lf 1099005862830047336) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9597722763) (lf 963877533110681628) (lf 9597722763) (lf 9597722763)) (node (lf 7583686701) (lf 774711505353801756) (lf 7583686701) (lf 7583686701)) (node (lf 1761367) (lf 85221681266702) (lf 1761367) (lf 1761367)) (node (lf 7852597337) (lf 90169349013516) (lf 7852597337) (lf 7852597337))) (node (node (lf 12013723795) (lf 810743601377476654) (lf 12013723795) (lf 12013723795)) (node (lf 4362543129) (lf 1135002771930857502) (lf 4362543129) (lf 4362543129)) (node (lf 761885) (lf 2056272) (lf 761885) (lf 761885)) (node (lf 3408153) (lf 130851950936086) (lf 3408153) (lf 3408153))) (node (node (lf 972861642219094152) (lf 7895891089861657165840) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 581699) (lf 8855301941074556616748) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 1130537659237564472) (lf 15906709733) (lf 15906709733)) (node (lf 3391821) (lf 129756868477016) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2617434119) (lf 1134996725959720976) (lf 17181884496) (lf 2617434119)) (node (lf 1400875) (lf 864783497632940056) (lf 1400875) (lf 1400875)) (node (lf 16040681671) (lf 1071941932593037320) (lf 16040681671) (lf 16040681671)) (node (lf 16175194287) (lf 6789032397843495747592) (lf 16175194287) (lf 16175194287))) (node (node (lf 95117487743115) (lf 107214463729694) (lf 95117487743115) (lf 95117487743115)) (node (lf 16308920467) (lf 6641611578635998052380) (lf 16308920467) (lf 16308920467)) (node (lf 9076798001593970114710) (lf 738675560972320788) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711436585126035516) (lf 8707691942095406694412) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 12147925139) (lf 900818886352863267) (lf 12147925139) (lf 12147925139)) (node (lf 1548443) (lf 1080981565829988382) (lf 1548443) (lf 1548443)) (node (lf 1843423) (lf 1130494776941264932) (lf 1843423) (lf 1843423)) (node (lf 3195173) (lf 130852890460196) (lf 3195173) (lf 3195173))) (node (node (lf 85837127663780156267462668) (lf 783705503086919696) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12027736542807803314182) (lf 7896071250339426730030) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927719) (lf 1130534361507938372) (lf 7449927719) (lf 7449927719)) (node (lf 3375457) (lf 17181868148) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 1108004267937693752) (lf 1138821)) (node (lf 1351717) (lf 8264916043329066860560) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 9298239976024551850036) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789388489) (lf 138005219688518) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9740205138888510980100) (lf 900827138058944536) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130304812884133) (lf 8264952076524132401176) (lf 130304812884133) (lf 130304812884133)) (node (lf 62127843385361) (lf 882790748511567884) (lf 62127843385361) (lf 62127843385361)) (node (lf 1153054011731837160) (lf 17180983304) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731956871) (lf 109962438402120) (lf 9731956871) (lf 9731956871)) (node (lf 134702322573461) (lf 8855401011470265925660) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709622395033) (lf 738675561106538518) (lf 123709622395033) (lf 123709622395033)) (node (lf 141304157438144) (lf 130851414065166) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 118207768879251) (lf 1135012667535679552) (lf 118207768879251) (lf 118207768879251)) (node (lf 8389107765) (lf 1008905283852566580) (lf 8389107765) (lf 8389107765)) (node (lf 827427) (lf 882796796832153638) (lf 827427) (lf 827427)) (node (lf 3506485) (lf 130854232637496) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1409359877) (lf 3441023) (lf 140750642348100) (lf 1409359877)) (node (lf 8412526037914533249156) (lf 8265042144118633463824) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 119310502125705) (lf 9298167937122211463254) (lf 119310502125705) (lf 119310502125705)) (node (lf 9224444023324234301610) (lf 17181925456) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 92919001391241) (lf 774708756574732316) (lf 92919001391241) (lf 92919001391241)) (node (lf 25841409253391) (lf 9298167903037351002136) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832836757) (lf 138005219213324) (lf 14832836757) (lf 14832836757)) (node (lf 16443662517) (lf 1062924286098538504) (lf 16443662517) (lf 16443662517))) (node (node (lf 10035389073414974177288) (lf 878307491996762156) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 170428060811286) (lf 864785690750451742) (lf 170428060811286) (lf 170428060811286)) (node (lf 1826971) (lf 16845668388) (lf 1826971) (lf 1826971)) (node (lf 3211529) (lf 134150351650836) (lf 3211529) (lf 3211529))) (node (node (lf 10330573028832560988180) (lf 1135030259721961539) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1581121) (lf 7895990184446622285868) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 135251071557670) (lf 1990819) (lf 1990819)) (node (lf 3547567) (lf 129755660517446) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 783715955024183312) (lf 1071975465952673872) (lf 11074183301)) (node (lf 101716168335497) (lf 92369177526296) (lf 101716168335497) (lf 101716168335497)) (node (lf 6241787973) (lf 882790748243132424) (lf 6241787973) (lf 6241787973)) (node (lf 1080994218402152620) (lf 1130534364192292972) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 13624270987) (lf 1080953531236483100) (lf 13624270987) (lf 13624270987)) (node (lf 4362444817) (lf 963862689703706652) (lf 4362444817) (lf 4362444817)) (node (lf 12617996333166656897046) (lf 1044920335231418382) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 206715971502168) (lf 9395896332) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 15944596496403) (lf 900827139535339566) (lf 15944596496403) (lf 15944596496403)) (node (lf 106115288604825) (lf 1008905279020367902) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101304989) (lf 16846225512) (lf 15101304989) (lf 15101304989)) (node (lf 3391773) (lf 1107976777864888342) (lf 3391773) (lf 3391773))) (node (node (lf 972878684850651272) (lf 702640708720492560) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1630403) (lf 8855337969871575646252) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 140754334187576) (lf 16443613413) (lf 16443613413)) (node (lf 3178833) (lf 17181638744) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10134560903) (lf 89620398456856) (lf 10134560903) (lf 10134560903)) (node (lf 15772000427) (lf 1134999475275661336) (lf 15772000427) (lf 15772000427)) (node (lf 16040648847) (lf 135250333204488) (lf 16040648847) (lf 16040648847)) (node (lf 1974385) (lf 81372987424776) (lf 1974385) (lf 1974385))) (node (node (lf 95118293082253) (lf 109964249595934) (lf 95118293082253) (lf 95118293082253)) (node (lf 64325255864371) (lf 8264925057125391384604) (lf 64325255864371) (lf 64325255864371)) (node (lf 5973401673) (lf 828747553519894548) (lf 5973401673) (lf 5973401673)) (node (lf 141304224653533) (lf 972854491232206860) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 99516071190661) (lf 1008905279020367907) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564827) (lf 1135039055815114782) (lf 1564827) (lf 1564827)) (node (lf 12986944728738600517712) (lf 891802896575283236) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326245) (lf 101166210285606) (lf 3326245) (lf 3326245))) (node (node (lf 990895282651873420) (lf 1008885487810887696) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 15503794375) (lf 8855337970971087274030) (lf 15503794375) (lf 15503794375)) (node (lf 15638257863) (lf 138005219672132) (lf 15638257863) (lf 15638257863)) (node (lf 3539297) (lf 1107986674409209892) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1108019661100711992) (lf 1138823)) (node (lf 10773348927598900822020) (lf 7084333429808762830864) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535120437257) (lf 9298059838636526469184) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992019110461640) (lf 138003205521488) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 84122371432583) (lf 1008895936929988632) (lf 84122371432583) (lf 84122371432583)) (node (lf 1062952877763674276) (lf 7896071238244798824472) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1761491) (lf 85221547048972) (lf 1761491) (lf 1761491)) (node (lf 140753663525096) (lf 1107986672530161672) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 783705509597364358) (lf 123156577935456) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702591025317) (lf 9298239962830412316700) (lf 134702591025317) (lf 134702591025317)) (node (lf 761931) (lf 891797948437413910) (lf 761931) (lf 761931)) (node (lf 3162371) (lf 1153022669206519822) (lf 3162371) (lf 3162371))) (node (node (lf 117657945956498) (lf 1080973872671359048) (lf 117657945956498) (lf 117657945956498)) (node (lf 12953559221) (lf 1080969474960392256) (lf 12953559221) (lf 12953559221)) (node (lf 1925349) (lf 91269867634726) (lf 1925349) (lf 1925349)) (node (lf 3522871) (lf 108864805060676) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483134469) (lf 105564055560256) (lf 1153040265016705092) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 9298167898639304491024) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128106595131529) (lf 1130480481410842632) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584194605) (lf 1071975468972752984) (lf 7584194605) (lf 7584194605))) (node (node (lf 6198790635083801870468) (lf 810737553593761820) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 131403384938639) (lf 783712100156686364) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832672917) (lf 16845488142) (lf 14832672917) (lf 14832672917)) (node (lf 16443547829) (lf 140746615816200) (lf 16443547829) (lf 16443547829))) (node (node (lf 9731948684) (lf 963864889196724268) (lf 9731948684) (lf 9731948684)) (node (lf 3825639449) (lf 1080958476085461022) (lf 3825639449) (lf 3825639449)) (node (lf 2056395) (lf 16845832248) (lf 2056395) (lf 2056395)) (node (lf 3195149) (lf 1107986673335468052) (lf 3195149) (lf 3195149))) (node (node (lf 101715094462601) (lf 5756068777307456864272) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115624304824) (lf 7379508371979579588652) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852597349) (lf 1130511270958104632) (lf 7852597349) (lf 7852597349)) (node (lf 3293509) (lf 14496235600) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1105927) (lf 878307490117713936) (lf 1071984262045827152) (lf 1105927)) (node (lf 128105521160357) (lf 864774695634059288) (lf 128105521160357) (lf 128105521160357)) (node (lf 7315628101) (lf 85221278613512) (lf 7315628101) (lf 7315628101)) (node (lf 1957999) (lf 1130537662861443182) (lf 1957999) (lf 1957999))) (node (node (lf 1946263563) (lf 11275624478) (lf 1946263563) (lf 1946263563)) (node (lf 1369155863667130412) (lf 6420241642551826022428) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 119311441649815) (lf 1071941932995690510) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693417238545760312) (lf 134149814779916) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 10182836929063844724740) (lf 1080959575597105187) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105565532782744) (lf 963875879145439262) (lf 105565532782744) (lf 105565532782744)) (node (lf 1826911) (lf 15973179502) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 1153040261929697302) (lf 3522845) (lf 3522845))) (node (node (lf 1286299) (lf 6641530507245635469328) (lf 1286299) (lf 1286299)) (node (lf 4899512325) (lf 8855446056262632734764) (lf 4899512325) (lf 4899512325)) (node (lf 16443547813) (lf 138001863278660) (lf 16443547813) (lf 16443547813)) (node (lf 3424599) (lf 16510681192) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11208351879) (lf 774702701744513048) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 7379472332187444281368) (lf 1417261) (lf 1417261)) (node (lf 130855441318030) (lf 698136016963354636) (lf 130855441318030) (lf 130855441318030)) (node (lf 7584211049) (lf 675614716265152520) (lf 7584211049) (lf 7584211049))) (node (node (lf 774698310208405636) (lf 123158389325854) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64325255864341) (lf 8264952078723155656732) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510288921) (lf 85222083919892) (lf 6510288921) (lf 6510288921)) (node (lf 9335178535360133824700) (lf 1098955282677628940) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10537312389) (lf 1080962877555081268) (lf 10537312389) (lf 10537312389)) (node (lf 2056371) (lf 900814494748966956) (lf 2056371) (lf 2056371)) (node (lf 1585320401323098192) (lf 1044925283906158628) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3260711) (lf 118758396592166) (lf 3260711) (lf 3260711))) (node (node (lf 1288081172555055126) (lf 783718703803252752) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 14430036103) (lf 8855446057362144362542) (lf 14430036103) (lf 14430036103)) (node (lf 16040911015) (lf 138001997496390) (lf 16040911015) (lf 16040911015)) (node (lf 3228009) (lf 7969876236634862157862) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1204363) (lf 3416479) (lf 9002902928456405270596) (lf 1204363)) (node (lf 125905692598437) (lf 8855220860888101011472) (lf 125905692598437) (lf 125905692598437)) (node (lf 57730333810761) (lf 8855446067257749012544) (lf 57730333810761) (lf 57730333810761)) (node (lf 1080992019110232232) (lf 138004547862608) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 110511187370119) (lf 1080971123154092056) (lf 110511187370119) (lf 110511187370119)) (node (lf 1062952877763625100) (lf 7896107267041817853976) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430134419) (lf 1130531059214909452) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 8707745983091911983112) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361898509) (lf 138549740724348) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857885867424759972) (lf 105564391079966) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827037) (lf 972862741730230294) (lf 1827037) (lf 1827037)) (node (lf 3227907) (lf 140753998299150) (lf 3227907) (lf 3227907))) (node (node (lf 1253401) (lf 1008923970718318659) (lf 1253401) (lf 1253401)) (node (lf 12685058221) (lf 1135017068535447624) (lf 12685058221) (lf 12685058221)) (node (lf 1925351) (lf 1044926383417786406) (lf 1925351) (lf 1925351)) (node (lf 3506491) (lf 129755526299716) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630814725) (lf 878285499884830736) (lf 1062958370958999622) (lf 4630814725)) (node (lf 783718705347707014) (lf 6346382606463792283672) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1044945627757707400) (lf 10402988040) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507057873069) (lf 1062977065811017832) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7379454317793767399558) (lf 900805692213452828) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1071961176664260750) (lf 963856087935860764) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098999269854691476) (lf 1130504671069667342) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16577872086) (lf 140753998249992) (lf 16577872086) (lf 16577872086))) (node (node (lf 1543675923) (lf 1080958479508570156) (lf 1543675923) (lf 1543675923)) (node (lf 466969) (lf 900815587817930782) (lf 466969) (lf 466969)) (node (lf 794717) (lf 13288824902) (lf 794717) (lf 794717)) (node (lf 3457297) (lf 1153051256911921172) (lf 3457297) (lf 3457297))) (node (node (lf 119307280490633) (lf 6420151563962208682000) (lf 119307280490633) (lf 119307280490633)) (node (lf 140750441922744) (lf 9297969755648862617644) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315693605) (lf 1130522266074546232) (lf 7315693605) (lf 7315693605)) (node (lf 3227975) (lf 16375513168) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4764803079) (lf 1008913528579162128) (lf 140753326932048) (lf 4764803079)) (node (lf 1044936279962468516) (lf 1080947480969068568) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12249124497688330010636) (lf 1044920334828765192) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 16175194347) (lf 138005220065396) (lf 16175194347) (lf 16175194347))) (node (node (lf 1946263557) (lf 107213926793246) (lf 1946263557) (lf 1946263557)) (node (lf 1466419) (lf 7895981168451274506268) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 138005219229710) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072701) (lf 738667310071709708) (lf 2072701) (lf 2072701))) (node (node (lf 99516071190675) (lf 1135002774548742190) (lf 99516071190675) (lf 99516071190675)) (node (lf 1414163271698956314) (lf 1008916274136809502) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 778327) (lf 2056438) (lf 778327) (lf 778327)) (node (lf 3473695) (lf 108862657576996) (lf 3473695) (lf 3473695))) (node (node (lf 10478020865789331144716) (lf 8855139796094808195088) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1026930679425286276) (lf 8264952088618760306734) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449944167) (lf 1130531062973005892) (lf 7449944167) (lf 7449944167)) (node (lf 3359067) (lf 17181802604) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13356032135) (lf 783709901133471768) (lf 13356032135) (lf 13356032135)) (node (lf 3020201997) (lf 6641611576436974796824) (lf 3020201997) (lf 3020201997)) (node (lf 6510223433) (lf 10403020812) (lf 6510223433) (lf 6510223433)) (node (lf 7584194641) (lf 107761266884616) (lf 7584194641) (lf 7584194641))) (node (node (lf 1171471) (lf 138546787147806) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 7896071240443822080028) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564384969) (lf 1044920335634071572) (lf 14564384969) (lf 14564384969)) (node (lf 25636487262) (lf 82472901722126) (lf 25636487262) (lf 25636487262))) (node (node (lf 1237015) (lf 900827140743299136) (lf 1237015) (lf 1237015)) (node (lf 9224227824150015983770) (lf 810743601713020974) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123709958095064) (lf 1071946881670430756) (lf 123709958095064) (lf 123709958095064)) (node (lf 3457325) (lf 16510140454) (lf 3457325) (lf 3457325))) (node (node (lf 303139) (lf 963862688898400272) (lf 303139) (lf 303139)) (node (lf 44535120453701) (lf 8265006135112823734324) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266164902) (lf 1130531063107223622) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162479) (lf 1108019659892752422) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 1071957873766563896) (lf 155653)) (node (lf 1368227) (lf 6641602564839673528336) (lf 1368227) (lf 1368227)) (node (lf 57729796874311) (lf 8855401024664405458996) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789404873) (lf 1098987171132375110) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 40133852274697) (lf 878307490654584856) (lf 40133852274697) (lf 40133852274697)) (node (lf 95119232770189) (lf 9297942723055982067736) (lf 95119232770189) (lf 95119232770189)) (node (lf 7583965201) (lf 1130494775330652172) (lf 7583965201) (lf 7583965201)) (node (lf 141303419363561) (lf 130851011411976) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 96216999387275) (lf 107214062026798) (lf 96216999387275) (lf 96216999387275)) (node (lf 101716973740181) (lf 8855337961075482624028) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101272265) (lf 138005219278868) (lf 15101272265) (lf 15101272265)) (node (lf 141303419248833) (lf 9530114062) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 2080563219) (lf 1080969471201902627) (lf 2080563219) (lf 2080563219)) (node (lf 8389140541) (lf 1135002774884286510) (lf 8389140541) (lf 8389140541)) (node (lf 843877) (lf 138005219409956) (lf 843877) (lf 843877)) (node (lf 3375413) (lf 118759604551736) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 1071964470836330564) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 8855301925681393827856) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128106595147973) (lf 9298167929425630068808) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726059) (lf 16510050384) (lf 15906726059) (lf 15906726059))) (node (node (lf 92919001325701) (lf 85766403506204) (lf 92919001325701) (lf 92919001325701)) (node (lf 3154436111) (lf 8855401009271242670104) (lf 3154436111) (lf 3154436111)) (node (lf 14161584277) (lf 1098963530625744908) (lf 14161584277) (lf 14161584277)) (node (lf 8389566517) (lf 9002902895471056437256) (lf 8389566517) (lf 8389566517))) (node (node (lf 44531361882121) (lf 810742501865848876) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825524759) (lf 138549740404766) (lf 3825524759) (lf 3825524759)) (node (lf 1827027) (lf 1130537656955863062) (lf 1827027) (lf 1827027)) (node (lf 3514795) (lf 9932767252) (lf 3514795) (lf 3514795))) (node (node (lf 31337759285257) (lf 1080987066810892384) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980091037) (lf 6641611587432091074604) (lf 16980091037) (lf 16980091037)) (node (lf 1925315) (lf 1130534359494672422) (lf 1925315) (lf 1925315)) (node (lf 3440961) (lf 13288210502) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000375941) (lf 774708755769425936) (lf 140753998757958) (lf 10000375941)) (node (lf 101716168335525) (lf 8264843990133075312664) (lf 101716168335525) (lf 101716168335525)) (node (lf 1925323) (lf 1130494775062216712) (lf 1925323) (lf 1925323)) (node (lf 139104127590573) (lf 1130537662458789992) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11476770955) (lf 1008895937198424092) (lf 11476770955) (lf 11476770955)) (node (lf 4362461201) (lf 783718704608559132) (lf 4362461201) (lf 4362461201)) (node (lf 48934106488855) (lf 137998239399950) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852597305) (lf 91268860657676) (lf 7852597305) (lf 7852597305))) (node (node (lf 14161207443) (lf 864786790262095907) (lf 14161207443) (lf 14161207443)) (node (lf 106115288703145) (lf 864790088797028382) (lf 106115288703145) (lf 106115288703145)) (node (lf 8389369885) (lf 14496784472) (lf 8389369885) (lf 8389369885)) (node (lf 3424537) (lf 16510009366) (lf 3424537) (lf 3424537))) (node (node (lf 972878684850667668) (lf 8264825971336519286800) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 614467) (lf 9298023798844391161900) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 135252278706203) (lf 16443580645) (lf 16443580645)) (node (lf 3457357) (lf 130856380121176) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4764917767) (lf 1135014318145765392) (lf 140753999036520) (lf 4764917767)) (node (lf 3154485291) (lf 900812294651969560) (lf 3154485291) (lf 3154485291)) (node (lf 13624729743) (lf 1130534357481406472) (lf 13624729743) (lf 13624729743)) (node (lf 16040943791) (lf 630578719991365640) (lf 16040943791) (lf 16040943791))) (node (node (lf 95118293049483) (lf 105564055535646) (lf 95118293049483) (lf 95118293049483)) (node (lf 1089970077883973778) (lf 7084333436405832597532) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1777753) (lf 1130493676355878932) (lf 1777753) (lf 1777753)) (node (lf 14020088509751603462204) (lf 1107986672798597132) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 86321931657349) (lf 900818892459933748) (lf 86321931657349) (lf 86321931657349)) (node (lf 2056381) (lf 1135024762163740702) (lf 2056381) (lf 2056381)) (node (lf 1827031) (lf 1130504672546062372) (lf 1827031) (lf 1827031)) (node (lf 3227941) (lf 134151425392676) (lf 3227941) (lf 3227941))) (node (node (lf 846763051944411276) (lf 810727101253795856) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 98531217821732469624815622) (lf 8265006131814288850990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 1098986071620747332) (lf 6912794663) (lf 6912794663)) (node (lf 3408225) (lf 2097398) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1108013064030847032) (lf 1204357)) (node (lf 10773132750418740527108) (lf 8855211853688846254096) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259986953) (lf 7896107289032050409536) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388457) (lf 140750777180230) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9740205143286557491204) (lf 963853888912908312) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130303739076749) (lf 8855247886883911794712) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192721) (lf 1130511268005314572) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507124990184) (lf 7305658325498614562824) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 11745239183) (lf 109964250382408) (lf 11745239183) (lf 11745239183)) (node (lf 103916265447589) (lf 9298122869240100470812) (lf 103916265447589) (lf 103916265447589)) (node (lf 1008925627905540248) (lf 747682760361295894) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1157563658807279808) (lf 134149948997646) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 118207768879239) (lf 1135014321366990912) (lf 118207768879239) (lf 118207768879239)) (node (lf 4094009373) (lf 1080962877890625588) (lf 4094009373) (lf 4094009373)) (node (lf 843843) (lf 1130511269750145062) (lf 843843) (lf 843843)) (node (lf 3359031) (lf 134152767569976) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483101701) (lf 3473791) (lf 8560262135479863541828) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 8855337954478412857360) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128106595147913) (lf 9298239994716249522262) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 1044953871208480856) (lf 1941613) (lf 1941613))) (node (node (lf 110511187435657) (lf 878296495806578716) (lf 110511187435657) (lf 110511187435657)) (node (lf 61026049810471) (lf 9298239960631389061144) (lf 61026049810471) (lf 61026049810471)) (node (lf 16443449541) (lf 140747891376140) (lf 16443449541) (lf 16443449541)) (node (lf 16980549861) (lf 1071931485487497224) (lf 16980549861) (lf 16980549861))) (node (node (lf 79724190736521) (lf 900814494413422636) (lf 79724190736521) (lf 79724190736521)) (node (lf 170428060712982) (lf 900814488306286622) (lf 170428060712982) (lf 170428060712982)) (node (lf 1728715) (lf 11141341222) (lf 1728715) (lf 1728715)) (node (lf 3227913) (lf 16509992980) (lf 3227913) (lf 3227913))) (node (node (lf 10330573028832560971784) (lf 1135030264486920288) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 175926223011896) (lf 8264925065921484406828) (lf 175926223011896) (lf 175926223011896)) (node (lf 8929278100447367282850) (lf 138005219426342) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178821) (lf 130855172161606) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221666949) (lf 878297594512916496) (lf 135254426452048) (lf 13221666949)) (node (lf 128105521160359) (lf 774702701744472088) (lf 128105521160359) (lf 128105521160359)) (node (lf 7315529797) (lf 1130511267736879112) (lf 7315529797) (lf 7315529797)) (node (lf 1135039063399415980) (lf 1130537662727225452) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 7453250302387237781643) (lf 1080971123422527516) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583834157) (lf 1008898685977493532) (lf 7583834157) (lf 7583834157)) (node (lf 119311441748167) (lf 1130531059349127182) (lf 119311441748167) (lf 119311441748167)) (node (lf 206715971502136) (lf 118756651761676) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 29139004465171) (lf 1008901980485435427) (lf 29139004465171) (lf 29139004465171)) (node (lf 105565532881064) (lf 1080962874132037662) (lf 105565532881064) (lf 105565532881064)) (node (lf 2072797) (lf 15838576667) (lf 2072797) (lf 2072797)) (node (lf 3440925) (lf 1107986673469685782) (lf 3440925) (lf 3440925))) (node (node (lf 1269787) (lf 756690508969115664) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 9298059827641410191404) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 891820488761327684) (lf 15906676933) (lf 15906676933)) (node (lf 3244369) (lf 129757942218856) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11208302727) (lf 83567380250648) (lf 11208302727) (lf 11208302727)) (node (lf 11745452171) (lf 6420241640352802766872) (lf 11745452171) (lf 11745452171)) (node (lf 16040845455) (lf 138005219180552) (lf 16040845455) (lf 16040845455)) (node (lf 62129856946281) (lf 666607517010395144) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 95118293049477) (lf 117660831105054) (lf 95118293049477) (lf 95118293049477)) (node (lf 29140480991253) (lf 8855220867485170778140) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106505241) (lf 1130504671472320532) (lf 48934106505241) (lf 48934106505241)) (node (lf 9445872513900345131196) (lf 1044912086343876620) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10268876933) (lf 1008905283517022260) (lf 10268876933) (lf 10268876933)) (node (lf 2056383) (lf 783720904437121068) (lf 2056383) (lf 2056383)) (node (lf 1585320401457348696) (lf 1130512369127571492) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162407) (lf 107763280150566) (lf 3162407) (lf 3162407))) (node (node (lf 8117414155484147122316) (lf 1080943082922557456) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13490512007) (lf 9298059828740921819182) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 140750642962500) (lf 15638257831) (lf 15638257831)) (node (lf 3162467) (lf 8707908128071660404772) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 891820483728162884) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 7379481334988652527632) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57730333745221) (lf 8265105220901695832128) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080992019110461608) (lf 127553751547984) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 92918464454791) (lf 1008889885857701912) (lf 92918464454791) (lf 92918464454791)) (node (lf 1062944631225090188) (lf 8265006119719660945432) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1990867) (lf 137998105182220) (lf 1990867) (lf 1990867)) (node (lf 1990771) (lf 7305793433487435923464) (lf 1990771) (lf 1990771))) (node (node (lf 1187857) (lf 123158389915744) (lf 1187857) (lf 1187857)) (node (lf 134702591025301) (lf 94569274638366) (lf 134702591025301) (lf 134702591025301)) (node (lf 778315) (lf 1130512368188047382) (lf 778315) (lf 778315)) (node (lf 3187075) (lf 882783597659455502) (lf 3187075) (lf 3187075))) (node (node (lf 963853893275631750) (lf 1080973874818842696) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12953559213) (lf 963880282695057480) (lf 12953559213) (lf 12953559213)) (node (lf 1990885) (lf 137999850012710) (lf 1990885) (lf 1990885)) (node (lf 3359035) (lf 13153992772) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 109964249595939) (lf 140753998741572) (lf 4630618117)) (node (lf 96218610196615) (lf 9298239956233342550032) (lf 96218610196615) (lf 96218610196615)) (node (lf 128107668906121) (lf 698136016694919176) (lf 128107668906121) (lf 128107668906121)) (node (lf 8389500973) (lf 1130534362850115672) (lf 8389500973) (lf 8389500973))) (node (node (lf 7379382255801213173892) (lf 864780749122306076) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 855780147877691534) (lf 810733698323562524) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16443285653) (lf 738675560569667598) (lf 16443285653) (lf 16443285653)) (node (lf 1135041812513980596) (lf 8707836055084459556872) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9731948680) (lf 963864884029186092) (lf 9731948680) (lf 9731948680)) (node (lf 466997) (lf 1135001672419213342) (lf 466997) (lf 466997)) (node (lf 1663131) (lf 13154607172) (lf 1663131) (lf 1663131)) (node (lf 3162383) (lf 882786896194338836) (lf 3162383) (lf 3162383))) (node (node (lf 119307280507017) (lf 684626310210977808) (lf 119307280507017) (lf 119307280507017)) (node (lf 1153027620231151800) (lf 7896017206044386557996) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 1130512370469748792) (lf 7047258181) (lf 7047258181)) (node (lf 3342661) (lf 15570108496) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1006706695) (lf 900827137522073616) (lf 140753058463824) (lf 1006706695)) (node (lf 128104447385737) (lf 900803493189894168) (lf 128104447385737) (lf 128104447385737)) (node (lf 7315431437) (lf 137997836746760) (lf 7315431437) (lf 7315431437)) (node (lf 7584210991) (lf 135255903395950) (lf 7584210991) (lf 7584210991))) (node (node (lf 24740957921293) (lf 13087604766) (lf 24740957921293) (lf 24740957921293)) (node (lf 1369155862459154448) (lf 6641602571436743295004) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 135804250415255) (lf 1130534357884059662) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072827) (lf 16509927436) (lf 2072827) (lf 2072827))) (node (node (lf 10182836931262867980292) (lf 1080959579020197934) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 864792845361676440) (lf 1008911876090232862) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6510338135) (lf 16846274670) (lf 6510338135) (lf 6510338135)) (node (lf 3359007) (lf 91270471270436) (lf 3359007) (lf 3359007))) (node (node (lf 1269907) (lf 7084252365015470014480) (lf 1269907) (lf 1269907)) (node (lf 11953940559313576148996) (lf 9298167914032467279916) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15369543845) (lf 972885282054144068) (lf 15369543845) (lf 15369543845)) (node (lf 3490135) (lf 17181769832) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13355835527) (lf 774708756306296856) (lf 13355835527) (lf 13355835527)) (node (lf 3020251173) (lf 8264916047727113371672) (lf 3020251173) (lf 3020251173)) (node (lf 130856783528078) (lf 698139315498287116) (lf 130856783528078) (lf 130856783528078)) (node (lf 7584211025) (lf 90169080578056) (lf 7584211025) (lf 7584211025))) (node (node (lf 774704907479523466) (lf 131952334995486) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 64325524299813) (lf 8855247889082935050268) (lf 64325524299813) (lf 64325524299813)) (node (lf 5973286937) (lf 137998642053140) (lf 5973286937) (lf 5973286937)) (node (lf 25636487262) (lf 135249326112780) (lf 25636487262) (lf 25636487262))) (node (node (lf 12147990677) (lf 1135006073083625524) (lf 12147990677) (lf 12147990677)) (node (lf 1400987) (lf 1008900885806055468) (lf 1400987) (lf 1400987)) (node (lf 141302345490649) (lf 1130531060825522212) (lf 141302345490649) (lf 141302345490649)) (node (lf 3309863) (lf 129753513033766) (lf 3309863) (lf 3309863))) (node (node (lf 1288081172555055118) (lf 810740301567524880) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 15503777927) (lf 9298167915131978907694) (lf 15503777927) (lf 15503777927)) (node (lf 16577781959) (lf 972886381565771846) (lf 16577781959) (lf 16577781959)) (node (lf 3309929) (lf 972868784883367974) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335435) (lf 3441021) (lf 1153030369411907652) (lf 1335435)) (node (lf 99517145063557) (lf 7379508356586416799760) (lf 99517145063557) (lf 99517145063557)) (node (lf 48933703852041) (lf 9298167925027583557696) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080992018976014504) (lf 130852286480464) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 110512261111943) (lf 1134996726496591896) (lf 110512261111943) (lf 110512261111943)) (node (lf 1433647) (lf 8265042148516679974936) (lf 1433647) (lf 1433647)) (node (lf 16309182611) (lf 1062934733606715404) (lf 16309182611) (lf 16309182611)) (node (lf 16577880243) (lf 9002893888271801679880) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140973577) (lf 138551552704636) (lf 1140973577) (lf 1140973577)) (node (lf 9002857885867424759956) (lf 109962437656606) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810643) (lf 1044920335768289302) (lf 1810643) (lf 1810643)) (node (lf 3260675) (lf 90169885884436) (lf 3260675) (lf 3260675))) (node (node (lf 13745439023113) (lf 1008923977362178134) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058205) (lf 1008923975550238806) (lf 12685058205) (lf 12685058205)) (node (lf 1990887) (lf 1130531060959739942) (lf 1990887) (lf 1990887)) (node (lf 3522875) (lf 130855037943876) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9463472261) (lf 878287698908119056) (lf 1098987168514834502) (lf 9463472261)) (node (lf 1035923583082487970) (lf 6420169582758764707864) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 8560262138234951729288) (lf 16845438984) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104127639725) (lf 1130533264412213352) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7379454317793767399556) (lf 900827138327379996) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1071961176664227982) (lf 1008892084880654364) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098997070428668052) (lf 882790748645785614) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 135805928259798) (lf 78074720927756) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10134659219) (lf 1080971124496269356) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542169) (lf 963865983540641822) (lf 35737953542169) (lf 35737953542169)) (node (lf 8389402717) (lf 16845946950) (lf 8389402717) (lf 8389402717)) (node (lf 3178773) (lf 1153055654958497812) (lf 3178773) (lf 3178773))) (node (node (lf 119309428007061) (lf 6641512492847125954576) (lf 119309428007061) (lf 119309428007061)) (node (lf 140750441906360) (lf 7379562415175108132908) (lf 140750441906360) (lf 140750441906360)) (node (lf 7852564549) (lf 1130533261190987832) (lf 7852564549) (lf 7852564549)) (node (lf 3293511) (lf 2015312) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1543626759) (lf 1080943082922598416) (lf 1099009158747635792) (lf 1543626759)) (node (lf 1044928033423917192) (lf 1134990677302820888) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12249124504285802479628) (lf 1130531058946473992) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 132507192090799) (lf 140754334679156) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3020136461) (lf 95668450738206) (lf 3020136461) (lf 3020136461)) (node (lf 434227) (lf 8264916049926136627228) (lf 434227) (lf 434227)) (node (lf 9076798002144061571222) (lf 698140415546802196) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1711436585663037532) (lf 9002749775282748817420) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10268876947) (lf 1135014320159031342) (lf 10268876947) (lf 10268876947)) (node (lf 1564861) (lf 1080973869248479262) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 2097307) (lf 6376054815) (lf 6376054815)) (node (lf 3490079) (lf 11006509092) (lf 3490079) (lf 3490079))) (node (node (lf 10478164980977407000588) (lf 9297861653864642740240) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630279) (lf 8855247898978539700270) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 1062957274601717828) (lf 7047274567) (lf 7047274567)) (node (lf 3391835) (lf 16510730350) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7305658333200028598407) (lf 783715955561054232) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315234853) (lf 7084333434206809341976) (lf 7315234853) (lf 7315234853)) (node (lf 7583965257) (lf 16845471756) (lf 7583965257) (lf 7583965257)) (node (lf 7584161873) (lf 108860778528776) (lf 7584161873) (lf 7584161873))) (node (node (lf 25840603766799) (lf 138551552344094) (lf 25840603766799) (lf 25840603766799)) (node (lf 93091568025198314593337364) (lf 8265006121918684200988) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564384921) (lf 1130533258775068692) (lf 14564384921) (lf 14564384921)) (node (lf 25636487262) (lf 91268994875406) (lf 25636487262) (lf 25636487262))) (node (node (lf 17044108140563) (lf 963877535526600768) (lf 17044108140563) (lf 17044108140563)) (node (lf 1548349) (lf 864786797241565230) (lf 1548349) (lf 1548349)) (node (lf 1153045214564942040) (lf 1130534359360454692) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178801) (lf 17181229094) (lf 3178801) (lf 3178801))) (node (node (lf 319523) (lf 1008898685172187152) (lf 319523) (lf 319523)) (node (lf 48933166964805) (lf 8265042163909842763828) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 1062958374113345606) (lf 1908841) (lf 1908841)) (node (lf 3244399) (lf 1153055656166457382) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 135252278902840) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 7084324422609508073488) (lf 1400995) (lf 1400995)) (node (lf 44535120453641) (lf 8855446060660679245876) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789404841) (lf 1130537660177088582) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9739988966106397196292) (lf 900809545872900120) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130303739125925) (lf 7084360455804573614104) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192777) (lf 828747552983023628) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419347177) (lf 134149546344456) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731956875) (lf 98967322124340) (lf 9731956875) (lf 9731956875)) (node (lf 134702591025331) (lf 9298059818845317169180) (lf 134702591025331) (lf 134702591025331)) (node (lf 15101272217) (lf 10403102742) (lf 15101272217) (lf 15101272217)) (node (lf 141304157569248) (lf 118756785979406) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 2080563207) (lf 1080969474624847936) (lf 2080563207) (lf 2080563207)) (node (lf 4094074925) (lf 864790095776448564) (lf 4094074925) (lf 4094074925)) (node (lf 876645) (lf 140748495478820) (lf 876645) (lf 876645)) (node (lf 3391797) (lf 127555697705016) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1089541) (lf 3383707) (lf 1098986069003206724) (lf 1089541)) (node (lf 8412526040113757855906) (lf 9298023783451228373008) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 110514274869385) (lf 9298239987019668127816) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 16846340176) (lf 16040943819) (lf 16040943819))) (node (node (lf 110511187370117) (lf 107212852936732) (lf 110511187370117) (lf 110511187370117)) (node (lf 7449468967) (lf 9298122867041077215256) (lf 7449468967) (lf 7449468967)) (node (lf 14832836805) (lf 1130537656284774412) (lf 14832836805) (lf 14832836805)) (node (lf 16980549875) (lf 972852292208951304) (lf 16980549875) (lf 16980549875))) (node (node (lf 5435957261) (lf 810742495423397932) (lf 5435957261) (lf 5435957261)) (node (lf 1396146674166186006) (lf 783720896249823262) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 1827019) (lf 138005219295254) (lf 1827019) (lf 1827019)) (node (lf 3547567) (lf 129752305074196) (lf 3547567) (lf 3547567))) (node (node (lf 48929945329673) (lf 1080987068958376032) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953575599) (lf 7084333445201925619756) (lf 12953575599) (lf 12953575599)) (node (lf 1925283) (lf 1098969578946330662) (lf 1925283) (lf 1925283)) (node (lf 3506497) (lf 118760544075846) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074117765) (lf 774698305241579536) (lf 1044953867785797712) (lf 11074117765)) (node (lf 92919941079177) (lf 8855139800492854706200) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663115) (lf 828747552714588168) (lf 1663115) (lf 1663115)) (node (lf 1135039063399416036) (lf 138005219967080) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624254603) (lf 1008892084880957468) (lf 13624254603) (lf 13624254603)) (node (lf 7583834159) (lf 810740302372831260) (lf 7583834159) (lf 7583834159)) (node (lf 12617996333166656897094) (lf 972862741193359374) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 7852466233) (lf 101164465455116) (lf 7852466233) (lf 7852466233))) (node (node (lf 7748434236364146507923) (lf 864786796906020910) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288703129) (lf 900818886352863262) (lf 106115288703129) (lf 106115288703129)) (node (lf 1843421) (lf 16846094424) (lf 1843421) (lf 1843421)) (node (lf 3522841) (lf 17181098006) (lf 3522841) (lf 3522841))) (node (node (lf 7969822186296669536392) (lf 8855121781696298680336) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 680003) (lf 7896107278036934131756) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 138005219573816) (lf 15638241477) (lf 15638241477)) (node (lf 3490125) (lf 134154915053656) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4765048839) (lf 734172511369134104) (lf 1108019664724590702) (lf 4765048839)) (node (lf 11745468587) (lf 1008898685709058072) (lf 11745468587) (lf 11745468587)) (node (lf 16040681615) (lf 1098963530357309448) (lf 16040681615) (lf 16040681615)) (node (lf 16040911023) (lf 78074452492296) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321394720901) (lf 107215269134366) (lf 86321394720901) (lf 86321394720901)) (node (lf 1482805) (lf 7379481341585722294300) (lf 1482805) (lf 1482805)) (node (lf 53332287348809) (lf 747682760227078164) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304224719085) (lf 7969876222341210996748) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 99516339658901) (lf 900827139937992756) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564851) (lf 1080987063388209182) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 882795697320525860) (lf 1843297) (lf 1843297)) (node (lf 3260709) (lf 16510124068) (lf 3260709) (lf 3260709))) (node (node (lf 990878240020267148) (lf 864770297587548176) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736550504384708614) (lf 8855301942174068244526) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040927463) (lf 1130537660042870852) (lf 16040927463) (lf 16040927463)) (node (lf 3490145) (lf 8781397866791225835556) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1153051259327840312) (lf 1335429)) (node (lf 10773348927599370608674) (lf 9297933711458680799248) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 48933703852101) (lf 8265042170506912530496) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108474212521) (lf 140754334302278) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9740205143287027277830) (lf 963877532842246168) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 130304812884109) (lf 9297969744653746339864) (lf 130304812884109) (lf 130304812884109)) (node (lf 12396716473473078722576) (lf 891797947766325260) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 140753663541484) (lf 747672310303211528) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11745222795) (lf 117659019796566) (lf 11745222795) (lf 11745222795)) (node (lf 103916265447573) (lf 8855446047466539712540) (lf 103916265447573) (lf 103916265447573)) (node (lf 778333) (lf 882790749182656534) (lf 778333) (lf 778333)) (node (lf 141303352131776) (lf 16509943822) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 83573018345606) (lf 963880284506996808) (lf 83573018345606) (lf 83573018345606)) (node (lf 8389107757) (lf 900825489865244736) (lf 8389107757) (lf 8389107757)) (node (lf 106994141370981130044981282) (lf 891803996086911014) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408183) (lf 16510287928) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630585349) (lf 3506559) (lf 8707836088069808390212) (lf 4630585349)) (node (lf 1368103) (lf 9298059812248247402512) (lf 1368103) (lf 1368103)) (node (lf 128107668906181) (lf 9298240000213807661152) (lf 128107668906181) (lf 128107668906181)) (node (lf 8389533805) (lf 1130531064315183192) (lf 8389533805) (lf 8389533805))) (node (node (lf 110512261177481) (lf 783715955829489692) (lf 110512261177481) (lf 110512261177481)) (node (lf 61026049777679) (lf 92369445961756) (lf 61026049777679) (lf 61026049777679)) (node (lf 14564237461) (lf 698140415144149006) (lf 14564237461) (lf 14564237461)) (node (lf 139104664461493) (lf 1098953083654373384) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 79724123619464) (lf 900814488306475052) (lf 79724123619464) (lf 79724123619464)) (node (lf 1515577) (lf 963864884028997662) (lf 1515577) (lf 1515577)) (node (lf 2056403) (lf 16845684774) (lf 2056403) (lf 2056403)) (node (lf 3293449) (lf 17181081620) (lf 3293449) (lf 3293449))) (node (node (lf 84122774184073) (lf 1135039058432458864) (lf 84122774184073) (lf 84122774184073)) (node (lf 141300197744825) (lf 8855220876281263800364) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876069) (lf 140748629696550) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 16510402630) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221798021) (lf 810737552788455440) (lf 140751984590928) (lf 13221798021)) (node (lf 128104447402121) (lf 783709901133430808) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436383245) (lf 891797947497889800) (lf 5436383245) (lf 5436383245)) (node (lf 1135037413930598572) (lf 140754334613612) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1155085) (lf 1134996726765027356) (lf 1155085) (lf 1155085)) (node (lf 7583670289) (lf 1080956280015552540) (lf 7583670289) (lf 7583670289)) (node (lf 122610110881991) (lf 1062934733740933134) (lf 122610110881991) (lf 122610110881991)) (node (lf 206715971371064) (lf 127552744914956) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 29139004497941) (lf 1008901984982138926) (lf 29139004497941) (lf 29139004497941)) (node (lf 105565532881048) (lf 1135006070465789982) (lf 105565532881048) (lf 105565532881048)) (node (lf 1810589) (lf 15838961772) (lf 1810589) (lf 1810589)) (node (lf 3473693) (lf 882787995705966614) (lf 3473693) (lf 3473693))) (node (node (lf 237595) (lf 6346382602065745772560) (lf 237595) (lf 237595)) (node (lf 1728707) (lf 8855401020266358947884) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 1130512371275055172) (lf 15906676901) (lf 15906676901)) (node (lf 3293521) (lf 130857453863016) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13355786375) (lf 107212584501272) (lf 13355786375) (lf 13355786375)) (node (lf 15772016811) (lf 6641602569237720039448) (lf 15772016811) (lf 15772016811)) (node (lf 130856783528134) (lf 140747891343368) (lf 130856783528134) (lf 130856783528134)) (node (lf 7584211053) (lf 6124994647185017716744) (lf 7584211053) (lf 7584211053))) (node (node (lf 6346382602072256233604) (lf 123156241842206) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 31339638464533) (lf 9297942725255005323292) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973401625) (lf 882790749048438804) (lf 5973401625) (lf 5973401625)) (node (lf 9445872513900345000124) (lf 1062926485121794060) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12147957909) (lf 1008905279020490804) (lf 12147957909) (lf 12147957909)) (node (lf 1466539) (lf 810742502201393196) (lf 1466539) (lf 1466539)) (node (lf 1585320401457348688) (lf 972867689868099620) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211559) (lf 108862791794726) (lf 3211559) (lf 3211559))) (node (node (lf 1288046537603203086) (lf 1134986279256309776) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 118210990497927) (lf 8265105211006091182126) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577847527) (lf 140754334285892) (lf 16577847527) (lf 16577847527)) (node (lf 3178857) (lf 1153055656032239652) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 7969885260326791331908) (lf 1335431)) (node (lf 99517413531813) (lf 7895990169053459496976) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933166948361) (lf 8855401031261475225664) (lf 48933166948361) (lf 48933166948361)) (node (lf 8855486620552901755048) (lf 138004279394384) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 110510650499207) (lf 1008913529116033048) (lf 110510650499207) (lf 110510650499207)) (node (lf 1062952877763674252) (lf 8855301930079440338968) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1728659) (lf 972862741059141644) (lf 1728659) (lf 1728659)) (node (lf 16577896691) (lf 882780299124572168) (lf 16577896691) (lf 16577896691))) (node (node (lf 9346855575561) (lf 131952670957680) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322458773) (lf 95668786282526) (lf 134702322458773) (lf 134702322458773)) (node (lf 778267) (lf 85222218137622) (lf 778267) (lf 778267)) (node (lf 3195139) (lf 1044913185855504398) (lf 3195139) (lf 3195139))) (node (node (lf 117657945956486) (lf 1135017068199903304) (lf 117657945956486) (lf 117657945956486)) (node (lf 12953559197) (lf 1008916278968844360) (lf 12953559197) (lf 12953559197)) (node (lf 1876163) (lf 972868789379727398) (lf 1876163) (lf 1876163)) (node (lf 3391803) (lf 118760409858116) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483200005) (lf 734170311808974864) (lf 972886377069412422) (lf 2483200005)) (node (lf 127005338443943) (lf 702645106767003672) (lf 127005338443943) (lf 127005338443943)) (node (lf 1044953874296258756) (lf 698139315229851656) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 110016824881924623630630956) (lf 1130537661385048152) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 7379454313395251101828) (lf 878307490923020316) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1071961176664260774) (lf 864776894657314844) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1098999269854691524) (lf 1130493675953225742) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 135805928259798) (lf 1108013060809621512) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 9731932296) (lf 1008900885470511148) (lf 9731932296) (lf 9731932296)) (node (lf 4362543129) (lf 810743593928343582) (lf 4362543129) (lf 4362543129)) (node (lf 9224371956932425629850) (lf 16845930564) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3211535) (lf 891794095449096212) (lf 3211535) (lf 3211535))) (node (node (lf 119309428007063) (lf 756688309945827344) (lf 119309428007063) (lf 119309428007063)) (node (lf 1153027620231151800) (lf 8264952087519248678956) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258149) (lf 101165472284728) (lf 7047258149) (lf 7047258149)) (node (lf 3162439) (lf 15838576720) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1543577607) (lf 963877532305375248) (lf 1071986461069115472) (lf 1543577607)) (node (lf 128105521160329) (lf 963853888912605208) (lf 128105521160329) (lf 128105521160329)) (node (lf 12249124504285802479684) (lf 972862740790706184) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 7449927727) (lf 138005220016238) (lf 7449927727) (lf 7449927727))) (node (node (lf 1946296333) (lf 94568939094046) (lf 1946296333) (lf 1946296333)) (node (lf 1369155863667130384) (lf 7084324429206577840156) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 135804116066455) (lf 1098963530759962638) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056435) (lf 17181016076) (lf 2056435) (lf 2056435))) (node (node (lf 10182836931263069331460) (lf 1080959575597277230) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 499763) (lf 1080969471201902622) (lf 499763) (lf 499763)) (node (lf 794719) (lf 16846323828) (lf 794719) (lf 794719)) (node (lf 3408159) (lf 101166076067876) (lf 3408159) (lf 3408159))) (node (node (lf 1269899) (lf 7379400270195359711248) (lf 1269899) (lf 1269899)) (node (lf 15369576645) (lf 7084360467899201519662) (lf 15369576645) (lf 15369576645)) (node (lf 9003074085041038983332) (lf 1130522266879852612) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178841) (lf 134156257230956) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11208417415) (lf 774702703288090648) (lf 11208417415) (lf 11208417415)) (node (lf 3020251149) (lf 8855211858086892765208) (lf 3020251149) (lf 3020251149)) (node (lf 130856783495310) (lf 1130484879725854732) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129722695761) (lf 91268592222216) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 774704907278172292) (lf 131954482479134) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64324987297813) (lf 9297969746852769595420) (lf 64324987297813) (lf 64324987297813)) (node (lf 12691792317210438467608) (lf 972862741596012564) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3129454) (lf 140746884251660) (lf 3129454) (lf 3129454))) (node (node (lf 12147925125) (lf 1135006070465912884) (lf 12147925125) (lf 12147925125)) (node (lf 2056363) (lf 1080958479844114476) (lf 2056363) (lf 2056363)) (node (lf 141302345474265) (lf 1062939682415673380) (lf 141302345474265) (lf 141302345474265)) (node (lf 3326247) (lf 130853024677926) (lf 3326247) (lf 3326247))) (node (node (lf 1288081172555022350) (lf 864783497096069136) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 8486466154191170060422) (lf 7379562419573154644020) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 1130522267014070342) (lf 16577781927) (lf 16577781927)) (node (lf 3342697) (lf 1062940778772955174) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1597579) (lf 3473789) (lf 972885277557784644) (lf 1597579)) (node (lf 125905424130181) (lf 8264952072126085890064) (lf 125905424130181) (lf 125905424130181)) (node (lf 57729796874249) (lf 9298239982621621616704) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 138004682096720) (lf 7449976939) (lf 7449976939))) (node (node (lf 84122371432581) (lf 1134990677303123992) (lf 84122371432581) (lf 84122371432581)) (node (lf 3154468903) (lf 8855337958876459368472) (lf 3154468903) (lf 3154468903)) (node (lf 14564352197) (lf 1130533258238197772) (lf 14564352197) (lf 14564352197)) (node (lf 16309182643) (lf 891787498379329544) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361898505) (lf 783720904101576748) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002839869819446395028) (lf 117659019165726) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810635) (lf 1130533258909286422) (lf 1810635) (lf 1810635)) (node (lf 3350935) (lf 91269397528596) (lf 3350935) (lf 3350935))) (node (node (lf 48929945346069) (lf 1080981571400237142) (lf 48929945346069) (lf 48929945346069)) (node (lf 16980091061) (lf 1080987067146436704) (lf 16980091061) (lf 16980091061)) (node (lf 1892547) (lf 1062940781927301158) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 134153572876356) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 89619861585936) (lf 135253218426950) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 6641530511643681980440) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1044953874296258696) (lf 738675560167014408) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139104396091621) (lf 1071984265065775208) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1138699) (lf 963859940924637212) (lf 1138699) (lf 1138699)) (node (lf 4362461229) (lf 1080949679992324124) (lf 4362461229) (lf 4362461229)) (node (lf 1098999269451923604) (lf 1130511268139532302) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16577773782) (lf 81373255860236) (lf 16577773782) (lf 16577773782))) (node (node (lf 12013707411) (lf 1135001675037114412) (lf 12013707411) (lf 12013707411)) (node (lf 4362543157) (lf 1008901980485435422) (lf 4362543157) (lf 4362543157)) (node (lf 6510321693) (lf 655387) (lf 6510321693) (lf 6510321693)) (node (lf 3195157) (lf 101165136543766) (lf 3195157) (lf 3195157))) (node (node (lf 119309428007049) (lf 7084234350616960499728) (lf 119309428007049) (lf 119309428007049)) (node (lf 1597507) (lf 7896071249239915102252) (lf 1597507) (lf 1597507)) (node (lf 7852564517) (lf 1071957876786708536) (lf 7852564517) (lf 7852564517)) (node (lf 3342663) (lf 2097232) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617368583) (lf 1080953530431176720) (lf 135255903027280) (lf 2617368583)) (node (lf 1044936279962468488) (lf 774711505085366296) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12249124504285399777292) (lf 1062934733338279944) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 16175194343) (lf 17181925622) (lf 16175194343) (lf 16175194343))) (node (node (lf 80999653353768227677749252) (lf 107214061027358) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148170899) (lf 8855211860285916020764) (lf 12148170899) (lf 12148170899)) (node (lf 9076770979996205891734) (lf 1130485979774369812) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711436585663037500) (lf 747674509326467084) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 99516339626131) (lf 864790095440904244) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548467) (lf 1135017065582231582) (lf 1548467) (lf 1548467)) (node (lf 778271) (lf 2097403) (lf 778271) (lf 778271)) (node (lf 3522847) (lf 118758262374436) (lf 3522847) (lf 3522847))) (node (node (lf 10478164998020038606868) (lf 92368640655376) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12027736550504451858498) (lf 9297969756748374245422) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047274535) (lf 1130533261996294212) (lf 7047274535) (lf 7047274535)) (node (lf 3539291) (lf 17181818990) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1122313) (lf 810737553325326360) (lf 1122313) (lf 1122313)) (node (lf 7315234829) (lf 7379481339386699038744) (lf 7315234829) (lf 7315234829)) (node (lf 5436416017) (lf 738675560435449868) (lf 5436416017) (lf 5436416017)) (node (lf 13577312605488510992464) (lf 9127460872) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 25840603750407) (lf 94569275613228) (lf 25840603750407) (lf 25840603750407)) (node (lf 93091568007182266614972436) (lf 8855301932278463594524) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 123709622509769) (lf 1071941933398343700) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304224686305) (lf 101164599672846) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 2080579607) (lf 1008911880586788928) (lf 2080579607) (lf 2080579607)) (node (lf 4362575925) (lf 900815594260594734) (lf 4362575925) (lf 4362575925)) (node (lf 140752589668572) (lf 1098968479434702884) (lf 140752589668572) (lf 140752589668572)) (node (lf 3211569) (lf 107764488110136) (lf 3211569) (lf 3211569))) (node (node (lf 352291) (lf 1080956279210246160) (lf 352291) (lf 352291)) (node (lf 57729259987013) (lf 8855337974269622157364) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161895) (lf 1130533262130511942) (lf 7584161895) (lf 7584161895)) (node (lf 3285391) (lf 1107993272821252152) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p40748 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1862048c0030205023e0478001012147ae2128612a3d317948a751e7878247728f2c10d0269478e3a58756a3c309bc1bd515788d604d23d7d1570f5d477e01791c8a3bb00bc1ea511d8bda44728edc2a504654766398879f0f7e45aa8ebc49309c5475687087b889c313843bb51d38fc21dd28e8c5ef100a473e2d18668a39b44dc3f751cb854e08ca8e4c3c10b7a0f52270c79f0f7e0f8a26fc4df0a4a13828e3c4fd22313b6e01680291db547163fa808d0e5f1f8439751c3836a01ac05c51c18bea01bc1fb51bf807a04b48c751bd8b8a1862893c1fb224d46ee3b8873990121ce28dcc4d307ed46de0068009031d46d60fe823322c20232191c257086a02ea18fc32306be0c7a8d9c1d10aae1be484081f2a36315941f484d8a35f151c2b0857aa1bf01ec86f4e8782d2153c25d457f8ac615fa0cbc38506fe0e045dd4193832e00540c94e759fc63da417b8f2e9cd739ac74382f71ce946b609e81788ca3151c282857a8c9b19442c9864c8ef7201c3bd51ab88ee11bc0658112a353175411641e78a9e079a252c4a50a6d469e3108668a34b030c07751a38d2e1ad28d0c6970ba21ad28cfc5470af54676529833114a1466e2d58024a33316442c98668a32f14a423841eb83a607aa3fbc79f0fed0a0638a87ee842307ec0198281042107ae2a781eaa32b1a5c40251938186044a8c8c5650a6d463e06180f28d7f1b5438546bb8d76167435f416182c24612121c2050bee090a8c6c3a721dd462e28d851f08dd160e2a391288b03160c28d85808f3b20c41ad87ab0f394626195918790561e464078790a30b153c838518385260a6c13480f0a303074c0f5517f874e19a28bec0c301e145ee0eb81d301e145e61828178a2ef081c1348024a29f016c8a75175a0fa0d2c0bc5173874e0eca8b8c10b02691ede39487158e2a1edc1f1516f892a1a828b6c0170b5945ae2f283e387860f8a8b4c04d0975456e016915aa2cf0f0c03383e4a2cb0d8c1ba8290a2c708142f985aca2c31fb4394515f849617cc036823ea2bb01a4064515b83f6101c02c821122b3022c3b1c76322af2054395478190121e028aac6030466454e3f687ee8f9f1f843e7515190261df23e5d1370f95453e1e183e3011645363db88130e51452e20f840518a1452613382b49a07370c1778d02a28f01a423851458b5a1b5c34d8536a287172c34191418dce191a89fc42f0c2544f62f38614a2770e0c1d6480d903a1b3c390c72110190f7e1e183dea2731d8489bc8130f6d44d60fd8210a26701ac05a5131894214da897c06900de11c2896c38b0dbd44ae2f38612a253158c2bd512785de16dc01b82128193099c0648112a24b449409381191e09449675e81211d9503e635886ee81eb03d400580f88e3307440bf81f28de31ab435385ac8a270e3c31a86e288c31f9c3f487a688b7116c28984608997132c3e98758877b1b5437786f10d2e172c2d643bb840601042e9831304a208aa05ec3bd06ba0eea05dc0bd001202ea38bc0070e321c5a891c56f22431bec88fc8250fc51d164078744a23b08141268240a23716dc10851198926137288bc4d107ed44562f68240a227171430a4195827a0652888c3c90406013c012510f84ce0a4239fc8150e7d1fee40987fa99a733546698536a21b44243f8510b8baa013c1ed5109902a1d8a883c6970d794416173834ea1b304fc1bd476b89a21af238fc71f0ed503360eb80cc8eab43643aa510384320092393c75f0ade1c9c3f5510180360662879d0f30ea943fe32982baa1fb17dc12050fb840a090a87cc143031d43de09e818ea1eb0e840f450f3904e1f8a878c17302c200920aec15d02da0092877c267057507a62a781e8a1db436c2b750eb869642ca874c2050bf2090a873c3970771439624984bea1af0e641dc47ff83a6435a3a0c7ff0e811fe640487f8a1c71b5437850e1902a1eba86fc5f9048143763a587e48ef3206c3bc50db90321f9286cc827102d1f563f487d48fa71c843e950cd83a6433286bc39703d51ece3d987e10ed143561ca90aca1a71ebc40a87d8a1a31e24407874ca19b154486650cf84ce4292866c3a503d5432e352838b0dc143263108648a18f1e24407881ca18b099c15b50c38bd2184a860c6a51fc142fe2c886b88c3b187436186c51f0918767c386c71f81186e30d85910c393f467c68fc70d923f4285ec2db05f542ee3928820a173033c31690ac900b17bc35c47238e46201284dc38d213542de4128816a16b206485550b3872a0eca855c389215542c61a583b2a0f70d1c83d50af840e08241bd50ad84ce0a5a855c5450d4a1b82854d0950759429e3d1874b90361d2a852c21721470e6c14850a18f461e1e40d8786a13f0f341e78536a13b0c0c84c509b8a8a18c4371509984ce0e6c1bd5097839e15140ef509590321e8a849c39d02ce41c2848c2dd0655423e2a286e0a11b05bc0e5508b8ec21fb6409876c8f531c9c3d4458f8e2a1fb42c75089827a0092843c4930975206640d8818a10b1e84841c8270ea94206417875d8fd21d72412c827104941fe0678296a0fb0d1483dc393076541e61cd8292a0ef209441387a08e4b1c943a850759dde19bc7785073874a15440f4c1d302d207a2838c1d303d141be0e7853f0706077a836c1d10ab207ca2b9c0b1039515c62b9850f0ae141ae31583750a6d) (ReplayFast.packedGroup 6 0xf5417787b50e3e084a96ec03b0b8249b296dc27b0f654b6603385e523954b5e9478760a5ab4a4430152d3807616dc96883d50f5a43843f687f104660b0c30152d1882a1eca967c05f054a177c8a852cd8cd6184a93fc5e724fd4b2e3b3874102a51ece2e091350f660f52964c5d5045505f60be8712945328a44e0818113d14b1e1ca83b306d20a5a962c5d504514b0e8848212a58301bc21680b6a57f010c21980b6a57b49bc93252bb807616dc30187f1221244d495cc273237d4a4e2ef9292a56f1e3c19552b58ace1c3a959c5e500ce0a9c8bc52b18bf2043411f52818bba10141f191370fde4a02957c2b3255b17cc87d515585664552251c4ab094548a60329228a55713cc24742718c4a09c2903c06123ea0aa490352a984de16b2953c5250a5a11d2952c14700494a8e295853508e14a861548658a53f0f74239529d8b36191a314c62904e30314138529ba522499294cc5e70b861a0430a52978b8618521dbc3a7076d4a562b18650938713cc27489c2a52716d433e86030fde1fb4912523d87c619c491e52918fde4a3e89b916aa51b058c0a3528b8d2e490a940d2810c054a265328b9503022c72917c2330ee21fb43fe87ef245e196238dc71b020546d615291b4a50f17a430c5285872e41c2941c03923914a062d783daa4ff1a14309527d840a009238dc7390e3547568ea83e48ebf1d7c28c527b87b6174425d52798cfa2e6293bc06f1fa149d6021926aa4e735ac6b68536a4e349942da803924df1fc4936d0e107a949ae2e383da953713a42798a9aa4d3420c0f9522580be4892933c5df046549962da8602a4c717c41fb47cb8bba19f41f187cb091d498613b82e90e39497e030921ca2f345e48b5525d8b9a0f6a7f6c67d0cf63fb292ac5250a5a11c2927c0e1004948768b585e5054a45e28ddc705017946d608191bb046545e63df8777046545562f9823ea28700e41ea513f8a8e15fa88dc741000d41ae2fc83f69fa317ac1fb48278bee1ae240dc42724a9205602c91b49027177c8aa480f8b624872404c6212285201e36c906a8c3b18747e847e980aa48923f3c05923b51f8609f91788fbf07ec88d40f98daa03e23eec5c7227d077e0e781de83df07440f741f583a207d2107c1fb041d08560fd8214841b07ec106421383f6084a0f0c1cf03c1078e0e781e283b7073c0ed41dd839e07723edc331212107ce0e881f283e307440f843e587860f92119c1fd04650f9e1e183e68f57105492747938f561e4a3afc7ab0ebd1d4e3d587528e8f1eac3a347c78fd21f9a3cfc7e90f8d1cc63cf87308f7b1f843de47c5900e1f1239dc8070e751e2640787888f33206c3cc471d90361c723e1c81b0f851e6e413879a8f1b209c3c647cd90121f32399c8150e651c4e40987128a331f7c28c479b8fb614623ccc7dd0a310d6e3cd835a8f2f1e641ad471d8f2e0d6a003c71d000d1c6e38d80068e271c4c00341e783a6079a8fac06123e946be27c91ae864706fc19151a9840646a28afc20522bd45be36b916e842316ec108516b80ce45aa859c3a72165051e0ea81468d431b5c3504271840e09c211fc205047d08f6102823c83cb074c0f241ed83a607b2116c203045908ae101822a844f080c1134229840608a211dc205047518ae36c862a8ddf1b5437746ed8daa1bb21fbc3cb07ed0b9610482e4844b080c11246f38daa1bca92dc391211d0f6e1e483da88ef17d423b511d80ee4472874c07b21d1442e1e4910aa4b300942cf823ea283161c32c429b8b96450214ac29506c20a6a92bc51f08e9495602183cb0ba20f6a929c6630d1949463318690a49f00e491351c188560f2c26891c0a49b146c28f8470a49717348ff47518ea20d6c3f4879aa493092c923c06d048308142f98240a48b01b412590fc8eef1e7c3bb52438bde1ada8aac1fd054e19cc8aa5153a2a6180a920c0430862470a270c5dd09c148fe2ab9122a47b4734301523b8a5a138a91cc2050bee08f287ec20521f948de37391a105ce054a914c3c3245112ce2fb9106894b12cc25243d587820f528eec3c10b6a47723dbc5dd0f6d48d608b808aa46701dc12152318bba0f8a917c5870c0548b601581a7011948ae0878024a45313141f251cb83fa472a913c3c10b6a0f52912c5df23b5488e2da85db0ce6180a910c1230115188e31185368fef1cc43fb8602a43f1fdc398521d8cf2180a90ac1b92429486e8b08086a37301e48dc44a3894614da234c4690a6d11de1e5807909ae0fda239c4730a4e11da39ac8130e691ff640487fca4331db416a52138bca019c0fe82a7242545460fe9150a42f06ec90ac03f0171484e30f8233100719643bb879f10051e56413879506b547ae2f591eaa3b707f48ed45798ac615e2908c5c30c421a04325520f8e621e7c3df83e187860f82906c1bb007e02d286fc20521bd44560d780b88983081488a44bd897a1474260520b8bd2441a904c3e3240f040c39c87baa40b14b429384d8a2a308cc16b876da2a21db2901c5e500ce1382900c5ed049e47b621991eca3ff0f2402483da861f0c3c182837aa3b3476404651fd8d3a1ae28fdc4c30d7546e62f583cb085246e28fcc59f0b4200928e9d1d30f7947de1e585c3009210941ed51eb8b8e47aa88bc3cb0bd210a488b51f58bc20f8a8f9c585229d47c61028240a3df17ac21291ed8b8e)) (q (ReplayFast.packedGroup 6 0x71a10fc61104ba080c012821f0b5952c62e685cb096d52be29e90a90dc5189e36c86270a6d52b61038205056952ae29f939ea95343340229468a94f155c0e7853f0f31529624984fb097151d618b9474a94709b415d54a18c7e18e42d6549f8d521abc2d6549d8aae526ea01911f0ad9526629f9486a92f14fca4390dd0ad9525629f9487292743742b7549183ea523e879856ca91b13f4a37523b8aca48ec23c548b892615941f484fb09b652260bd91b2a90f0e3406a81e0a90b408475484012071520e08583f308e5520606780fb026551fe04a8134a8fb0e94377547b896244a2a0ec551283951a62a89468a8f3059c18f5477815604daa3ac5d3045951ae2a8946a857b08d412c42b9857a0da415c547382d2079aa26c39d289951c608693ab8cc60aea289c53b2756144aa37c169097151b60c681c88a331ea428c546b82ce51a61d29070a8271524a0953b38a964ecaa33c6a5283e205c40e87950f12505aa23c549288d5196329822f28c70e9c15b54618a7a432aa2fc49b028d42c61d390b0a8bb0e64871545b872e07a2a2cc0730475515e2a4857ea8ab437c23954538caa51462af86faa89f111c066544d82ce0792a25c149277951261d3907aa88f1c0c87151cf8b3a473aa22c5410dc5510e2a59128a8830c5435a479d85ba1e7437c543f846a0d42a1ec27505f115e62588578a6b31a749ac543b8a921c0c2bf543987264e0aa1bc80d24b550d637e908103e150ce3529068a1ff03ec87f50c7a18e0beaa18c54b0afd15f62a3857ca85f20ac40e86f90a1e1b8a8c2c397230950b632a86f6a857194c08682baa853052427281caa25b1a9489654278bde19a2a12c7010179508e2e985cf0de550862a686eea83f18d42a086e4a83b0e94871541b8a82144aa0cc1090269505e1ac827505f55056331810d08e9504e37f857ea823033c15b82bd04c646fc141820b04b94fde22393f6a81f190431d85aca81b027c09b540b8ab61be2a04c267021a0ad29f7c6a527dd501e10b82df0631501641294038aae1be2a00c3a101d607940ac8165012602ac8bb93d8a75b0e8c9d653f981d24fe29ffc21706314ff62f68612a7f7195437d53f981c600929fbc10701994fd610b8258a747098c9d1479f8abe1be222bc79f08ad4fce0b784baa7e305ec0e153ef85ba4f4a9f6c22f06514f4e1c593d2a7d70cac9f4c7910eb14eb62a493aca7cf17441ed53e58be608f29c3c6f9270e1b329eec3a127b94f8e2a493b2a7c3198c15b53ad8dfe4eb29efc6ff0b014f762a5936ea7b303ac9ec53db902e432a9ecc1e5052e0a440b293d4a7af0a5c14893d58b9e08aa9e9c2fd0f12207437053d18722151431686e2a79f059c18e53cd842e4f249e5c6e705254f2610b831aa78f0e549c153c58926136a9e1d18706514f0607590cca77f0fc42d653bd8d460c729ddc51d22514ee60b7836706394ede2809128a76b151c9d9c50722514ec60398024a75f0a7c19453ad8c86438a9d5c8210f8e15aa9bac06904a24dd29d4c39927054e9e2748570a74b1be484081f4a747082c14853a1904a1be29cfc14f03bd4e76414939b9032432a9ccc321272f0dbc149539587664e4e1b48292a723145422e538f82ea41c29c6c63516254e2e85b86e0a7131b3c9c3c72110554e1685b86f8a7070e9c1dc53818a964a129bfc525096d4df616e87948afb15842be537b869602f22bec4f90af94de62f6823ca6ef1c8440e5375808202e23eac7d5105d1e7e3cf8820844f174c1135373903a1c843695371903e1f1422e536f81d646029b6c2911e9309ac3234e8d896e013492e4e718b961ad42d186468fff152c3ff4e6f9e9239c403380651cdd39c67a48e8d00c639c27a4c05700b2016c7a4514d80b2102c2f2808d229a0f929b5c5c125e94da60d78194a6cf17249b2c041045149de2169276a6c7015408e8086a5e706949798763011d42260389088a6c304a4047535f8bca08ca9aed2f5024645629adc13d09b94d6609f82e4a6af01cc9575355805a048c8ac9338a6a7048c04753518bbe16dc9a7c67d0c0545560399154a69b1e543c282fca68700ac9a1534b808e08a29a4c2ef04194d1e2df82f7010e4d163b18212a633012c98c5343882e0f529a0c69905c94cfe03b91f0a67b012c2e9831704554cee2da9302a67316dc97a53378b6a4c0c04553358f460eb2999c78105a94cc62ee840d005a4cbe2db84cea65b00bc046532b8b6e176c33992e125e948d6014805524694ca612290dea64f134c211906a8fef00a42ed81250ce2133e3fb808a899b133c2668536a5974b2c109523d8bb648f2992c5c1226a09cc8c7532384f60b52990c5c107a94c7e2df92f489830924260531d8b8e4bfa234c46508d1472e2f191caa6371f34396531984a6172498bc31104554c4e1789312a62b171430953138b7e084a988c5e1005204948a747738e821dca987c5c7261b10bc30c530b81164c268b08232a60f4c0c04653058bd610a430c5303a4da1caa980c5ed0c314bfe21283daa5fb17e411f52fb8cfa101430152f9836a44ca97bc069025a06d405a52f5806609ec89a52f380724bc61778212a5df10d4020825523854bb62e9822aa5874b0c3f852eb873642b2974c16f210d4b9e0c58146a5cb01ac0d980b8a5c70e9c83e52e1a2121fc430151918926464296fc03b0b82) (q (ReplayFast.packedGroup 6 0x4c020a5c14b1a9d087e02b819d010d052e10f814b18761f7402194c08fbb367c618414b829631ea108c05b0cf216c420685dd099d052e0a5812304fe01fc108821f004e0d8c1ba82970fba1144a658e151be2013c7ae81fb26721d843b4872f08d604c4661805522d24d8a6e4c41f08d637e24acc7690e5e4d4a3eec14b043e016c091845129963854027867926623d720a5c12304fe084410f802706c60dd414b81d306e2256410581fb0b764bd43b087690e5e37743ee83c300b64d740438401080e3744710804d064233cc17b8ad501a6052c38947dd9bba16ec97a87690e5e1d840fd85e7024609fc03f802706c60dd414b8e191b92021c8b4813108d61f743428e0ca2d3009c0e989cf108e1144a6580d3009a1c4c0a58cf29b9301546e44e198b764bd43b4872f246a37262288dc88fbb38643ee84551b99386629185311bea105c8b48dcc9bbb009ca65804d08a216ec97a87690e5e12b46798e11034e4d4c9b1840b1b93330c2358df092b307540eb94df12b135de19f8dc88b1f1ebc04542118b1e0a7410f8d770422367c618812718a508460138ddd0cde084461880430082322c70c8c7f0b720b5489a921da2121dfa108c66f04fe0b543bf910908aa0844724ce49009e010c61f4e49989601046b34ddd9942318c0218ddc9aef163c14e821f004e538470c8d770b7644d43b287811c760b54337867b1c3938ee0948123192537f68db8d0e9bbb11546f04d7798fe25662288f5c924f07540cd819d031e342a2c7c9590b1e34a2403d21f0115163e6ee8c3b0b1e25646a98e190cde08443b2878102460b541538d2d0a6a14ac874846e8d2b1564a48458f9bba0d8c1ba8297043e25646a9866f1c32148c29585350a62201c0138c7f186216ec89a87610fda35dc2c78c830caf01648e5458f8c3e19bc63f85bb004e44d488487f10ec237f464c85ed049a532c6438c7f03f6003c008836306e201342e38c75063216b41778695124e2e9432b858e9bfb176c301840d21d2323a6bbc36306ea0a5c64e8b771aee320a6eec21f1b3f010ca654ccf8552046416a495992b2354a62fc5ed047d25660eb81d52222087c020836306ea0a5c30f866f18be333c6188959190608fc2ec85ed296e3262667c455199d35de11f85ed0d19333e13f8c4b193a362c11f85f90bda37346ec805b081a16c43fb8dd0993b0a9c5b64c5f8cde012c02081d703aa444462f827f08aa312c6778123193a362c15385e300b20b543b68232993b075c0ea9111048a09246d88dd9034a176c64e880f243e4d4a64ec40d21d2373262fc66f0c3e010461889591906092464c85db296d256615385e300b2200e4018232843f0d8c1ba829703aa0dac0eb821f199e080c10591110e2a00941e58d7718be09fca5f8ca11916323c64194bd056e19bc1538c9912b209543088c310802252a62fc3cb06ea074c1b58c9d1c9237746fe8c5f056e367c15380dd1161317e2f08035048e092462f8e3b0246100402d808b0ce6487c9324d779a9e0d8c1ba829703ae07546678203004a082c10f836b297e0adc93e921c999f087c1b18375052e07541b581d7199e533c15b4ccf9c3207540eb94bb243a49f47248d77054e0aa40198d9f199e08140898025022a5324a618e3aa4fb52ec29a81d50a56075c2288e1d08de0a9c1e5927d1b254876a5d81d503ae327465082a719060814a6280249c333864a5c8c9c9c3309ec13f8d7699a7334c15482a51b45334e29a852b0a4614c465c82a719a5087e1b18375052e07541b581d729a2386410f82b529ae080c8888715004a0f2ca718c8318e6322c647805f243a0ffc2008c9904aa30c2a71c27f29ce52eaa6bc36b06c60dd414b94d1043e0ad470c81d503ae538c13f94d7297600941e494e788aa53966c582a51979538e6418c7318fe0a9413e94baa9af386413f836306ea0a5c70c821f29a223fc2cc85350a5611c4a6b94caa9b30f2c238471583aa075ca6c421f9c320d8c1ba829729a211ac0ea81d7043e532c22883c92222364c6f880251eba1794033859904220f6c3b083f90e29087e0ea81d7192619eca708c7f04fa532c1e480250b5616642d085a711fe24ec1ed8663043e02bc08954e183aa075ca6fd1112995537605786110875536e8b0808aa9b308a410185970049532ea658451089a322aa65cc9308aa374270cc36306ea0a5ca6881d503ae32746cf94cb004a080c2cc8d7704f623fc70c8ddd29ae37f42f28c9d040635dc13d88ff03a622ac019859907b6035c1fc8845229e02bc62f54d787b65356213842504b9386670c8c9ca9a743848e454d183aa075ca67c205004a5314a65d4cb193953362ee914ea9970f246ee8e19889e3862a61c3c91bba170413d8035079637f4480824f18be1004a6154c990920f2c6fe83c91bba0ffc3ef893112021da4057872f18be016c04554c7a5c21f7aa62c3c9298a322c2268c92a98b0f24a6054c380b64d72a5fc59707960f24a5f94c188aa11446e854bf9916323c63f85b90452091c1248c31193200bc20c86790bba4af2a5ecca1193a16c41b18375052e07541b581d719060adc15394bb04fa31fc1019111004a322c1e58c8f00ce0ffc40954bb83aa075c490891f004952e613e8c7ea96f075c0ea9111191601040258c3118ea106493840f98a9a0e7c07c54b581ba0782a59c16f0692) (ReplayFast.packedGroup 6 0x38fc2278dd922220a446b9825d04f6441c4f852af80b2048c01481d503ae19d415391cb0ee21dd43c0872f05aa022c13d84131ae644446ec5279825e27ca904c1d503a6012c18881bd02f13b6e2f584789c43320c6d18d8f23ba32e2512c029005e322a50dca1b1a42281c1618a249a430afc1638a0c9437280c50d82cd1425342e2f0914e99bb422c8e54ccf805a00a463f4c4f809651d251cc0c12411211e15a86688b13092430a41fb87f207ec200912b1bf107ee1fc912b1bb105f60a58a390c4216241fc837503aa0d8c1b8853103ae30d41e485cd22220a440be8c31187e314c13d84050836049c6278c570be211ac931813109a221142d6864f0d4e1a820bec36306ea075c0ea8589186a44441488a3907f2108420f840d1c7638446498edb1eba37c40fd827b267211ac93187610ed204c466184d30e5e211c4f080c100aa345c0be9362947316240ea81d71472444461acc350832107c6e84c3598a610446254a398b12075c51c8c3118c630fc629867304f64ce409387650f02333c16a8c35053a2f7609b8112947307540eb84210832107c2068e3b1ba238446498edb1c3a3d746f883c90ce609ec99c87650ed21e0439782d5054e364c1029327004a345c026821f19e5255e0258cef024600a46f0837503a60dac15d8cbd01820154154895717062bb44a9821d17ba05340a787170e56021a2ffce33244637522c5d2230b6a49ba2c4cc3b0bfe052c71d8589192e324c33e8cdc8b1330ec2c58589147219f46a0458983ae07542c591110296173c1018c3b005238ec2c485ff0796009468586210c96191c10c8d2129821cac87092790cfa374471491c90dce388293cd10713fd34862fe8e11088249e2685c1d703aa162c8888c3b1c7617fc6908d0b089e3752685c5ff187638ec2c58d210cfa075c0ea8203079600940259111041616240a581d3298a33bc68592af267604dc4ff533b8b9e0864325859b0a1213f41fb52af94d2291c10c80dd14ed342e0cd819d1a15343ea488d0e9a43075c0ea91111c2253146e8458b987638ec2ff9441255e34a4690858a8b1330ec2ff814b0cd638ec99d80290b1228e4a6692af8a6a14ac291853124e64d54995805900aa38046c792af198153266e693311acd28e60148e3b03aa075c8888a39299a373251cc029089e37c42ee805b100d162661d814b0bfe4cec0ea85230a62075c1e585890b1635bc1019111004a012c25c458ba6aa4cac02a8e3308d6331a2c4c14b0bfe30ec99d8d210b1234a2068c0d10e2516262fe814b187617fc99d94c90d2219ac71d8d21079600a40ea81d303ae080c8888025009653146f08cef0bb6532c30185890b1616cc6f286e7299e535c687819d00ae087c09d872b0e521c5c3f68a39239653446c554d78b9e087410c86b50b46193a51cc0d3147153460eb81d5222237a4268850920d5533e0ea84d30331532e01487f50e5e4d4c10f819b1a17524468554c5879600a4a6587f50e5e53142279353043e066ca488d16a997488c2278e1ca99338ec69083cb005207540eb86210d0617c4a60872b21c2361c10185cf222216b46f6844f2392388434b8e24a98b07540eb8203222200940258cf3089e33ba685c1d503ae342c68b91112987113c68754c180524d4c91a808b0336015ca4894c09a434ce49aa932b0ed2015402b872f26a6066ca488d21298311ac657533b9c7619ac64b8cdda676530463f85b7005a530c395872f21c21fd4a6286031916176c2118ca119ba134493154c598fe00b42db83d4a98752f4045819b00ae530aa60d33b079607540eb82030b9e44440128c8b004e012c63a94c1297a087c0cd94c3a92231e2a60c72b0e5e43843fa91c9244649946528ca10bbe18846548c830d2e458a99dc1d503ae323c99d85dd00b64444645802f100f201c93254418052533299dcc7f191e4cc602d9330a57b16d495e52ab8a6a14ac237523780ce204a8eec0c10232481a883c46b0261256603092088f5b134425945ff82960dd40ea836303ae17fc3d68c31189617348888291187e4cac63186210d86319c63786e70d0619223d6c4e502960dd40ea836303ae1b2436187ad22220a4466e8959194a35fc9aa932b00b201547288da7255e335a66ecca91b064d54995805b00aa3954704846b19b125660eb81d5222212d48838cad1b0e33744ac9338a20f12d40eb81d522221b9c326866b0d06477488394bd19bb07540cd81a3034e063c66e51078bb614d429585230a621cac397873f0fea180c2db8c7f1eba338c0149311034e48dc939813b0bea342c26b9106a3bb32846bd8cff2672069c4ac47ad8a4614c46d88de51bda1eb46f445ff89ca052c1e886c90d8617fc2918531188e319c6378c6b0f5b172c34b86e7288212e22ffc6c3005e4cec8ee87ad21c21fb489b87f1244617fc932867d25565304a62805b298613bc04654c5a98a3812955c05904660b2404545ffa676477487087f124461ec43e683d109ca148c29885dd0bbe17fc25b92ab298b38246c78697104d4aaea6081292556023a99dc02f2675530e02d83e4a983324c70e923508d6330aa5fc1a9297b023c9a98129192552e63109162a96f0f241e5843ca92307542698190a33707540eb85a9233549f602d91f9835202328b4c1d503ae47e270cc59b0c9d37762e18d9f8d02184a3eec5c7085e)))) (q (q (ReplayFast.packedGroup 6 0x24b4656c27b1a5131be1b18371080a100c6b98e2d095a12bc13d8e4319f60c8417b892498d7052c1b1837518a60a449084c6398c6320a633d29126a1318e0ea81d718c6322c2e6804307b600941fc85a72566192c65086831959318e2f283fb256632849088c990cfa4a6a497c36306ea314c1488d4102960f242cb85a50c9619ac4978c8b19060fec2f292b31942484494d8c98925f0d8c1ba8c530522052c4978d4098b709ec6b3492f8b4a165c32583c907ba14d4295846f0d0624ba629cd4118f6075c0ea91111897113c69a4c37879634ea618c2030082009230bc37506d6075c089846b056d07ee0ea81d711fe240401241f787ba4aaa0e6c2f116dd05f60fd8c53039a37c402d8c371c76324c0be86170a6a14ac2378471186247a46c98c5b03ee3d72618c1cd02fa185c0a583f9188d07ee0a5817d039a185c2e1853506ea07541b1852b03ae30c471d8c3708de11c43409211052244440fd8c5b1896113c6e691e91b15312e64791e9190530de0ea81d7199e44445124c3182fa073430b814b0a6a0dd40ea83630a56075c618844f189644441488c3698b709248aa4c5786920962623c5c30d0244aa621cde1197a45546c54c3f8bda185261bd21108dd185e64c8c5b1c2a37e471d805b080e00a40ea81d7089e37648888d7303ef47cc9ae41cd82fa352430b814b06ea0d8c2e181cd0c421a0494c82492981073630b8d870296170c30b85f903ee0fe462181cd03ee31bc6f684131c51255e4ab8dd5082638424abc417083a37420fbc1cd029607dc343895683ef07340fb8957995a38a4497c44f1bd907de49781f70852148c0e681d703aa0f2c30b8205004a009c0a5853112ae321c6458c97297e1cac87091c9194a1b9c73881770971255e49781f7085207340a585c30c2e17e44ab8dd11b6e3844a5f872b22124dac2c48f5c92af24bc71d81f7085207340eb81d50796185c1028025004e052c2278de11b6230dc33a94bd0e56442461f824912ae4ac44ff4c3f86ea0d8c1488d670c9a4c4c3738de4925f07dc214814b0b86185c2fc837506c6311c62b892f18de1b1c30a8c6704921b9c5eec2910c9907de0e68bdd0a5614d423a86171c7607dc1248e4883ef185c0e6837506c60a440fb4c379b6206a46ea41f79c7614ac29a8475186e31ec13d81f6986f31ac50449278abe4e920fbcf5d089e359a0e6c14b0b86075c0ea83cb0c2e0814012853506ea0d8c0e9852b06e24444212804d052211d461b8e3b187e35dc6c38319039a11dc0e381f718c609ec671892701ba290a0e6c36306e20c64835852b0a6213740bd81cd21d1318e0e98ad9176629cc0a78cf7035233aa0fbc36306e20c6463f8c75190e06941778a88839b03ec0e681d3021a27a44eb8a09143a0e2416e855f18c607da724d2fd021a27e26c3c24d21bd35de0eb81d507960814012804d084a44442fc8d77049a4c326bbc0fb0bf207341b181d306e20c6487d810d13d2275c5048a1d07120b742af81f518c71d5c38e827504ee31fa61fc14b0c2e0d8c1ba81d703aa44441488c371c7630fc649841d192e445c6544c3f8a5614d423a81d703aa0f2c1028025009a4444013836306e230fc7ae8cf304f6318c88e83191b6e0bbc5028c6b821a43a2631cd17043e1cac884934923de09346db4c3fa1d210940eb81d507960814012804d2222170c2fc810d18c635ec13d92cd187d318e21281d703aa0f2c1028025009a44442e185f90cea30fc13d8d8718871a1c3094c3f941a1a1c4f8836306d60dc41268319076a28146bb8a06986f075c0ea83cb040a0094026911107a230c46298c631c9219d413d91ef186e0d8c1b8824d188e0c641778bb9125f1a1c637461783aa075c957892f1862314c62181272676185c63182a70bc619d46359111187e00cc13d82d50efe1df488487fb228244d2635cc531896103c62b911718d5185e99d83f9255e17ac1e58616a6774abc2f583cb03aa148c29881d7267653141019111004a012c30b8429097153160a592af26761a0431085c306ea0d8ca60c2910c954cee4978c4318624abc1ba81d506c60dac0eb82b718c60a9c5ee9111084a0a4461f827b17512f766298c31089e312a497ce3b255e052c2e183cb06ea07541b181d7125e320c02c8bdd2676289404587290fda472ca608ca0a6772f744978c8300b238ec0ea81d722224cec6678ca12883022c8b091ca97bb24bc6418c931c764abc0ea81d7082610746458c9722224cec25791b9199e328463a8c79033a486a497c92f07964abc2f58bdca6774abc99d814a97bb0fe429a83750a560dac0eb8617056e2f7423a53239ba2359c33a9322a437016490d91ca8c2f052c2e1837503aa0d8c0eb86210d02192c30b82910432080c012492f9c764abc0a585c307960dd40ea836303ae24bca2094c18c421a0432582910406009410c9298a88300a4a20805901161ca43f691cb1c3a113c6f05475811e087c0d38d0d2372365aa20cd931b5f113c6c5492f9c764abc1e5814b06ea07541b181d722221094148933b125e01646d7492f83ae0754888892f1b5f364c6d18d610cea09ec5e586871b5d24be014808b0e521fb4395910903ae075488881d303fa472c6bd827b041a24bc4968ad9004a013467f814d01a61c5a99dc68123d54abe0be837503aa0d8c0eb8c9918b638546cd8123255e) (q (ReplayFast.packedGroup 6 0x101c70a4cfb9bf2107c6f84ceb996a47d46bd4ccba54604060fd80a900fe353c1ba836b00f601d415a810122ca09740988cad13e633ac4f882c313fd31ce6cd8da32446362a080c07f015201ec93c825f00ea01e402981fb18e60404665841f1985040603f8cfb083e30d42108d171926364c708802901820a94257810119e61ca410f4cfb993234746cd8d871c2a00a4060841d020238b43949209043e33ea639c07500f201ec0298c73193234746658d9b1b0e4562639c05300f601e403a8cd90a6a14ac639847499b3330c68b8c931b264c3401480c1054a4502639c0171a9e18842e780190be216b403a807b00a619f49898cb918e6177c014808b0e5e1fd43018cd90b661a5c66b531380f64c3439487ed244a34b2986d23518f543b687686e2a4f302a403a807b03f601fc93c8d87261a01d41f6813113f14c3620f92fd9b260a94661527986d602a403a837500f60ad40fd807f24f14b861fc910aa5b71aac35052af808e4aba497c5c3125d4b3602584bca59712d43618d7ea56306bc05952af8b9e0a34114529b825a02a290cc009007a02a28f9c06925451ebe3d7922ca36b16fc17b92caa2b300a491a80c122830404394512b84a64c1288dc04922f539c61ba836303a6075c07880f5008e0a4a724c1d303ae03da721c1d503ae081403d80249c77170401d8c31a2b244d22c6c1d503ae30c2080c1fd0e6a1fb411981010b1a06143894ded8abe07d26e4c4071b9137662d88602900f30d44038dd09b6f38748e58d929aef15141c886e29ae742141d64d1b80f64bf2276c4ed0302346a3e5c4050f9533ae3418d5c995b14d4295847499170a944f94c7f8abe1e7c840871898c74ce462dd21d05a9312e90f880e9887101c9884c37854e48648e54a39a236054a11fc1a3098a45320fdc0a918f604640918cb100d230ea0fbc03525b505f633989948297017c8da40a982fa052c0fd81f7015208fc70a824f253108fe0fd80a9047e43f4712423f82fa07ec1028d77015237442da8c93029607dc310837503aa0d8c0eb824b048e0a446258f5d25ea44243f8823f004a0f2c2cb8df10c960ffc2ee866b24c908fe7ae8db706c6074c1b8803f014233cc18c82ef15aa035c50240a982fa07ec1028d7706ea07541b181d306e2075c63d8127047e093c1258247052228e41e58025007e028405480a5063233dc62d8411186e33bc4e789b9029e281251ccc5b0cfa28e42278dcd1ace177499c85b725c108fe0be81fb040a35dc6318c7f047e28e620284111b9908fe63f8c6303f607dc2f9823f053a31ec093865302fa08146bb822f1916373462185dd00c228e2645c44f18f531fe63181fb02fa08146bb81f70be608fc63d812706ea07541b181d707960094020829118fe113c02081d3186e33ac5b94c7f8cfa10443318c3716ed318e0a581fb02fa08146bb81f7253231ec62dc44f1bb1314ea6c802483ef05f40fd82051aee314c0fb824718b6318c63f8c991942322c635c03b0b6e1044937922298c705f40fd82051aee314c0fb824718b614d4295846f024e091c1028d770a6a075429581d707960094050847502260a746564c5b9926374470e8e151eba4cac20a83ff1c2237c48e08e2483ef314c0be81fb040a0dd40ea836303a6075c0fb8c5b1926387470a867325560f2c97e8025053a01041488f5d26722b0c3b280d72665316e0be81fb040a14d40ea852b03ae316c0208c6298b705f40fd8c53040a35dc635803f25564bf414e8c5b024e32b62278dd91ace3784991921d2671316e64c8c8b0822316a635c53503aa14ac0eb8c63804a1c561e5846e83ef09cc38a81f718951c56020871483ef08146bb8c3703ee104464c827b1ae507de1028d77186e07540eb81f718c60f2c012803f089e316e64c8ca118ea19f42ed927098a714d40be81fb029614ac2e1824f0bda31ac2374c4b992609ec7ae4c3798b6322a497c6870c2907ee0be837506c60dac0eb8c53052207ec625892f056e30dc0894c6b885a186261bc115186e32b463d4c379bda52ea497c1fb029605f46a08c5306c60dd4148892f18d630da631c5350a56148c2988c8f04f649ca625c1fb125e0d8c1ba8c53052235040be814b18c631ac6254c63986e312e69682a71aa530de29a852b0a4614c42358c8f24e637e413d867d089e37347068d770d0624ea0fdc36306ea314c1488d4102fa052c6258c3718c609ec0fd844f29c907ee09385cd008635dc42281fb015e0f6a6c3cccb054a366a631cd61054a32d261bcc4b06d60dd415a836318a60a440e98c37123e03744574c379a82312c093836b06ea0ad4497836318a60a440be814b03aa075c6bb8c63186e00946c38ded04f6359c2088d729bdb280c0508b6c9b0f14d42958c6e9aef07540eb83c900860092631cd411896049c1b58375056a24bc1b18c53052205f40ea81d303ae30dc631802498df484423a4c6399d633dc0508b7e98970dd4497836318a60a446a0817d029614d40ea852b03ae323c6418c73079611d463180250086322c625921125263262631cd4106d60dd415a8c8318e6048415281331095312e645921108223262497c92f07ba0d8c1ba8c53052235040be814b18c64aac6358c6f189533de4eb80dd141133ae05480a3139a03744f84c6f824e07540eb8043004a31bc6758d2904f607ec057884499d7) (ReplayFast.packedGroup 6 0x16142e082331af60a7421447e9a6423d7238fc08b245a04a470844298c421a04334437180b2353c6778d671ba21c7c094921b268e37846f286210b5a1a5c6f441019a9e034400480a9019e011402381010fd20dc421447b18b824bca214c5310a4600240548049008a12e21b8c5eb0012170c29a83630a560dc488b84291bba1ec423a831901f643a40868c350252389261ac1d313ae27a450e855f071207d43ab874b03c2076c29f814f1456141c4e047e98202034400480a9008e011402480271b16339c6b085c11b2604a498194748203034400480a9009204042098957222e38923d8c24d26091c7e0d3871f1ba9040600480a9009203444ab91171bd1034603f8d4f01a204041fc924b186a352238fc19b033a343a2ffc203008e0092080cd4901a2353c0e981d70bfe0404013802d193104062ff810101a21c7c3d88cc107961fa23d8c0d1020217fc38f83cb0f621fa672180491ba11ec608085ff0e3e1fa40ea81d70f6244447ae8e1d1b2616dc40347b19b161ec402c8cbd023a022c6698c728fd3014c03d87e88e3f17fc080871f18f6014c3f4c0750fd2364a63dc71f0bfe040463d8cc19b26016423587e999860474a6d87e898f71c7c2da83d10bfe04043d88cd318f601546398c93823a022a639c7290e5e1fb43fa926718e531ee65c8e1d100f016440947b180fe185c70e81150bb619cc6c98059100d1c7e2ff81010796034472180450e3e33cc3d88e1d0bb619cc93847b188d61eb608e8cc28e3f04042da85ff260616d4937808b0e3e11ac9118e1c8e3f015466145ff820203446498c7b001201240228047198204a433e8ccb08d633ec2da926f244635ec67f92f31caa36fc121829d0bfe1ec43da87810e621c7c16b808f04260eac0cd91048bff488c8e487ab1ca21eb42ff4cfb9ace33bc2db8de10bb6180c3fa872f011e087c0cd8dfc999719f40248129008e01141e58d4f19f6359c6778cbd0b6e0154045872b0e5e44243fa82130c060bdc2ed8de51bd2332c6f04cfb8252011c1e5807f1a9e074c689813501ea09cc68b872b0e5e44243fa87df2446472467d4d17811601546584d138f6a1cc4045808f00aa015c0cd91b7195d33ee6bd8d831afe332e31086970b96458a660c12901a231ec022800919260404660808b011e016402b819b19ce3434a4881a71b2d33060688c7b008e01240078c9302021cbc3fa8cc119961cbc3fa872b21c20f2c6a78d8b18e618842f891c91b4e172c6d586970b59332e39787f526a133066b38d610b6a19f42ef860298f704041e58e43192603440e981d701ee45ec139811518f61f7c3b4872f011632d602c8d2c98f745ec08a8d4f03ae074c07b828d04e60f2c7218d610cfa016461b808b1af61ca43f687e918f5324e08083cb01a201fc6a781d303ae009c017802d0056390c649924b01ee108c1468d6f2596338a63dc46b18f5324e6b38cef0b9e4abc146822d0622097a080c0d100fe353c0808c93004e00bc016802b03a6075c07b828d1ace338c92584af087d326607b828d1eb9324e0e981d71926326408a80f099333264a668df09933324c0948c990e56022c02d8d3a993304a46a7853503a614ac291853103ae442407b8273051a1f7ca6692729927353c3108c93008e002413980e9193244243ef8d28993332643dc92311a7532660eb805b00b201546c78cc10566044a649c047008a01240e980f5022a324c395808b011e016c02b819b236e344a649cd4f2212162c67794c91ace19ac2db82130c960bdc2e58de48b174384913410181a2040408a81d30b16016c2ee8c9322f603d4013804704e635ec3ef913907c5324e2ee81d30ce6324c8bd80f5004e012402382731ace16dca634c938bba016c14092228b17074c700917b223603d401380471b9a09cc6b59223221a1f7a080c0d10202081464994cd1c02176c339858b1a9e07540eb8dcd079201240128c9900a64cba654c27301ed324e1028d4f03aa074c0eb8027000600bc0168c930ce632649038c7b00e600941e4885d2991326629a81d30a56148c29881d710ba49ca649c1d303ae21746bd4c7b83a6075c65a885d851a03da080c1011aa6177c02c82a70ce648ba080c0d11a9e074c0eb8d8f1b4619cc9988d61051a011c07b40d181520404665807301a233ec42e8c831b1e368c9888d9290bb02a4665807301a2040467d885d18f62894014802b191e328463a92370b6612d46524c7b8152014c0fd808b0e521fb493382a70bbe07ec8a78e0090bb02a402981fb1932366c71f8029288103460548ccb00e604040fd8dc901a237e464c8d9b005247a2068c1011996345c6e480d11a9e18840548017003207ec1b1852310ba17748a78a250052173465485ef1a3a0ef4323485d8202332c68b8dc901a2353c70485ef1a3a3832068c0a900e201cc029829d021203446fc8d8f18f6499a068c0a900a607ec1e180d11932366c01485e526150346054805303f601fc0e98c9318f6499c6418d0d26aa19f40148d6113fe21744ed8a2d0116097c21f87290e5a48243c08ce705aa04ec0684c7b8152014c0fd87750e5e31ec0454c939926364c01494db24cd37266e48e15081a37c268bcd1718f700a463d4d1783f602a40808ccb00e6353c3418e0d2282345c8f48d9aa283177420681fb229d347631086830cd133ee67d840d1a2f))) (q (ReplayFast.packedGroup 6 0x28a603c93268cb319bc2f082a90c3e196250ac5cf14510c2e1858a1499f7013c9624cf38732511a677c55128f933ae12a936699cf10cc93a4ce380f641aa66cc04f2351334e29d84810add333e2a194b49997150c1d690a72969331e29f838909e615b486e94aa9987442c925829099834604a5480f2997b41c48c080c321e105ce0b981ec9973157c40b9083104a07d465ac2a928a132c61c885450e9620640ef944b24b532be1cf816f0d620c72656c55f274130862a18c209953155c2b64ca581d65132650c2370cc2431264cc16706920c7c18c869905be16b43308c6e992f1f8c2b644cb899607ca647c36906ba0a4a643c39d03d128e606080311471320e2ae818103e531ee2ac856f247e1f8c3299083231a03ec0fa4c798e02435a63ad11f0df131ce1b7835f042e0a4a637c2b70576030c9d84c5387364e5c18d4c478a8a078261dc073048530d639381f49843035c0f04a29808e0a341164a258b9652e250bc02f0b6a4c1c2ee802f0b6a13bc8ea83d4942b04fc9a049fb80b2499a485c42d24e9221e03593688f5b13d427984ef184117fe0ea81d70bfd163626886ba8af7012407b421385ee084a29ac03b24d904068a9823281a303440808c3a89db0d2c12c4101820213b4034929a89db353c2c684ed0a6a01bc951453587f2486429a81d50a56148c0eb80a9249615ec30b83cb1c86009423a8d411a6a0dac1ba82b50822103c7168cc71b2e1a04152894f090e255230bcd351a8a0ff469d44ed820248642c6853503aa14ac0eb84ed0c2e314c658836b040a52b44a482a51a59185e90c853503aa14ac0eb80af18a60dac10294ad120634b41528cb089db0dd4295836b0a6201bc04b806d00d6025404982b509b62dfc9448886820348640808429a2f602a2080c10124321634295853100de01b404e809b00d201ac26d842906d60dd415a89f3136e277c4fd8181110d04062c68617015207ec1b5806d06ea01a415a84ed020201bc295853100d6136c6c387ad110e27e404c8a28910f34341528cae8f5b4bf4202841b1be913b6037852b0a6201ac26d8a1513e6285c4f1809909da26ea080c6170152353c623806f0201185e90c917a8b1b1eb430b921900de02a48bd86170f5a01bc21583cb2432390c0eb81d5004a16340548d4f249645a41fb84d3110e14d4295812d08ea311c6a44887815248642fe885d025a34d46a0890b01561044474888712af05fc683490b86d60dd415a890b1206104497e485d816a02dc0df825a8f5b034461d921923e61eb405485350a5611c4086917a8f5b14d429581d708e24a6c089471f80ce30d230bc0d118750dc601d85c12269040629a852b00d211e2068cd4f01a204041fc8c4706e24aaa214d17b03f50dc60688d4f0a6a14ac1b880a900ea31d423a437182020fe46a7924b01a20dc403a871f12ad0dc608083f91a9e03442f585c31b3e32b2080c101085234ea080c371020203446a783cb1c8647dc42e87ad0c2e045465a8d350796390c0eb81d5004a080c512802f01161ca43f691cb08d631ca512cc6f1b151eb61e581011c861eb402c805519711eb61b583cb0202390c1ba82b50f5a075c0ea885d004a080c8cd837101a2353c8fb8a250d0231e465e8d8b054a25241f492431bd131e608080d11a9e080c2f585c303a6075c07b82730c2638ec1f486bd1b0531be0e981d718de358242ec37101a2353c8fb83cb0202390c0e981d700a601d463a885d144931d62f585c30d020fb43094a258f5a31cc5128dd11b6e00bca6d4c7383a6075c6bd8de118df32a471d4a2583a6075c33a8ca9186e358471d8d8a86e3353c06885350a5602a41b88075144a45946374371885202a40fd80531a9e0344647802901161ca43f692a300e6363c8e583711c0128960808429015207ec51280191a9e03442e18e4300f201d497f8c7518e6320c63c8325190d31ce6d78c73064a530a63acd4f04a64a646564c73889e36c2512c053003237c4721807900ea3362214c0d118e610a4014802b18ea28942578c97199e4c6464384b50d8e3292639c429005a34a46a7810103a6075c42e47ad82521eb2214c101085245ec02d811501161cac8848d4f229e16147248273051a44d469447e9803245b2214c3dd1a9e0344054842906e3188434085e706e110a602d81fb01161ca489b87ed1a9e03442e184290fd217b48a785850bc232849ae8ceb049218543438e588fd30f747108cd326bd10a602d81fb01161ca43f680a900e6354c8e58d2c86e314d42958669022211c2080c101255603441b885ed0202353c29a852b08520acc238437186e2040400480a9008e01246a780d106ea074c1b58d8b1ac2363c02d84012556179c2148d93056a04340948e3b04e603d21b8c0590202353c06883712556179c214829d0fd2382461ac5e522f11fa66a7810101a20dc495585e7001e170c00886210b5a00240548049004e1a5c3f481291a811fa602c808b23d21cac6e694d31c090dc600480a900920dc420084131be10dc66e684071ba1040600480a901a204041b8871fa22e35621b8c0590bd6011c0228049004e003c00480111a9e170c4ab83710e3e338c6798129011638ec39482730fda472c9088cfe8e3f01244ab8059008e009c6a7871f0e561ca487087ed23961fa40948c35268635bc7198e3b04e6484261ac0471a9e) (q (ReplayFast.packedGroup 6 0x502c0c48e20a99f2e045cf94af164153363c68748a9970cec54a50efa39230748778345174153263c8832ca98b00f414841fb81a207ec738c62d1ce1530e13382b5218a03ec3299491a92237b29d5c0fb2755314e1118c52a48f0aec92382b4a97f01b48f850ef96d2472460e90ef297d476e36b91daa98342049fd50ef8e0e249c07d80fd17ea0e9c33190eea97f472405e8c1ca97b098412d94b580da090a956c06d255952be32a94ada60652468409450a91b194c37b51c987564722a3ec55b27f551d63ae882f0f3d36c63208db0a8df05fc195544ba2ee0a4a70ec54f1c394aae9f292aaa477150422886e2a47348e49f290e90476516403b923aa88b495426d5313a47243a411d807709bd472667f91c8a55743a4a2c8472a39331cc8e48aab16220e0c61087492106512a8e4d2ab04ce0e6c6398385262651bc14982172392511499a546f870a18b42a086e310461ea46f45313870a099c1cd8a4514ce151410b90a50526033c3169312a5570b146398a8117ea0cdc1c292aaa8972da4a23c55f0e31511619b8a66a8830b7c09e8318a83f0e143704c998d7e357a639cc7302ce51a464c54178a2e1be29cfcb3126062eb2639cc7305962b749cf940187060e0456e4c7398e60cbc1a48acd07060eb43d1874b20d531ce1688c73161e0e0c61093cf8e924f266568b6698e7326408a8c73159a4ec61c1939f98421d2c3d1939786720eb29c7c54d0de54dbe3878f90855b0ab437b536b86ce32ba9b4c2cb17a9326664c936906922e829b4c70b06723e429b3c0cf26bd37461cd8dd106314d7e10b8294a6bb1d2c61053558de6527c13791f2a6a346a426d534987d210e29a3c6e9213e527a99dc70f01f14cce10e831ea64f15341cf932698e70e7c10b8643230631cc997c16b06314c9e35886f29933321c64c832f070a0eb43d18349264e47261c291c9261a2b32993c3491ca94c8e5c080fd16414bf603480710385326667f8c98a5e73814418415787d211ca0a8c18d07de137a002c157000a0542710d08103e5326664c82cb1662388484cccad0e9138861658add070a30826b7c20923bd32661c28c991ade059c1688e0d25e64bfc5b34d6f99324bf413383851c41326697e81152646059c133839b070a35bc10b90a525e651e4149831901da205c2e5863b04120d9c64c8cad11e535be1c2854116424bfc37090990d460d9c6b7509982ce150448986e30dc218b43518db11ade0dcc1709098a1ff514487f8deca647099c1cd83852646085c8528293019e18b42a086e3102e20843928c47195a2af2991c385159a4c3441493218f3e2c8284cd2f3122a511432e862d213138861688e0d1c422c3c852862d0a8a033c989c6e3262342ec623530d90321d2c2a28c470dc6033c31692eaa60f0d9c18c52fda5fa45a2982c79f16614c0e2af911aa5ff32b440b52fda1ea0b1497e52f38736085c979523da47a2fca97ec38506724aae95583aca5f72eb46ec8aeaa5e70c6418f8c730d4618b436f52d1842e096a965c6a31d0f13f42498e86a58b151437152ab8f461d2c93c42ad86b20ab419452a990321b8a915c11124554a8e0a4816715fa4a6e2a2839124fa077a949c4e503914a26110816b063d49f685d925a9be305bc18c45278a4e37c293ccc2115d549d6110917ca4e71a8c370526f82be05c40124dc98c223722936c3431ae6320a933c31f19f612f2921c16f063d48f607e8b66a45f060c0d5517986de0d841ba917895472a8c0c48a58a44f0dbc1b0831aa4330b84350520986360c740258228a40f24dc49c85aca3f30cdc53a51f7934a269c2d651f3888a18aa84cc2670736431415d92eb0526081406180731ce2085c11091f12132167c8efc2df0049476e1cd9099215e0b842d651d58eae2bf43a58dd8a3930b2c5ba51a98a5a11ba8c0c2b722ca0aea8acd07122b246028cdc167064145e685792a906f545b65228719157945a616282cb175943f603990fca2cb01cc8f85159808a03ca8a9c0c9232642928a0c2e106f544e61e483cb086d446e07e81f4a22f06240f751058b2a164435e50d79ba20c8284ec37b215e09ac2d64715879a1c52716c39b1c5941ae6108acc9cb344241074e55858a2e02728c69b0b5939263178fda9c8731cc84c4e3f84ce0e6c068909d052138ce24a84be9c5b0a4c712c30306f538861cd82c505a238345f982170cc138760ba81ec9c2b0c4414a4e0d85a22e7a65ec54f197938261a18f909c0b1ea41d64e0182921a8c25e4dfd8a1251ba6fcc17f03dd37d610b8c73063137c6135862a9bd30d0c1d64cff873a33fa6f2c1890aba07ca6f0c62f288937662a294869bab099c83c4dd186de0a626e6c65b0cbe16b26e4c0b11b7f085c1304db78aca11d26d8c39b0446198613382928cbb197433085ac9b5f3294a004dab806e4d1a3fbc41f0fed285e1ff8a168f9704843e54da38bbe37626cfc385295d366e02c91f89b2f102c93e4d93870e505a6c7c03b25a1362e202923c9b0f177497d4d8388224a4a109c5bf042534861628d209aff124ca464d7b821251fa10fc02b043d35be1ce93ce9ad70e249cf4d6787364f226b0c03726911ece01d87b2953713c454d4d2d80be476a68ec38d199d311e1c88c469a2f17bc68e4d1380ce4d7a687c41723bd34361c7941e9a0f0e849b74cff8a9e4e3a259c4d50965) (ReplayFast.packedGroup 6 0x55d600682e4aae7171435a557184c61e52ab7c8210e4a35aa9e9c54527a553ee2a2839129f6311aab6c29705264bb602392ecaad7007400780f0aad30f3c1e484b6aa0f011c022831898e73ecc740811f1e0d057e639815f2a0d559ea239563a3c63472aacd44715514bee5aa817f1529382665687a082bf382497d815f2a62558c1a29534aa630e9c63c4c73aa6255646398b55124e03ec8925559a8924beaa98ce0928d654c2aabc013001203ca997c21d265d4da62af81f2a3f318141f5843a9c1338248fc8c1d02be4da2aa8d54100820c628fcce0916d2558c1a38c7f1555382667f8e0923f2541e0af953f2aa20b2ca65cc7f16a947e60af95569c13541c70451d58672532a899d1b722653826aac956323aa2d547048a58a3ab5564ab1815f19fe47e4aa882cb23aa511a8fccbc123f229d41c29085875a4214a2355658e163e42ab1d2fb2ac30e4c8b9555982be55646398bc116aa557e97f941aaabb1c34aadc64d1fb55566aac839d22e64beaaacc15f2aae41ec97d815f074e555e6398bc116aa2bf484c8dd8aaab45042d64a398722425c51c8c46aaa70fa4a22c5652889554654a82cb14e9553e0c1817f16c15536117954b8ca6552607d82b8a8ab515415c47938f262042979d2f30df509b6136944eaa8f081c10282b6aa8b420437c5543888a4642193d3e9064d550618c952b045154fe53a953d98fe2cc28f0c6d923c1199633286670b5954ee2e186150b361922a9cc9271579450636b9140aa6f0114023831eaa6b2dd41678b9ea9f353e415d553182be54c2a99c0d901ae2b7218ac31519dd54c608a80f4aa5f124c25f84bb09f6492a3eac7d5098d47e68fc8bc083571d643a281aaa77f11d42398445277d4d2ea95934b063154b659f9447150154ae18c85d306395486a959302a2d345a4a9052fb99fe4beaa95c75d06b5482618d85cf241154a612d826100da43eaa93d50114b1547e1608aeaa5f74beca93815f058a547aa93d2fb02be45a45f252fb82be4beca88815f25f62fcc1678bacaa4b20bc3ae8c82a5f743bc97d533382d64cca9cfc071031d4bee9cf92fa855b20943c682ad0f29548e0b1831caa432f94a8fc2c117814bee0af8bf525f61d24412879f167d54768c98009234938263858e08a12b425492d551b8bea1ae2a8cc3f108dd545e412942caa2b1c9441755138e923082a88c2c905822f4a93ed27d1bb14e7e0af82c1273d543e4938b68a73f4e7c3ae882f260953ee3a994faaa1b14bc29084b8aa0713f40cc462b8686225a18ac31528d1057e315815f2a06190c99d50a7a14e0eb2265c55d0995542e8c9800922f938367068b90aa131544a3483150de5540e0af839b0d624e3a9d1c0cf2745540607e8926a9ff01a403682b4a9f3199c8f882b486130dbc1848292a9cf0e6c14a831703d9395672a8b908c570e6c0af862b068a0ecc1a2839b06ce0da49e680bca7274e4c1da462ba9f218aa951c6d5073638b4149852306261bca315d0b30c5547261cd82212989454e2f986688d5f0e6c35786450dd918ae3158b20a1df1c0407c462b82be04545c093030abe1d7441794cf122624541cd87010c860ed4a0e86ed28ba0da435486af0a36147c14982970dfa0884329917d0c553b6e06b81dc8c571a2c3158edb0b59057e8e4815f22a60e9c5aa90ef2a06539a877c15f22a60e9c8e48b5506ce43bc1cd94e7042e359c18c86a325465402a73d1c902be454c1d38b90a8f3039406653a5872230828a9c15f22a60ea2991c391212d454ea839152a61b2cfc63f8a80a2a705c40af930d21d20da41cd81152646085c14980bd0d0e1a0c130915308e54c360af8369073605c499182170526096c34380bca3b7503c8f985aca2a701a48a941718e0e02f20afd4ff239205c43298b5502be38840bf8a9506922e4277dc0fb124d057e77d815f0cc605c677d91c929fe2d542af8267057603ec9d2415fa9fe47245aa855f2a12260c77d826721de0e6c60d870d1aba057c15d86530be61994710945123b605fc414859504462a54986829315fa2894a3c415f96aa25fc4c180fb00e6043c0fa875710324c3457e85410c5e1b7435194e702e2057c9155509a39253fc77d94c316a938862af8e2128a153fea7f9507868a53e61a394f8a3b7476c8b1550587fe3a7a986c391261953fe8598efa9e373c6c08e8ebaa9f32c8463f8a669df73bec8e494f916aa53fca81c3492a0331fc54a54ffa39253e45c854fd890a1172a7dc8230dc953e677d8345264553de0788290a9eb205ca79c825281553c601e80b2a9df1d5436e54ed80d6063aa75c6070b5953a60649193052d539e1cd831f063a08848ef5323a646249c59054e587d252d62b2846ea6bf0dbc1484efba3923bea7b5c70b1f953beea7282171df60e6c1d98be51ed609842f690fb00e62d5407e8f8b9cce04a47824f6b9df601b4a5a94e507360ecc5f2811516aa454c07e8f0e9df70e6c1d98be529ca085c12d8259022a3bec54a833b1ed60b2415282a718363bfc7c586810c2201a49af944b807a02d277dc39b07662f94a72821704b609644c18115014a02645aa915301fa3bf477f82c9054e0c9460d8f0b1df61a04a20944aa9cb0e6c1d98b90a6a315949a854e388d63ec2a70d4d90165537e2f486b8a9b701a405b94d98016044aa6bc16f29a713f40e254d18aba))))) (q (q (q (ReplayFast.packedGroup 6 0x1a94ac386f6a8df31fc5a553ed85ba0ccca37523d87161b9278dc5910b9e54a234bd3032a5909be667815f2b0a33bc351826f17f6306c5aa855f295e2f9491e95c905ba4e1c493879f2b9a03ec4158c0f0f2202c41948f1b045e1a5c40282b8a47b057c5fd93cf27d909be667941d19de0e9436a86db02be09bc31e923d0b96074c1d38267215e52e41bd86990b5a08dc33290c484df33bca0e83a50aa2543c1d3826ea6832d2c63f8a8a84df057c08a826e8617052417e426f8b96074c325862104de478415d830b268207b4006918eaa230e1c6ec53eb980e2d9c554955905ba05fc9f5550f99de1a8ca87834b2a22578c19a8f90aa1f5444af1930d066a52bc5988a59070e543aaf3d191088a192aa92d5252815579619982fcabc7057c1648bdaab0b057caf18bfb18363074ac28b54abc757849e3923da47a02f41a582c9261948f691e892716cd57863268fdb2bbf577c5ea8633185d577e317863517a557762848572a97326b4a5c95db87460deaad1c3892b4557663528fe2aaff033cabf55d78436096aaeac60d29d5574e14886212ba3173c32355cf8c023ed2ae6c6011835572e00e8017022556c6199832aab4301fc042825d2b0318445fe55778c5a0a52917c4ef245d1e5e0a78389039e1e5c17c52fb8d321ad2835c389029e55dc6b54edb8722560276cd0ab15551a7e34f849b05c9333e76c815f1db62b345c58389199e2e44835874b2b41333e5908ccf02be2e2c566838904ce0e9c83590ff0e9146b6321956d0dd942e61d3839521713b6e0af8edb2b9246b497d8af316964c161c19532a5f70dfc1d687a10f4620943a58c212b6146b60af8bfb15fa2d5479fc38926093c8657e8a9525f6053c79f91ad1e41572619a833917f546b68db91acab8f052417c52578a36495a34dc6bb0d36136a350c49d0d41571676381271f05564e36b82e306f552e62d4802305c94f0e00d800d01e13b6e76c8ccf02be0e9c76d8af3157a530c11782dd27570cd49e1879e9db70e549c183a704ce057c9d587012b2625c45a58c070abe530c87f94d10e921f04493879f180603ec4178565231a1d740f9944702f62a2c2a180d7090a3b6c0a495c50daa18b432286eb2972034422e8499088614daae2c34b072a198412384fd038d43fe841882521fd564e1c482dd066a30843a488250f1a1bdc1948653045e43129d5c395074e057c38393ab01ae564a9d5c1cf02be30241c493aaab2742e49889592ab2b125425d557d8e0e4f1a93cc33305f13b666678ed902be49e45798aeb157a52bc9818b0f2106190c3d0959515fa4d761bf959ea4f34d7459f815f17b60e2484c9278a6bb54040af8b4b071255f45aa959f26ba1e8aabecccf1db255f4ae1c6432b2b1c04a89557d82be2d2c1c48c2116ce545c3a44ed982be3b645758bdb2afa2fd276cced902be2bcc6048b4b072203f4aca8c209db33b645888abd2b834c0c3ab8819216b15048654ed9871242d476c8b68a16b570498190b50ead57061c4815f2b2620843928c20ab7f0fa421f55bd8daa153424984fd08d2136aaddc38b1bc1425e1c89096ab730cf48538d6aab6f08640528260ab6b42ec9d25097905220c484b8e04ab67080c102825aab4b00f4078559d8b2219a2ab7c3950771398e2a2956e999f333c56e8e6316622f040af8bb707125674a99ce09075953cea7987a09cc7333c0af8bb715ba0e2473183a71bb22cc2667cccf2a665692ad8c79f157954ce66782cb071a4c145aa53ed869e4dba9e7c33f06822a52667ce6302be0e9c6678af3070e2af46ecc33505ba07442af879f124e1e7441580fb04c61e449f682b4999f0e346ec95330e020b3c9e78cceaa731a5c35c55339cc64ea46ec551faa720bf2868c263045e0ad2771d0d103b5398e7318add16622eb40af8bb707123b66981935d0ead398e8b4951f022a3764ad880f52a66073c1c682c1170249e43a48b3f2106057c5ed82dd1bda0474a96834b0f2a09e413a83351dc6398c76c863f014a08b2ad8c2cf2a2354445f955af898a07caad6c8290f3d56ae2f585ac85f71a8c17d55a997f60d0c54555a785ba0ab2a9cc6a32841544e2a6945caa1f561ca1647978f121e5a9d5cb690abe0e9c0af8c092a1e4eac3ce4dd99bb22da45888bd5071a4c1665695129bb3376498295a715ba56a41d38abd0abe057c579838b03a21e74a9c93ab84c64eaaad4cabd15d609940af8af307160744981875705ba1c72982cdd9161e2af40af958515e537666ec815f176e42d441493049bb337643a9882302be4264ac955758d3a55d2ad3cadd2b4b0b2c57e55a3a16a56863d1959f867e0eb2acec3311781425e1c890968ea31d440ed46f58ca61bd21adc27506b5565e2e79596ab3717241155599a10637b2acac7490ea6420c4119594ab2f010411555959bda564e8558b4aa173099c85c88290eae43fa17dc20b05f556463a988232195563ea7a90aaab1b171430a859d0d69562e2e482948eab1d54865556faade42aa84bc74b1032425c179925aab1317b48b250b9872215143a588192171561e16e882910561e1c0cfc7910e420bf4195819f0d9d56161c59583995a205c6f05581a74a42ec6f050b9988e42e4371557f84c60a5aabecb3f2af715149ced39d0f3d55e63a581dea593013c96455778e9a1e2417c53e98312157419593e903e5) (q (ReplayFast.packedGroup 6 0x527c379490f921e534446956298d0e47bc7e1844d1f2d589e73083acac4b4f1491984d8ac4705ec712560d86225832aeec851068620daa75c34902de5772999c3492bfe087499982610d661aaca7552e7892e4b9ab10d62113c157fe10195feac4334744e5561f81ae2ac2b0ec5590e4e07c2b0dc0f51d023ecc7668fc12bda107c67b561985960b1448f5507aa0e03dab0bc4f1181958565958d1d156d5836885960ca51b0b7c94656138a7a14fc56856118b32169c32753658b9e4d92973c2df25cd38662c88e18ac1317ac8f786190b321acc25e81772c11583e16f81630326051ab06c313097d578618895e0ac1704740908e7eac13058c012560788820f5c32751318b8e12da005c00b0012044a254c4a92261548e3559522a13b0e6c84e5605839607240ad8198ac0702bc09a560195363f22affc20504b157f63a58d1ca7330e6c9cc55fb828211a2afcc03f064157de19783acabeb3f147b992b31f4d4fae19c8b1a9ccf1a549f54e6187060e041c28ae08237399c08d8e611d954a960dc81b32549398608b8e7e8237046c08f8e60a91f01bc02080b6a1e743cc0f94e679e0a3af40928e669c4b1564a4781f2861b0c3471255f38672298a059ccfb01661102af8c4f309e22992af7cfb51f061b147dd55edabda3b2c0918e7eabdb049c0948e60abd70dbc1b08320abd316b4aa39534962b0b2c58a55e3a1c2479a9e9c53d283d2db65b693d2abc3442c18984bca3bf42bc8ef837aa5a30d24968552d85520a947bb53d396fa54b45b84b6d96da4f4a62bc21718ad2c5e4ef8b1b058a2c5a9f5d3eb163530d62ac8c34ab5335cc0fa48db91b6506c47e557785822caaa96c2c113ed50ae2748b52a7d71a5458b82bf16294f4e9e989f296db0b2c1628b6ca7a70afc4f853a38b52167c35e42f98712073c3a587870e3a078c9d182f8a68311d429b84950cc93d0e0558134855b0ab45c58f43072e0ab4095934127d627f29a0d3d31e860e5c156938316422dd45c081d10abe0b74a179340a7d703ac0f290e706d20a44990c29700964f527a1c2ad17160ab456683891c1a0ab4590855f05ba4fac05e93c7065e2e047a19320a7d70ab4590855f071238345ba957b0f3a2e84132839927062e029e9c2ad173d4d0641493faa61b153437886eea58b0e443a58819188e4b140679576a2db4fb416e942f0f1d320e27781810356320a156c0bd06960ab49a050b7a7f642dc6f04f438f3a20ac3c893ae9db31a949e947798a9e341a156c0bd065e0d2caf493eb055a074c1cb83b927060da41b68ed90aa233bca0e93c10b961de432595a903262a8c31086551e853b66af0930d01d6195414b82911fbe188410d8646855b0d2c7068ed9055a45b498683a72a1e4514522516d8abe0b741a5832f2a1e29141c4942d0f3a249c41582ab0f220ca2156c39905ba38341a5832f157a29641c495e32106209415687952a5a1bdc13183a728553b66af5879f0abe20a441788190eba511c76c916cabd72af452c8e6316d157a60958a1f138a543c4f55187a30e4fb2af1c7490f0a578aaf3c5431ad5578e1c4814f1ad60bf429c86a30ddd0c2e351830aab9b0b74a1755a997b62cfca088beea193170c86455a78ba61ad26bfc54f1afd56860468763226954d6ae595350b59536603494d9016956162e7822caa9f00549cf4aa3aa9e2a8aac0c331181155662a784b8aa9b03b40b281e4a79f4f3cad440b3808202ca00ac01b002a044a728d09f1ca214daa9ac7e9003e044aa67c25b04b202c43094143828652b634e82e4a8230b749f453c982220ae2706c1cf03a22af23adc54d096d05ce2a783a101da05ca095c75b025638323adc75b02564f1ca67514587123762667c07721f11de62e595e68eb704aca9a46df8c621b7a095c12b02be0b44603837f2b3e4f243d0475986fe0bf239dc825282e0ab2137c3f300f9067e1c286e28257333c137812b02be1cec0cf941d0c862fec5e08387033e33bc35195c905ba2d540e8954d0e3a1e1c6c9419fab922fec16e8c1d07161a940cf88192a9a2d5239dcbe50e76507432191688e7757245fd8c1d07161a9439d8817033d1cee1c58699904a505cad346978a9e464232ed55728950cb62fa9144833f1504370412b999e057c1cb819f283a18b432195270d2e0edc197865d16962a2c5db855f288e05fc06c87570eb61d643ae87790e761e44417832b065a1bf41ac8357045e194c14182b9041603ecad0812b08fe5604348465d999e0e5c0cf8cef283a172c31686432a4e1a5c1db832f0daa074c1d390af0c721a8c2a894ad03a20b74a87889714ea0e1caa687790f0e1c7417e826302920dec0f686990b5a19743038237282155362af88290eae1e3ca94c6fd1bda5534194550fa972511aa56d41d11e61b540e990af0c7233bc37886630c0e1a4234bc15f0d2e2f6c1608bb68d2f52b416e950f0d2d549e1a594248d2f074434b8a8114ea50bc3ab550f833652e434b54ad967e0b04598419f999e0e5c9c1819e9d230e2c6ec419f82be02f4197834b261a549ca378e910c5a543c0cf542f84ca0e1c38e419f96d20e2c35282dd285e1e240cf4e9182be02f41a5930d2a4e51bc19794ad0c22093412b8e912a1f4c0ca5cc7590f224fb2748d4b916b602141538e90a95b057ca37868b0ca652b4a5c46df8d4a1b7aa5ccb690716) (ReplayFast.packedGroup 6 0x149e6588c4706de41fa24ac2e125b502ceb2d80b287db159423c423dabfe1862059c4950166149c31d956107da1a1432f8dbf047a3a34645908d1c650fb6293908d0a4e02cc31d83ed1b7e4fca1f6c0b30736149c31d83b306d20d9c1d584950cd61a1c6399633052617ac10b861907d20fb4b0293469c3b1a34321870a9a8b14a429984748a4f125433585271c3a31cc78386630c760eac1a2834727ca3a34b038d449e0f125423985278166159c7e285270cc61254746863b068a437c7c58c8b9e0e322c7b94fc5868e59526a2ce811e0e3f047b9811d259d18ee05985a38ace5952293c5270166125433585670d1a190c38583ab068a3f12293c3cb092a159c34286870bd6495c2d18527068e0d2438591bd2305149e1e585eb0b4602cc1cd868716361a1424a866b0ace3a34b038d451a8e149c38583ab068a4d1a293c68524ae17ac34383cb0c76149cb1545a381660e6c3438b1b092a1a1492b866b0ace182c30891db0b4658ac38583ab1f8b0d1c9a34e1d887e31ce342847296db159426d40b396da423405949c380f20fda3fdd0f30add1fde2fc85ac8b0f15643a4874b21061f940fa81210add02ce5b684950cd60b9c2b385870d061a14993870b072633fc1d98e8d0166581c7408fb31f82107c70e40b3887e58c412f80b28b0f12545b68cff0b0e1fdcb0380f502351fde24a8c731d023e147d987f71f82107c4f489c1034246ca3fbc49508e619ac34385eb26aa0eacab090e922a1161e23983e90b0e3a344e1458787f219ac7408f071f663f1402a95951f82176c07a8ecd246a1fdc39485870ff64a82acac6112c5155066db83f6aa3b27dc1a189b6a6ab11cc1e592570ace1c2c1cf8f071d1a3e147e282a92bba4d544dd834314253d7e2238db696db125433582e716da0d1c1a2951d0d061a1433193e51d1a02ccb03964a816710fc1f483ed0166270c7af551d96da0d1c1a293f387561254335934788e6437c8a88e8d1f17581c1f489c29d1b582c7c54b6d892a159c38593270d621534343868319fe2db4746961b0a4a15949f98a9a96db33fc07a811b0a7611cc1f48b6d0692270ca4e4b6da8aa2db28edc5ad04d6476a31dc643073617ac23a8b1b0a3e111431d4e8da64e1ac42a6868308ea14b4746852d0a3e12ea8c1c39f0de545be63a856e8d6718d4777469b86ce0d7418d463b873e4d1c3794495892a198c235865f0cb611b431d868319fe0e6ca7480710d66002c93a853b23060dbc111953522de1fa434d54b788aa3b2a58dc203163549d61cd829324ea0a5a97ec5510de518ee24a846d0cb6197c23386630d0a1a0c31d932700161acc904839307664d5c1b3836b06da097caa084a30c3948262b3870a8d671acc35595349933142421f463b892a11ac3428cff19320d1c31d4c99892a1a0c2b38c988c7703d4af6853b2cb2596c21f44958c76159c24a96530e1642cc24a863b01f648243438dbf19fe542caf6892713bd482624a863b2411387670e949ca413159cb29870b19fe542c9634e198a5214cc237449599fe03d470c81110c7603ec2b395ed015214ecab0870b0d7e58e499384e50d0e125270cccff296e4bf4005863b0cd654741d583930e020ecc1b395952a8248240b784b11c31565612f80732c79547667f951d296e57b429d862d01a24bf431d80fb0ace1c2c35f963909ca1252a5bc68d25fb33fca8e95ed2cb6159c34393270e160eac67f863b211a4bf43089165ac0e58ba70ec53d0a7e2c1a0b1c00d05be058caa044958d62594cb1f95ed264e33fc84684952cae586a1cec39d1c393266993870a8fd31394a4e463b99320eac1c98701068e0ebc1a287e92cb61a3431680d122ca18ec32094b72be2592aa5bc43f296e01d41f580c9228257a28b2c68d19fe19ac70cce1901ea4594af691511c67270cadf96068fd332641a283af068e0e4c1d5856719fe1a1cb2e95952c92002ca8594e923060a5c03a822306260c44135918b0fd21434249960c8fd318142178e330fd1565667f96490016542ca749183052e006403a95e104460c0c189831106ea0ddc8c586052b2a4272b2ed2fd2cb71394b1752fd8a7603d4af692fd2cb35274b03c4f12c0d4bf6335860522ca45444e1856509260fa49e284d9231601c487b953909754a3624b928c9933159c67f80fb19321c2c99386b10a9a594c34380f52bda14ecb1c84e52cae05bc97e84bb0386124c24b8198acaf139431680d109e21254b03c4f313811256a5b84949f871104b0383d90db218948ef4ccb871a332a24ac54d087e11a41f583e9092a52844e182051f85595638596538c864c9ab28c47b10a9593e1e785a90b3e1ae426c564d8aae15bab25d6351f6559261cd810f04ce4bac149804701e14a261cd822125120c2418c5647879e16a42cf86b909c5591606796438706078258dc20705252c5658d8b1513bd59062e7864e9ebf3ecc7408fc1083e3d7ab1fd537231d58f612f868d1c3243eab1dc62d01a158e62ab856d0fc61f94841874b1bda5882b1bc4f1159146a68d484e2ac6b11ec24189f8ac6717142e4831aa58716d491b51519f663a047e28f73025201647e3c2a70bc645427e1cfb31d023f147b98fc71f82016420f85b310253d7e7e08e811f863dcc7af85b11b4600b49615631874e43a2184c39b061158be29d949cac5b003c008962b873e))) (q (ReplayFast.packedGroup 6 0x472c89b8cdb1cae11ac8b58e0aac7b58b41239629226e58f41f18d90ac7b091cb1e8dac99d3091c1e586d90dae148429782032c3616b46c685d31b524a0c674888709a612dab1ec3cb0db214cc1bc85290a42080c2fa832d2c36173c6c68d95089a3682b16c6d72c5a58f4b1fc5f509ae1b02b1ec2472c7958b6123962d1b5a019c705563d9a7a019c69756399b2a019c6f9562d84a2371cb1586c91c7158ae26981b5032558a63f78251048e09546c48d4aac371b6436b8203079217542d6560d8ba612dab04c3cb0db214cc1bc85290a42080c2ea8def865a391a6c4c6d90a660de42948521040637bc1e58d890baa0cb4b044d89ac1a36246d985df2c27499433e8db8ac1b0f2c36c85330dae0de429485210406583419685ad0be237ac9118e56ac1b173c2e9960d0bbe1b146d4560d901e58063628e4c9bdf5804b06960f1bde0a74b098d911b1a16d46c38d94ac271c7c6e792650cfa37ca6f7cdef2c1f17742ef8d909bdf1b64407960f0bde19a433592651bbe345c6f7560f9bd6382c2da8d871c4d583636c86d704060f242ea85ad0bde5826b04960b8d92371ab04cdc70d8a581671c84ad1cb55806b008db51c06488c36286c91b9e381c2568df6ac0358046e086c51ca658146f184ad0d9238d2b02c5b51b0e387ab00c5dd0ce6488c30185b32c024acc6c65601a56636246d486c9095a3662af8c5b50b66379a845c5e51a5a422c1b8533387324cca90ec06d049602da080c06702010b4e1b8921d05a557a613e9134abc3017c1528100abbb01b40208247016d5686240862f0bad28d63198635146956561cb81e48203177c08055938a7a5272a91c655247d06ae0bf8719066606aa976c27d2b41471618992eca22b00bc2ee91c524c9410e035803f222940ce33a8c36a03b40cc820901d081e410a3b6c067054e472c3b682d2a067548c81983fb209d548e1ee84032a4555564848331120d48860149220aa8f00b4045554180b2022a8b3c5e522cd54de12a92aeaa4740ac1fe9040a96300ec10a54ab8a8e12daa33c55927cb15bc88fd11f0f3d4f661cb81eaa79b120c23d8a2ca7270e4c34d83b4a6b7155c8b75355872a4e4a9a3c17f1c494cce38186eea10f151c27c9086a1af0e6c10b90d6a64b15142b590db24b5188ea5886470db2188a969d1e303e54b3e1a38170901b2034a0f52a186fe274a92bc6070d1948262b884612b3d47e62aa84e90ad944e61c481de98bf01cc62f50edaa8211ca6fec54f1bf9285e02d8a168f9701843e54d97805a365a109c037042542761c494aa84db043c13646a185c61a821b1c37501a218b41b182969f8700b47ae4e67871e519a637c5df25a52a6e01d9324921f551c637462987364f32305c3a127b1175e29e90ec816733fc05941458b2e1862059c1450b4602ca181c3d9251a0092138c3831ccd02ce2b381450e1602cc3439326816705140598567026a04341d4870b020e04dc138868d0cbe196c31485d701ed09c60a292090af60d4c0598567026a04341d4870b073e1afc08381370c5a18e431f827101a203dc8a090af061a004402491b70b5a09748fc85f90bee0c0c2b291d68607159c2869600828b48240598393068a0ebc09b813502163f0cb17890f09ca48242bd80b30d0a1a1c58d81450c0a182c181829306de0dd41bb93f309ca4fe484e849d2c1e0fa48d88b6d2a7243dc9cc4145963613940a28a9b24ae16542cb85910b8a159435c93f92732126c9ad490f89ca02cc09a810b026e15ecaf89139087e56fc23583eb121e1a349fc8289281e47ce0ea959286070a1418191f30a521b5c38a85aca4af172418186190bd63862181c303050a0dec29587150bfd3f0eb1784e524120d1405981371f861a1409a8107021603ec2bd80f7002201248db92572692249c999525789ca2a6cb0493509f8748241a280b3026a041c08583af0e020e4c2bd8fc30d1a11acb0992ce9f8718b40689613293a1394af891391f85482690480b324ae1a141cd86831636196c32f857b026e45c407180e91b7e0e6cb1784e5268e57c489c93f91ade0f5ca9185aca4af4824b2985670e1602cc9049257021a042c9aa92a10c0e43ec9fa52a1816648241cd93550d0e2c6c6299257021615ec95083b306ce58bc27281450c0a4f949f9c3c9079610e29f2c39b27f2548c8ed414589ca186454d859f0bd617a42b2935127f2051426c5355a4120e6c2bd868d1b7e14ec950828d07661a6c1b38319096a52749a3c4e5088257c2629c5c518a5270e26989c2a59f5274272843f2be148260598137026a041c9048cff264e1b9ca9b80f6a4134b3c904533389d213cc52b52e789e62932967c0b324ae041c1c992a107660d9c96752db871e1b82468c53d0a7e2342967ccff2a0d4aa61c681e0a54304dc0595139a27213c448645d7873e004400780492c5a011ca4f85230bae555292cd41b15ad495e09a80b2a46b0e1495451a98026002407b4fc5840a4962733d0a703c115ee2b38fc50e16399c059813728d604d4061816f0d62594c2bd84bca2a3056c9735121a80a1f8a83fc5e92351399e0598135021a03ec09b80c30ace3f14385946b09ca4c9cb29863901ee0044999853b1ccd3f161a38f8bacb642327b9c557224215b2783c4ad063938ce85d941a99171b8c41087c7195118ee3a58c47019e0e6c14b836f1961) (q (ReplayFast.packedGroup 6 0x1b6429983790baa459a3b5c6d71bae1dac6f54cf984060fd462685d50a520f2c29086d90a660de465dc32d18d90fd61e586d90dae080c65d85ad07ea32ec6388411082a10641fc8c5504060f2c140837706e614bc020948f0452384c8e19217028e00949fc93f699e3485c0df831c997731c4208841907a20fe414085d318aa3454711804100de02e40df86c51b7131c66a584e1840617246f7428185021384122824904061fdc2e98d4b1aae1b146994c398bee382a140c2811a791fde36c86d707961fda1f2d6011b790a0614083e519e2313465d84e1049231742ee824518921b5c36a86c518d231c4ad383170d8230e4335927099e313841ee86d90a661b5c29483c90baa458c2374cbb89c209241f2828118ba0f7490f4a17895e3c1a140c28109c209246a544b3a41e0232140c4e10502586c2fb84b30d8a1b24b0244b389c20a04b0d85f7048a371a140c40d0bba016c2708245050212cc6d98dc31a3e087410b9613005e1fd4397808b022a048c08e8c89231e32ea259c28109c209146788a17096638dc67c81a11a4a396c682c4d519a933e6206805b222a19ac3608e5c8967016c2708d1f062e12cc688872b19bf438488844b3942e06940d08cf919be12cc6824d1f8dae1b54ad34cf18502379c67881a9034a36ec6eb4cf18502379c20685dd00b60f8c3df87bd0e621fd40469353101e00ac6468ddf19e20c5c50a428189c2091414086c51b650a062708245081a177402d82811a3d335636b8cd49a3f177493286c50cd6347a66ac5f70d6d20566cc8dad0b1b1b5c3b544e19a5e33543f787ed07ca2054270951b1a0231a43618c6d18b21b5c2c6880518a24b646324cd587ca2054270951b0bbe1b6429983790a5214841018cd5189a0f242ea8da31a0231a42d9860318da0cb490fd14b18a9368e36c86d50cd619e43238c6099ab0f94270951b19aa31a43618c590dae31b46d183ff18a21dae2fa876a9b471b5c911880518c93356680881489c3546c66a8da3081a01642704e078f7a48c26d1ccd50fda1fbc3ba872f2a36177c40a86d70daa368cb0485d507921b6429983790a521484101921f0b66381c1968e5a9b473404af88da2a22316d4888521fa43e107c9a7521f8db214cc1bc85290a4237cc8b3c32d1c4d368e6d1841f0832374a6d1c5df0c06368c33e8dd29b47177c3018059005e022c2428df3102604746d18e1ea22310648f34cd580b2546c66a841f081a394e91291cb1c3e37cc6d1c46b1989335640a86d70daa5824a8d8cd500b2394c3f890e12be2472c8f38da29ca757c402c91cb0bbe180c6d1802f13f60b24aa095e30e55368e36b8deb100a378a680c6d70daa582266ac0592a36177c40a91cb2c1a387c33e812919aa0c4c1888e531a0216cc0158d238c06487caa04cd580b2472c9128cd50baa0f2436c853306f214a429082031cae0cb470191fb2442023c6518a151c96368c3f7913722ce060c6918071222147ee394913723f6459a888c059142a030c72591111b4604f43fa8d010e5e00ac045560daa364894b0d8059102a17bcb0687b700b2488466d8e27195619f4094808b011e00ac0cd8d05062228547ec8da30fde44dc8b384c30306349c0388194ac1b586c2f785f11c15582618995a6ab5719bc61b551b902a094c6a5532da56639026e0c2732c3601642f88e411b82326c1468e3d1c2e397e3378129186d3706b0d85f11c8209cc02c8123186e19d470b48159b82352c40a86070bd21b0472f522986720cd45fb4815840617246f7932d1a66586c40a9228a9bf104c6f952298dae1ae47054815a9be00bc20092291b5a179440a86111a324acc72b48158c260cec40a8e5f054e1a1472b54df8dae1ae46f5532d9b820f9462e932d0bd231b2996cc6d24531b5c35c4def8db21b5c1e595aa9b830f942fe825e9b6b1b6429983790a5214846f58dcf07960cb26d4d61b0baa0f2436c853306f214a42908203065a17c472b866d1fb1347e3608dca9a331b64334829d0e3d344620c932c8d830d941b686d507661c2226bc6d729bd0f9636b824704a20f9426b86c11ab6546c6884d159a32375c2088e129a233444294852f09b61aea688d1c11a2212b468a8d1f1b6934568e08d11095a10146dc86c51b520c946924d119a2a0ffc6888d8d064a36ca6ddc4b119e134566da8d91064a34526c4cdc70d8a396a68fc6c51c0d346620a841b1ba51b06360962b07ca0fe436084771c721b041f283f904a211dcb0584d68d830f9436084d699d333a420284111b9d33a66f983ff1ba51b0669e83f907fe442c69b44d784aa352a1f2c25507ca1b046fd84d72382391a360c3e504aa58a4123928f1b39135e12a83e52c120f2c36c853306f214a429082031bde1484297960c87cb58a489b87ed04a20f9426b85df244a33a43608063064a472c65d8dc11b7648a42358db48d831b5c294852f1a4e346468a84db00ce1b048e585ef1a45346636c853306f214a42908203079617d4196961b0b9e344468f844d1a3133a66748d27238245ac68a4ce9864a371c8e0916b1b69135e1238d2e87cb091c1288d890fe243841f285d90bbe33a4b0743e584a258a43f686d72c5a58f491296492c7e44dc3f691cb09ae1b5c1f286c10bde45ac70143e5898613541f286c91bed135e36b8dc10bde1b0426184d707ca36d2b24d6290fda) (ReplayFast.packedGroup 6 0x3349598e410bd2395a2dec3dd0b7a3172270c0cd09c217ec62292b318c917ee2fe83dd05ae586c2fd81950502033402d87b723f604a4045802918da4abc8884c6da566328a3dbc195050236846d292af18863212270c2d72c3617bc2708dad05ae586c2f7819518da016c06681290f6e5502636c2810cee4abc7ec47b7819a1eda33bc0291955138616b961b0bde31b20cac2d72c3617642ea80cd050214cc29482030c5a06542708cbf18ba19dc2d88ce118a211bc2f992d5188933861bb836d0fee17c4622868d18ca0adc6924cbf85020b5c67d862d06ee0d9414b8ce1197e0b5cb0d85330a5211c4333806919fb04b48c94ce19c3232fe16b8807884e442a270c2d72c3613842de43d58bde38620cac19500fe0b5cb0d83d51a2216f421f86708ba7016472f43eb80b256aa1eac6710bfa065403f82d72c360fac21f43039b4612ea0cac12919c219dc16b961b0bb20a049648671085e201c2f980cd0b62180c3fa872f197e33ec316837706ca0a5c2118d0101860f541e4820313fe023c085819b060606542e94ce185ae586c40385ef0ce210bc7234cbf85ae201c2ea83c90dae080c6e6480785ae19c42118e188ce3442c16b45d39a9634bc67085b100560f921eac2d709f6442a16bcf0705ae0a0486f42d785ae3c1c2708d571c8a03348a586770b620f546c695e100b232fc409846b1bc50f56722844d05af3c1c2708d571c8a03341ea8ddf1c7a00bc2da82d71b420f962ef81290cfa348a16bc3d504061b5c36c8f07079619c472585f10b5a174c7268d571bbe00bc2708e3d1c8a03341408d1b22aa0a7466881290cfa0154045872b0e5a43843c08d0f25060b5c7188cfd07560f940de83528ce30f5478384e11c7a355c722828106ee0db43298671100e368468d868d057604a408689fe900f0f546ef8f0709c238f42da8d57019a201a1eacf0709c20f2c6ab8e45019a0a0436b8203255e173c6938e2b281e1fdc2f883d5089e326c6518c850b6a201a1eac2030b9e0f546da4d579c8a0f546ab84e11b9e383c2268dfe9c1f0f542708d270d0e383a6abc3d51aae34f26edc5330a52451a6abce450502463c6ed8d5718c23134957844f1865355e8cb83cb0dae080c6ab91c10d86393472d8d271c5617d4a0751c187961b6429983790a5214841018e310b9e0cb471c5197a382356a6edd18f1c8a0a0471e8ddb255e113c64d518f9a6e113472251678d8631b42c68c58a29711346ed511580d64ac2783c3d51a79397615389fa9c9f048c02c930a9c8b0f546f984e11c2e37dc1ea8df307961b6429983790a52148410185d322cd38ae36c86d52c8137de7118dbb8d86389c2c68e129a4f1b6436a95d09a0314cc8cb43d587aa34da3dac061246116f62f38e188b1f1a1470c43d58b7a113469385c90b7a16e42c78039029203341408dbb2a1a0f5468087b51b721cc46fb8c55086a4a1c7134df780b637da6ddc1491b75349e2de8d2719a9375e72085ef1c8d349e2ee85bd0b1e033433c927099ab113470b45bd8b1e033436c86d50b7a386c2e786470cd638ac70b85dd24e116f62c781492a1a163c0a480cd0a4214bc25f85d30b7a080c29486d70a661b6414080cd07ba174c66a84fb09f224345cb85ad09022e6432f846e99eb458c70c4cd5819a0a0467a92af19aa113c6554cd58dae482c66a86b71b3a17bc9964cf59c7a482c7ec45bd8db21b542ee92710cd619c43238e4f1c961c1c8d7928b1fb1163e6a1844f1a860a0467a933d0a5e148425b844d05024cf42c785bd019a349c6d185cf1c7a375c6c34d2785024cf4693858f1c8a4abc72e8c889c8b36f43628e3c9a4f0a0472692af194d16f62da85bd1c89163e140933d00960f74acd816f089a349c783858f255e16f47264d278b92033414085290a5e10d49778a65250e138c5ca81831a4d163e06682811e0e4abc630805b005e479c094858e9baf1fc43f790e1226e375a715c6871c5544469598e4a9e0f172406686d90daa30cc64f802f0c8e1a040948d0b194539763628c9a99eb33d4140844d089e33f49578c769c6f016c0158df7834a02326ebc3d5000248c26e1c6d7104d37060de83509b77148429784be9b47012c98b4d5785024cf4a8643f58c5e2192066c3f9019a442c1fa8d1f9a3e101c2008dd29a3f31541fd8c4c87eb03341fc910b07ea3144a6f8dce99f31b543834cf1a29631542068df2819b0334034852907ea14cc23840cd80820fd41fc8281017203341e485970b3e08ac1fc836506e6355c6748cf1237a1dae6fd8ddb07f6385a066c3f90502010405c836506e603346d18d1f2591033614083f9008202dc3b5801b01720fd41b283730406355c90b81bf019a4fe49a58224819b0a0402083f901720fd42998377016e1dac6ab81bf242e33a408a86d90dae0d9436a8373040603340828cf928b25544a958273052e16b4323866b1b7634dc1fd8d3c9b77385c6ca96390bce30dc70f476b850201041fc83730a5e080c012876b1b470fe41fa910b1aaf355c6d18df707f6384a6d1c40f07fa37ca6abcdcf1ba6100c6eb4cf985020ddc1b282250456173c14b476ba386485c0a343f587ea1dac67c8c7125c234548e08dea9a4b0a9c5c14d1f895a33c23b5c3f509c21dac6ed8d1189c2080c2ea87f71b3a0a046e08cfa8ed70fd420f84210ed614a41e582030a42)))) (q (q (ReplayFast.packedGroup 6 0x47dc31789ac8eb70f241e7875a915b035c4564d239f2e3e9c2008e809a330f2c1e48d191d323a841fd8ea69a330f2c1e48d19080e104c80b4d1987960f2480f8401206d1fee2ac87fa99bb0c947c748038b2e167c1e583c91a45185e1df86db0b4a165c1e583c90aea185c66e88031a3234d42bb854b0c8e10e4466862f1f363edc22784851da220f4096924c9a6b0efc2ba861719ba200c68c8505225134662ba88bd0a9634641e58d3d1aae44a268cc5750b4a167c1e583cd079e158c29b8e1908e219a41598d191a5d200e2ba8617079a0f3c6af85810a0a22f42a5880299bb151c2bf8cdd077e15d430b8dad1a6a34ea6d6c3bf0aea185c66e8d5707960f2421b86850e2934ee6ab857507960f341e788bd0a9614dc47585530ac251444c793a3105e1d747e495af1f5d34d632987158ac61c5266ec3cb079a0f242948d371abe350c2378683089a3542401c5630a6d185e0e988bd0a5619422bac3cb0792200c66e85750c2e34ec1fd844899bb0f2c69e83ff07f6019c6a5457599ba200c1e683cf106a15d42bb8536906b0f2c41a806706f1337640183cb1f6238cc1fe84491f95200e6d683cb079234dc7d18f931a6a100c6ab8f96877f0f244018f95077e200c0338cdd1c730ffc7da4cdd90060f2c7d2406787963e947df8dad08020fe42cf85970c32184c93f86871f7239fc7db8255049e16e47ae8f710076019c66e95e890070efc1fc859f0b2e39144018618906b103c1fd8fa690070efc7228e331c7219ac3428687106a39141e583c91f263e747cd84070bc2187c73d824f1eda019c15388029c8b0f2c1e48e451f2610147cc4e4587f610447d44e399c560efa719c3cb07923e8c1fd8fb09c570fe4709c59f0b2e184a65fccbf07960f247004e0f88325412700ce011d2a100c74b4e01881e0ff474f4cbf882e32fa6ebc4e50ad91cf639e93229b9f38cc68e4da583fe080438e463b8a8a115c6bb44499a82350c6ab8fbe877f373c6eb88290df2112431d83bf09f614146d244498c7611247008da59b4a2672700c5531c01380e05684389c030f2cb27463b9b9e18ec3f28dd78e96206462384551aed18ee31d85452c99348e21c8d23086d226e279889a9b9f18ec6d64db587960f24a6e4dad87923e5231dc63b077d355e2bb8575213d18ee31d8d5719ea13ec4148505281626726d4c99d2a4a23ca6d2c55d11e5355e31d84e50a8a33d43f28ca89a4f0e4c1dc463b88920f241e584371a4e184431d89149a4f18ec1e483cb086e10e40ec86db0b3e165c01180110b52185405880af0892216c0af86b502f212f2692c85b02be25c2486c4511f3518ee1e48557121a18ea691c0af0c2918ee31d85450ada0f2c1e484391a2313a4279888f090602b442b4cf587221d2c40c86f5a476311a31dc3c90c7620a437a4ce18906210237ac3cd0dea5392486c7e50c771d2c40c8ce0877f0efc1e483cf19ea1d5c486863b096d24361e5924d01f637b44754835889e1134687473da17635da224c3c9079e151c224863b897212463518149253511261e483cf29550efe1df890d0a8e1124414940a88930f241e7874b10324c8c92d81490d4612fa1dfc90d0986139468888350a8a073c1e583bf00460064008801f132215b43f2874b10324c8c6238d1d24b635dc0a48031019e112406989310d4618b43cc84910a1a066c352896702a6435c31d92eb0e7a3f140df81b71cde1c4a486c4e51a2215144c784f9132215b43f2874b10324c8c6238d1d24b635dc0a480cf12621a8c31684fd111635ac4b390d7121934462ad898f09f2155c4c84d0fa62235da67ac8190e960f24670d25b1c024c8a65fc3cb079232ee20e840b202932162dd92ec98e301b490a4c39822e021a3dbc0570f6d30c602d802d1861285e2db86028f6f00b40d0808c8cef57fc4844671872e4e0a2fdc38f0c6214f437145f7872e32f2270c5cb0dce468a262c68d052a2f2a1bcc3791f823ecc2028fa687ab3ebc2628f4486f30de47da84091f490de620d84031f510c0e05e83b307321c1a16bc5b71b0d0a06310959d0c8d06562a49332819b03340ca8e1305ae586c14092c906f236e41898e230d860c0a1bcc6c90607389c2f48e16819b033414082d725920d941b98a16819b065416b961b019a17dc71340cd819a065471340cd85020b5c964831305ae586c2f785e90bea06540668df31c46365470b8e1f0b6648da0cac2d7032a0c0c218910a86070b5cb0d83030bea0f52196c391215235da181c32d0606582c71c4303832a0b5c2ea82810a4214bc1dd8302865b065416b8671086631c46fd961b0baa0f2406686d90dae0cb467a8d9c865b4acc6eb419589c20b5c2ea83c90db214cc1bc85290a42080c0ca8cbb18a1065627082d72c3606542fc8c38832b04a4270828105ae33ec139961b032a34446fd8d910bce01648198e02832b04a4270819505ae586c2ec80cd050217ec957832d192236440148e4f054e382c2f78e02865b04a416b961b050233ec13985d507921b6429983790a521484101832d0be219f46d68059186e395a2fdc28105ae33ec139961b1bfe36842f88da900b230dc72544e187ba1b6416b83c90dae175467a84e08b7b159c38344e1819a0b5cb0d84e10b7a04a40ca85d9050217ec2f385ef1c7a4abc33b914e8bf717ec3db4c6d885e442a2fdc2d72c36) (q (ReplayFast.packedGroup 6 0x52141ff840d1d2d260e1e583c9202a383c81c497188c20eb24b3d5fd0fc9254645388fd2156238a4a5d39b0fc9232616e906a876b4c1c1da488f89e613a444743158e0233bc351941d0c8615441d2801f28d219c46608149017a0cbc18a84b100ce216c498894b12ce23ac1c3826505ba07449a6485b9b6a380c1a847a58b2e16a467f86b48ddb03ac09946df84aa186217cc6df0f4a0be4692885b0dda1c044c1837f2b3e1e8c3a589511e0e3084464495185f24072376c2f90f4a1b7c00f86ed11e715441d289ad28391bb617c89508c570e8c32186ec85f318ac47988c905f20ce44c148f38c5623247c082f913060e0c2a18897a14e077a315c62b12e2353444b950f11e518ae3d280f90f4a3c1c3158dad0f4118ae3d28f071b521b7c38089831a9a18ac1d285510b4a167c2cb85a9075a0e0490380eb0c86539c3794dad904a502c6d64da98dbe1e943808983208e25c26a6c7a520e6232417c898307063e042a181df0e961e8c6a6959f12e135363d28d3582de3f024d6c6431981254646482f913061e9436f85a50b3e165c00885a9003e216c16282cb12a2481c13383a30c8603c414b47a58f4a26b41df914a934f0cfc1c289388f4b26b43d2898313230e1419f8541127342a486547a58f4a25c44d6859f0b2e16a435c86b521811e9617c90d68dbf3e042d2859f0b2e16a44c888c90dbe1e944d6838507160e3c4c189711a4a481c07586471a6a3c9c70a92c68f4b264446487a51306516c44b8da9132223242b28f068f4b264446486df0b4a167c2cb85a906fe0e0469293c1240d1b7e36f85a50b2e191c69a87071fb51b7e80c899111921b7c1cb89a70b4a165c7838551278251a42a989390c9618cc3798d4d189e3d84161895122e6542413a879d12e11b7e4c189a70dbe25c43d289ad1bc2465e411899d8f524e5a3d2c99111923e0478385512126225c31593970f4a1d142b2922f13391b7e4c19019132223244d385a50b3e165c2d493970f46206436f92071bc24f044d646df934e260c9cb87a31032264446485a50b2e09cc36f89ad0e1e465a8e1c6a51fad406680c899111923c1c80ecd250aca23cc816899ca033349417385a50b2e16a435a89ad0d4a191c69a8fd69b5b15944ce499185f2260c1c193970f461d2c17c898307063e04372c54303bd0be62d485970b3e169437291f705f20cbc80c89511b5a25c41c481d91f0226448e182dd05fa545c3c249918046004480e81788dcb0be46d681d90796008c00883c90dca05e40dc81bd00ce10e44c846e585f236b44b882dd203a1b9276cc701122b190ca2e46e585f20cbc6d6897107123e0437291c305f91b963c4881d0f161c9444b8dad12e23e048e186e5122a4c8c6b589ad0a72517248ac2f9065e36b44b88f810e023b644d646e5922a36b44b883890c5a190c4d685450dc9245617c832f203225446d68971071207640e78f810046004449c8265122a0d2c0bc82dd269a470e1e483cf0d461a947c689ac85f30efc4d694250b52165c2cf85a523ee470c1df89ad073240644a886550a8636b44b88f8111e6514416e833505f220a28e1d01912a216942cf85970b5224e48e182c323ed470e1df94251359463e3218660a03324546d683a703b23e042cf8023002216a435c901922ea3cb280cc3b3073240626d6cdad02de225c63f88f2a28f0e9435a4f819f02225c0a4918f228d47061a280bca31f05241e783c90a9e12fc2cb85a919fe463a8cbc64b2839463ea3486b4a297232467f8970a2930f241e79558a28f23240a78dad12e144461d281eca1af33fc46450bb8a9e12fa80bc0eb073936b66d68fc187920f3c3588f8d8a9a12fa7c0cf8d202e260c7e090bb1f0214244c84f81a1ae0f2c1e483391f01435e0558914a17742ec7e04e8388023a0a7c6cfc11f1a42ee0df8509132213f42cf83cb0b520f2435e8e891f4210047d74f8d9a4a405c4c1833f1a6634c47c6854d208e427a7c6c2e70b2e16a44d686b50d4a3e327c0ce791efe10047c050478aca2674819c37f29e6567a818c70f025540b616e833527d1405e80b81491f8240b442d859f0b52057c80e86b9203140b60118019203a24540559503038140761a58914a02f405c380937b122940664d685970b5225c435a86a5066a404a80bc5a90b2e167c2d291f71f82142427e89910c261adc3008fd29fe70d1c05e4fc180ce2644701885b0292165c2d483c902be12f47ce86b49f4f02b40e54f9d87920f3c2a684b89e0f1b540e98551213d3a8681584551ded3a661c28de89d2b22f406e89309d0312044ca4e5f890615ba701c3cb0792380a727c255045510a600c8011085138ce0668d791c7a392c9958c9e9c5715242a58999077e22f268cc62f0c6a24f265fc4f109ea225a41ac3952729100e1d3914880cf32fc7158403106a019c68c4e2b879220d41e58f929b5b0efc4d64d3b8b7657a268cc3cb0792346480c841b202934662048403204132fe65f83cb079236b47198d3b049e393c7f98e2b203a19ac69d86850d0e3464909902e9cb709eca7d4e4f9c660fec2cf85a90d724132723c27d211538ae7238e2b1f81391e71983ff07923e5a719c3cb1f4d36b61e58fa707f2167c2cb8619079234ee69d901f07fe411a69dc40507f640b20a2c59f0289346682583fb206132fe65f8d189a6b16942cf85970b52) (ReplayFast.packedGroup 6 0x5f41148fc51a9214ec2cf8019079a0fd487680fb079611bc2b28011003e051418a80670a1a51dc21bd45b01ed0c56475898f09d21a52114c47b1d0105f61148fb70b4a165c327864b284a1bfc2d285970c96193c0be86870d6607dc18a843700ce08a4068902b069614342b284a88d6707dc0a2817c886f004400f80f71d2a3bda0bec5a50b2e05f47e2864a82fb08a40fb83f507960f2481d9057204641441ff8fc502f908a621b81f707ea18b435986e91a9a08a2374c7010d111ace21b8fc5100510de0fb84370c5a0fd434787010dfe0be47c6806709ca19b629d846d8aae44842b5443783ee384a114c9310c6626520fbc5a50b2e0f2c00883c9003e0fe446d81f70c9611b421d84371eba08a412380af01e61acc374866d2042115477646e987ea3bc413f88548cdb16c4008801f01e60f2c336893d10c2036477492371dbd1ace1fa83cb079240ec82b902320a24b0c7fb44378b4a165c0fb864b11b61acc41e83cb079211b40fb88db07ea004400f84370dd24084829827d127a195422a89211dda11cc08680f28dd310dc0fb86e890ab0fd41e490250022007c4808455015e03cc77846e984fa19e449e4437879216942cb81f70c96236c81185c108da41441fa9057079640ec21d83f910aa416435986e908da16942cb81f70c96236c82883f520ae0e641e483cb086e0fe4008801f096241c407b932b1ddd215636290031fb2491491b8ff688db07dc46d86ff05f211b41e483cb087233ac7ae85a50b2e192c1fa859f0022007c6f08615015e03cc48e889b10ca41d241ec0110792007ca0e905b01ee3a82236c46d086a16942cb81f70c96236c4a08011003e03cc0fb88db219a20f2424c557292d20f6008801f01e616942cb864b07ea57b4424883d10c2037483a446d83ee11b43598551213d1ace0fb86b30dfe1c1a359c5a50b2e07dc32588db10aa16942cb864b2a2511b6008801f01ee41520fbc8db0dfe0be4008801f08da03dc0fb8fc5115a1c0434390550022007c07b8e03123a13cc43488790d66228248ec3c9203e412422a8eea915b07dc7e288db00221bfc17c846d003e03dc82a8e030022165c6da82291eba007c07b8ef7209e219613d84f310f107de7e281f70e0211b400888db0b2e18441148f5d0022007c07b8ef704f622b442441f78022007c23680f711b60fe44328fc50c2233ac7ae85a50b2e193c1e4891d204607dc777486588da236c4328011003e03dcaf6446d803e11b41cb83f50796462c8ac446d91b636d437f82f9062a0fd41e583cd08de53942a98d5708d9236e37f82f907ea0f34a728ce11a2223b485d831529ea236a688c3cb07ea11cc07d8d1109ca40e2670c3cb07ea11cc07d8d1109ca1bfc17c8011003e03dc29d8ce10d2a42ee24088f699c333846888fc520ab10d409b4ce187960fd423980fb1a22139437f82f919c240e637f82f90a761a527e2c3f50b4a165c348868d0e02193a688c3c9079610e437f82f907ea0f3429d94e508e603ec7e28ce11a221a527e2c3f5079a0f2c23994e5079210e41fc86ff05f2008c00c8011003e04340578fc51aae57d2815c3f5079638627c6c9310c6a2662715c0cd04fa3d7242bc37720a91bfe1fa87148c2f06ec83843f590ae0be41fa86170aea38ac2bf461790ae4a5417c43f590ae0be42c183f50dfe15d430b85051331247648e86351201219641e801f002203c443285a50b2e212432786b381ba1aca42bc53b10ae155c329912290af215c2ab8653079614ec23d88eb28a23dcc41784e50eba1f1c0fa81f301f605eca2291f9131d215e42b86531f1a14ec7b984e51c0613cc4374f8d90ae155c32983cb079a5144417875d03ea03ec23885652056355e2728e03111d215e2ab83f50ca60f2c00c83cd003e120c29d86630df620bc3e3811308e215948fc88569a93120cb284d1987920f3c0b490ba9363139471c49a3819e04ca4c1c44f089a3b424a0c8031f6d215682d88039a3226c4319894088db2404289891c8893034433c8d4888533e54a5b8fb687eb167c2d2866910060f2c1e6846d2072158c23882b3021a452c1fa850b09fe185c47e89a32a4a22821fac4290032004422483f510c211fc4c18f8d016a355c0df86c087eb16942cb864710aa0fd423e860120a1215621480190022260c245885d019a355c7c64449932a21542428448930711fc4c1514b8b2e167c2828612a0ab03341495039900613943299038a08302b409a503985f240ae29d8f729f1b0f2c1e4902b20820ffc82a451b8292033c0ee446d8b3e40e42b285a908da1adc7f2446d8b4a167c81c85631f1a19a4236851b026a1c3c86bc403249242ca28dd0391006146c7c6909f08da004400f90c181ee04ca84fc5a50b2e0e949e094690c9612c43794f8da072158c7c650398daa167c2d2866907960f34238810d0852427c2a48f8da0720be2254c3cd07920f3c25184a91f19411e1c6827f03c13e06066837706ca0a4a707c3cb0792383a401c58305f2194c29d8f81100640e680c901d8ca614ec91f50198902120c4304f818b060be403389951c8b120491f4e398a9e55a270ac3970765383e21c8de18b3e165c1e583c9086e02c430a4dad87960f2421d4da9870a37826a6ce4507960f24692cf951c723e924aec8a1077e21a2458c8b1077e25724d6c4812799260e1e583c91306))) (q (ReplayFast.packedGroup 6 0x174e03980cd0dfe35a46ef827d0ba6374c2998529189a04a4a0a89f08dff370c713841300e630f42e9c5210a5e485425f45a984fe32022cbcd5f0aa6093430d86851a89154e6af86d906ee0db437f85530bd611ac34288468aa717ac290852f0eb6154c3ad80cd0db20ddc1b2836d0daa095c2cb82b70526174c6328e351c3e392c2d4841d0cf624b43d28bca8ba7033442087151ae2366462c85d31c6121060668f5d1b2a386c13e82a70cde210238ac0cd0cea1c546228c4118c20a9c13e8841975e247c3d24715819a107409487151b4235e441dc2a70bc6016498495468e2b20ec6f785c7089a1c5241dc0cd125a252413e82a71ac51e963068dee8eb716346ad4715819a374c6c68ddf189a35a46f185d384fa174a37fcd5f0bfe163c12b8d3d0db214cc294846f24fe179c2e386691a3e0a7438f8d2e8bff163c30d45a9819a35f413e8e4a8b2f170c34386468b0f0a9c5d7457582320f322a9d1ef237a12da254c3830a7e161c0f04479892613e425b446180924f9a1fac011052e0a4c0619102879f0dbc1b08318879b09ec63143cb8daa1c221e4c01101ce493a18ac31514c60cfc530431586820d0c5c3417d802217fc054414592b2000c8a7406780ce0514775844d1dcd05162288455203d019e8248ef9089e40ba00fc357075900460be801f028a004447584fd00cd0be61bf9208803f051437f82f9003e00440be88eb11da13c4819959311c634d447e417d91b6249a0a2c3f5079611cc07d8927028a1bfc17c817d045313a4a4e414587ea05141e694e500220c54488414590ca05120bec6ff05f214fc00883c9079e37f445341458dfe0be400887e91c1d008e1c19396803f008c008801f015a0f2c1e484a8803f0fd400f871505f1007e00f897b00ce051445b853f0fd1008e011814599fe00442cb85a903d2451c68c4023828a008c17c41458022007c2c1850b0aea25ea011c01f10a6239c00f88b70aae14fc241856f0fc6209484183f507960f346f680fb08f21594a05897c802305f4008962f004613cc4344023ac5e139471c962f09ca008c0ba9148804758bc2b385970b521ad40a28f070aa608a40118881077f0dfc1d693a10f41008e41d962e80330d3c7c140118a7e006400f81d900221e943f2874b290e008c1df888508c241bc43c8144877f159c00f909d108224ac4b080f92ca61c3a011c1d9003e00441df895d10822632008c4e5002213cc4ae4011804600447ce875b0d6205e241dc01f09e622123d2c53f07ea0f2c1e687a48033007c00c8853107613cc420c34308c314fc654846122751e962b6855308dd16961bf833d0759167e34a82a91ee5064620983fb1cf905f637f82f88033006400f86ff05f205f44bd888b09e60d0cac989990a7632a43f587a9075a44ec1c088bd278224c20bec0190dfe019c28683f507960f34a5a40198dfe006417c853b015e0fd41e688b101f653946ab869511a900661e583c900323e8c7d88e8b005e0fd47ef83f9022a342a00cc0190dfe05f40a2801f05f202cc387417d803e0f2c1e48f7f1f221c3c21d8f830d0e11347c44145828a007c1a1834112c1051600f8885067e220200cc01f06a600641fc811507ea0f2c1e48fdf1f463ec40be8e8a80334fcc6da801f004600640a2819109fe1c3a0a2c145049a36b20a2c3cb1cde36b41fc811507ea0f2c1e48253028a3db473b8f6f1eee05f60178d0a828b0fd41e5814502fa39f49598e8482fb0fd41e5802d2a8e1ca43f691e923963eb20a2c3f507963d8c9598f5a803f219437f82f926b605f400f81450dfe0be41fa83cb079a462c23784730aca03ec683859f11ee23344cf8ded0a7e420c3f191f88b3f1bfc24082f883ef53046f6401f8dfe0be40fb853b028a4064420817d0032007c2cf8c7b0225167e37f82f903ee14ec0a2901910c205f41fa918d2a4621321f6c7e30ae107de43286ff05f207dc1f68cbf111e13cc445948b10dd0fb637f949d05f107de1f6817d072a0fd42cf81f70b3e006487d43ed87ea05f442d87a50b3e16942d485972a6a0fd41e583cd07da1ada42dc3a721891e9637f82f907ea16942cf85970b521e941d395350a763dec7ee8f0f055e0484a3388de8f4b05140be839507ea0ecc862834b120a0b2448c457ba0ce0a9c7fd41458f4a516c0a2859f0b4a15ec2d485972a6a006487d889b02fa19ac13983ab07ea0f2c42d8f031dfa1db4785457b82fa0fd42cf8019074e43148f8817d0f4a0e5485841f7874e099c8589180828b05f41fa83cb028a462c68341458dfe0be42ab83cb11b605144539403105e1d740f8911702f6230c2b29646828b236c49386ff05f21e9444d83f50aae07dc43288fd07221be4414881912a21b8c2bd862d015602b40a2868c91b703ec458c3f5079611ca42dc3f52a5a22c20fbc7a511b63fcc05e81f70a12216a46dc7a502fa0e542cb8011003e02f41dc937b068e0da4115829128b603c2468c0eb052122862ab8e5e8f4b1bfc44d82f9114214eca4e87a5136122b6279949c9143155c4ae84f311a215b43f186ff280a0be244dd5c302f921e60a48fc08da70d0436948658dfe14ec17c485581aa3b5a41ec1d12a41200e35293248dd31ae47f246b3821a0ae2254c50908710c561e583c90c2202c421d422989e60be20fbc3f50b3e165c348937b0c3105f637f82f903ee) (q (ReplayFast.packedGroup 6 0x1b5c1b283732c6608f611e8def0b5a17b429a82590c3514d630385fe847b168411e43cb9a96357c04883ca898b0cdc84243cb86da0d941d983cb0daa1c2c2c791af24ed0bce06684c51aca36041798ce4898b340c17882f719d90de62e1837888df17b412794be86f31a1c324421180b2551a080cce90ed5024629a82110086497429a821100861314048824b18e202e40df85d281230de42a985351082165c1bb836d01220a7415b82b50ca603ec23585870dfe09f471e8dff1b4216dc33e81008123154c29a8211108213141bc85970db211bc2d88d450122194c2f885b70cd219ac3be827d19a257846d0477d8b6e2cb4a28882f0eba37b4af08d2e8b631b542358cfd0d1a16a47198bcb0c5e2f32237c379098a14d410885970a6614a423784710ca603ec67e85a90b0f524459644c5908e08421bcc2110a6614a48978d5f0aa614d410888410086165c06685330a52161c3be824b06f221743d284c5102a38f42dd85b0902b357c2a985350b2e084442085870efa092c1bc8043019a21743d284c50a6614a42db85b188e2045425681bf008603341b28373025a16a41ed8591095e0c842d887650f0204342d486d90cd219ac16c83ab069d16c697a820f194e0bdc63b44c586ee0db436a868d056e1c241d588151a8a16c409684c4902b385c71e8dfb1c8209f433d876c8f4b36746c884051b290de62c383788efb010c05c81bf06f1174e290852f24f5161e02185970dae14a4297858725ca02e40df8d4b0efa1e942e98d4524c6201426e47a59b2a106c6cc477d8a5214bc92284dd19c5161e420859706ee0db412587a51c2e38f46ce827d0cf60244235868d1c820adc2c340919c2e38f433d85bb04fa367466682a500be048416a877f0efa442439a809122691e9612587a51b2a106c40a47a59082092c2cb86d906ee0db42e982b51a8a17c4334866b0f4a21341528852909b004436c86d7123e16b42e8884d10a7331420d8cc90b1a336a426d2250ee21e0416a81211bed1e9613e8d508ba70ddc1b6846b0d1a0adc67e84c50b6319f433c8e1a898b16a45d782a71c96387c2288ca2842314d42cb85531abe033426285b10ba61e947ae8fed1aea35e46208d6d0252016c108802725011e9606687a519e22dcc12e884d0fe21fbc88491370fbe0004016923118a121364268e1b1be619e42ee8a16909b0b5c6e18e0a8f4b385c71e8c5d1bf604a42dd875b880e30c22e9c5970db21b542e686490d0638622d8c597019a1b6436a85b10b9a492c324866b0d06174c7ae8c411ada32046218d7c8ba709ec64d8c951866324409493308b63033437f8715025216c46bc8e3d1bfe19f499845b18e2a16a402480cd04fa19ec6ba8d6d00b64a02262c5350aa6357c06685d3098a1c542d88d7504fa38f238ac0cd188209f463045b19abe154c29a85d3098a354437f841f0cfa03342d8827d0e2a09746b18b992bc21a342358cb68e2b03346e18d848dff38ac70d44c587ba033426287151eba315401686ff0fbd1c5626285d30b2e30f433e841f02522f2c50491570d19131626285d3019a35d470b8e3d18ba19ec2dd8129005a44d43b287690f021cbc16c82d507560044024859706ca0f6c2cc8715199a01d40618cbd01ed1c560668d75005a04a402a82a50116367420e8ce31c5e13e435f44c58ba6131470b8e3d08a2326a262c5d30b52165c0668715098a31842288c32898b19f420f8129098916a6066875b0b5235e23adc27d04f6327a262c4c5220e282238ac3dd019a3d7462a8c9526721bfe3b087ed0e2a016472945d38b2e1b6436a85cd0c9d165e066837706ca0a4492588568a6b154c6a585971abe03343ad8f5d1ba617042e98e1f0a6a174c70f86ff19d21b6436a8dbb1c46172c32746ff8ce603347ae8dd300760ddc1b2827305221f7c3b291090f021fc49118ce91a2a106462a803d00de06fc37f80b51b2a045415382d48ba7374c36a86830ba631543d282730c991e9634180cd1eba00ec36a87df0ec20a043f6829d13f61c522e9c7a50db21b542e985990c8d1e96066837706ca1b545ee475b8b2e357c066837706ca1b5433e8d3708221d6c3d2868313262f742e9c84706ee0db42e9884d1a020ad42fc824b23e12136008803d06e614bc09680c3254a02d2423c06f1bb51e966aa8c6b10811d6e0088d5f0aa6165c69b84110db214cc36b85290eb61e944238c650d0628948a98c690566459c2384847819a31042da85348f4b165c69b87a51083033469547a58252357c2a9875b082219f436c87a5145a21048a982b302692106299852908ea03ec4938b5c8f4b10442da86831aaa14d629a92228eb7033412e8d2f082216d433e80cd06ee0db45cc8683056e2dfc1538d7d18ca00ec1f246ff802200f41b9852f040a092c638806d243a4b940a393f88ba71b5414045979a6e154c2cb86ff0ba6177c22687159c4e370c6ca46ff8aa633522e9c0cd06ee0d9414985d3082233a468a84191eba38ac62a803b0fbe01bc0df87610fda115464a91bf007a331405c8d2d049636522e9c0cd0ba611347ae45d38cf216e401d827d298d165e0668e1b1af238f433e85c10822165c2ef8fd91b8636822cbd2650a6b14d43f845538022357c06686d906ee1b5c1b28553040a17b412685ad0c3624bc8de85c70526165c62f85d31aa20334695827d16e5) (ReplayFast.packedGroup 6 0x1ad44c9c8ed1e5523ae1d895ff123618d447f48cd819e208439281e086f3034485788cd072e0e4c2cc85ab0406264c1bc88a9120e246c47f86b50d4a26621bcc3970726166400780210b560de41d89175132a1ad44d843798b4e081400782070b56080c00e95b3017a23acab9837901de04b47c48f611eea3f5c15a8f0905e20a944a14995872e0e4c0078021076245d44ca8975124a343c101961111bd266672d8f64932b16642d586b5040639d24c9c39707260eac2cc8205001e00842d582031326249447f88ab04b2097427691750d6a265443a4993872e0e4c1d58599040a003c01085ab0406264c12c825d09da0ec48ba86b51362267c4cc884f132a20da4d8c2031cea22ca4cfc3ab1a1e22744ca89749333033c09b49958b4e166410282031cd6053c78f8f2700b21924340866b1f8e3ca24c9c397072622a4483891b0a8a34743a988230d4a48f2466c0d1119a42ba276c205040613b2466c993119923ae2d38994919b0e5c1c9800f003a045407788cd11d5265605e83791329264e1cb800f003a045407783932c22264cad989958b56080c7688f891ec2237cab9892505e23f5a4c9c3970726003c0108203069645d47688f2711be23b24c7c6a5119d26360078017003a074c07780a892fb081c1048395163658ec1bd497b92e61a944d7496192da1a944d4495d90c61a944274959872a003c1038203003a53da048c0911a452546198892c9293191c58d494185960b4449d493d919e18c44554931815657fa496d2c5266924ae06c88aa92430e24adc491d923a0ccc1988882923b21fc19b895e92330a9c37e491183a61b541d290ae921f3b0c1788ec6920b3bf40908f70920325d4318897291fb2494352893e91ef21fc352889c91db249443a814f115523ae483891b0b3216ac35a86a51da5239e48386a51235045e08b8e8a91c72264318889c91bf09fc13d8f6091b722744ba833d1311235630895b2919b23fc06a88a891870b74ad848bd814a086412c48b78d624ba2458ca35141a18bc50748a782be28aa44dc013001203c244bc189066a4242447cd7303e5222e2a180d704e12216a22847302f6194c710488187a24d2243cc53f195121be2ac911a90d30fa45b6486584ce0394087944e90c30e0c44b4857a10641b2406c49323610a2e352833f10190a1e143828b06f5026e053809b0049004606180450021214e358952f264d21362f790e30c420ef2423c05f2395174e2e986210d4e193a420c05519252056912916126c517c631085f10a4100a602a80291871047e7de8f0f023e3a22407c40726c1004600890888fef00448ed47cb802235ba3d7c01123bd1e96008930c8efb0044937476b80224d02332c0110cc91c5600893be8dff00446e646f1802248aa360c01122f117fe0088cbc8bef004448745d3802228922d8c011281d0576008815c8b5b0044a5045a98022527a2cbc01121e1163e00893f88b1b00446d74553802245da294c0110de10ef600883bc8a4300442d64025802200921dac39307691146383812a86cb010c21383da85e7047c8a741cd8082393a080c7af268502467008417197501966af8091039a0bcc03281010b1a0d942568e27082237aa1b2c1010b1a3622080c3650bfa0404256836d07661afc6c491af0d75019603281cd0bfa0244066825b012216c21b9c53d19150aee00885f680cb14842e985210b2e357c04881cd05e60aec2288373019a34f46958d551a8634242db80651b150dce294806d0b2e357c04881cd05e60aec299847119fa0044066837706ca357c36c859722a61a0c14986d722c6148404881cd05e60aec2d4837318f9114600882bb019a1b641bb85330dae0d942948d050b1e458c8a98683052611c437f85a919560dce06683731eba37cc70d93390bba44344074373819a0d941b9844f08a2154c6de8d79063639341788bb28b1f341415d85ff0b1e395c33986c10fe2210488486ff265632248938c7725ba12bc64646ff807a4bda2ffc58f1aaa19cc36085ff1a791b060668a171b0917fe3f7913723ea32ca290cd5f0122073429082f28b2f357c04881cd05e60aec2cb8cf10b2e174e0e685fd0122033413085b19abe0bcc1b2836d07661afc5c7850714ca0d0c69945979abe024417981cd0d8219ac15d80cd06ca0db41b9806d0a420ecc35f8597241a0c6428386d7017608dc35c92291b8d165e2b3829d019a045469e8d2b1a860f343e58c7d025a32ca290c2bb1a7a10146a142bb8b2e01ec1b690df21d217f42e982050fee16c42e680cd06ee148429782610576043490684be8ba708143fb85cb0b2e16c634686c08b2f43a433186c08b1f176c72b45878242040a2a9c5d10b96377a179c1cd01220bca29ac6d70a421b5429786b50ba212e21e5d1a109710bce6a386c91a6508f611e86350c5e2ee211ecbbb0c66302a0e6cd4b0122357c06686d906ee1b5c1b286d5079614d4ab9823d0d821a1c1498553039a161c17984af0b1e3d746dc82f11c45163e2c78597082636cc1788de68b2f1b545cd8b730d4a09f4726458f819a35a42268d788b0f03341bb836505262e245b786ff0826101c2c3827d1ad247bc6b645879bbe47bc6ff4553802257fcaea41cd819a31246208715039a31a211ecd5f012214bc36a86d70a6a55cc29091310022033436c86d7047914d600880cd0db2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e5a438c339119e0e14438817b114623ac287888e91d7233c1c2833910e205ec45188eb118a06c44678385272e1e8c843881924e523ae2ac888e90e3233c47b88c50a7a23ac47e86a302de13f42cc8871097a0d940e148fd870a465c9e948f78ac216842d586b9238d23ae467838511d622ca476c53d134d23ae19f893891d3467c2a3937e91cf09ec6c748e3a12a0eb2470cded2a96514243ac87518fe235a449c86718fe228a438c5a10b561ae426f48458ab214fc1d682710f42033c84181f501f604c23c2c53d0ad91bee1bf838112490d6e392835a8d9b081410393e08af714fca4e43b18aa2444217ec2fd12822114166885e85fb21444c382cf125109fe0c3891f128e0b344aa4187830e24a4163893a830f0afc1618986815316ac05485a10d72061c1d38205002e008413f8345068e063c469855f120621c40bf8f4b054a0a9ca1a427f840602a41ae818704120c6418d83a704fe240c47f82c3122e50940a486a3123605d494d88a884ff080c054835d030e082418c831b0d460ec42fe827f02ea05bc17e86110af623e443588a311d20cec27a94368af7157c37c88291056206439086cd0676227443a8867071e423a17ec0a9030e1664aff83b1074e169c2d08017003a19a430980af05f909feaff8187076202a41ae820904060c6c1d385a70b42166400b801d284a19a4309827f05fb10b40898472830f061c05482fd074e240c46988ff120e07442af838f13310bf60c386db112602a41d385a10b3216ac35c86b505fa250c19a9013075e41a217ec5990b56061c36d82fd0d6a224c05485ab0b421ae410290690af60ebc34295b285fb061c36d889301520e9c2d385a10b3216ac33486b90d6a169c2cc86db0c920bf448f89550c623f6217ec2050af5061e44980a9074e061c46b88f911c2237413282dd070e234c276886b06661bec3c282fd0292053ca3488a28df720943c687950652145c48c44ed869616842cc820504061bea0c3c89301520e9c0c384ed123e238c4ad44ed830e13b447582c111ce2492475c1d1109e21148b68836830f07442af84ed11d60eac476884f108a0cd416e942f10521e3ca1686fd06560ca40c38fc691db23ac47682c9058224eca9388fe91db0b0449f48eb81520e9c4ad83a70b421664102820312060d2c37dd425299d13b644980a9074e1bec48f895b11c613b448148e3874e250c16e887d02fe0ccc95b83a706660b741c3878705fa05240a79469115d1bee37d88e30042005c0c785ab0b421ae4475887f02fe3d12475c1d105ba50bc473d50f10e9238e27688e30df513b605584ec91c7241c0e888e28df708142af88290eae07d437d86532a59238e16e942f11fd22e60bf8f4691271a8c054835d0b42166410282031126065445c892511ae24dca01882b11fe15343c886ef27da1c041d794cf10e922e644985ab0152168435c86a306ba50841d386a3032a22e438083af0aae080c47383351b8a238a473c943058625ca471c387066a1e7413a8fea917323bc4a786d312d9224e05483a70b4e166447e88b90c92224c45c862d0b56168435c838f11c6157c37c882910321b8c29e89610e0a3f9245cc3a71171238e35288e0919b13c4a4e48b98b56168435c88930c6a3f62449c97511f2256c369c38703a20ee62af899886f314f42ab9385219502a61bc80a887630d14ad943798b56168435c8d5a84ff16842cc8615262a0d1405795fe815309fc488800f003a005c103820907320dec07b80a884ff16642d58379077209fc45c88cd07260e5c1d888e70d6a224c36988eb0c5a1a4c4718f3d1202053c49e88ca8da7224c31688f70da618c44bd869311d716842cc82570c3247b421a84bc91cf0ee413f88cd072e0e4c1d888b906f20d2c47385990b561ad431685a1001e080c00e88eb01de02b430c8693123618c448b48cd91720de4103820906f6080c13e8d28917309fc10380170042082445c8347072621d41bd88d7031e255a45cc27f07721664102800f040e005c2d5820911720dec054898d0d6a04b415a94bb11fa369c1528cd6917316642d583970d6a23f444988ff0696264a449c00f004206e40bc427f86f20ecc13f893f112618bc49d48938726249449f8397115646ec49b90ab280a205a13fc27f07651b4e1018975132a233a13fc3b906f216642d5820306fa0e4c1cb80bd11da09fc45489070a8a1ad447390ab119a23aa13fc6310b5656ccab9827f0b4216640078203003a25ec30988eb015e03ba13fc5ab2b6655cc2fe8205001e081c101801d0c2246ec34282b704fe22cc46288b9131e13c429e88eb25b603bc40e80ab0e421b4c433427f8a8a224c4b6896509e2155c13f856d21ba311a449c00f04060074449893101de23ac4ae80d5121d224e007802102f2267c4b088930682053c798499f840626542ab81cf10fa2666132879c91db25d4467891b2b6623b430891bb132e26a42788557292e331c43180ab113923b631989ae91d709fc13e8edc87730de447583b9017a0e5c1c988ed11ce26624cac14f132926662cc85ab04061ad447f827d1fdd23b62cc800f004216ac10184ed22ea1ad447688fd04fa3da2476c2031fde23b479e499584fa3c721dcc8eb077123b613e88ec91d70de4103820911d60dec47583b30406074c2cc800f004216ac694827d11fe41f4276917511fa) (q (ReplayFast.packedGroup 6 0xbf2010c187040621f40ec802105fb0e8c8c782fc804321f40ec8187001e081c101801d00420d74a7b402190fa07640c383ab040a081c10182b70cc622e42a280210c5a35dc4108725188e033c148839b123235ac47588988043081c0ec83ab117e003c0108203052a41e406781791232311c3a9882324b61a8c3868e7491a31a0c6af487d830e0abc45583a1163618b4468887d070a31fc44e48d190d623e474c8541246a1e8a157c2030746463c1574187840e08241018871030e22ac454c6d50746463c58d862d01a21b36043837a830f08141c1833910ce081c10181870706080c49688f88d7b02a410282030d7a22a436684ed11a20cbc498891b11a623dc47e909711c123461c18203040e21c41d687a3258a24e448d88f901562112454c203040e21c410288a9114624c41a4832f11660dfc43346cd8672169c2cc8207040620dc067829505220e8c32341878746061c14846bd840643d436682fd0d7a0e0c45c88d1065e24b2468c5a10b32081410188d105a2533c42148d18b4216641028203299e245a465c38312a122e643182d1135d1b3610182072ad60a441ae86cc90fb081443348758a82067a438c3a111a102a605488fe90cf21c41d640a990ce02a443e46fb996a37b2054c875015224a41a486fb272e1e84412879f11ad21f62d085ab0d723e3a433c0a9067224a213fc2051efa080c7b48115025a3efc745827f1faa1a047ed85bb22b6538a13fc02d0b6e09fc1f2483f840a0a9c7be46e98b4e16644a4427f883e3efa0fbd52d12c9061e0678836810f021c1ae86e9055e169c2d08205040e0824101827f053a061c41f866927820a44a9680cf03ee22e4163832f119624c43148543113224844b941f7930e23942af81f684ff1ba4157820504fe23944a38909021a0ae43298e2102fe3d0c441427f810e0d7437482af0b4e166413f855128d24f0432586f328f61c3a13fc0870dd20abc103820910ce0cbc46f827f107e22bc49886290a8621f4490894291bf0cbc043835d0dd20abc104820311be2c6c373831b2aaa24c448e48df821a003c00e90c090cf0d7437482af0b4e166410282070406219c1c183ad0f42420c4128837019e0a44325827f11be238446b4867840a22a445788a3021a0ae432994511c4220c40bf87a910ce0eb4498834906fe22ca45cc2c7106e232a41fc909122e0b1c48148378a8609c2043c2af0dd220dc41f808701f20d3a043c2af0532066c2d08599040a080c7be8f69106e02ac12e8e8b0c260164016808707f2486c3948fdf251e455c7d848378b42166448b86151faa19f47df46e98daa20dc3748703055e0e9c1d780a9278220fc48b89031152244c32a853f1c8920fe2d085992b6657fc0578612906f25f405446e98dd24ea42d385a10cd23f7c32a801700422374481937b031e22e443e46e9802e008447a891726f622640c788b8855f0bf414c883f074a31fc0f4883685331ba4157891105320e9448a875712fe23942ac871903d2220a48ac7c305320e942a88115003a24548ac8b1b0dd20abc488897f0a76261c2468299219a033c316845d0a2a31d4669475986620b743ac4911923e1ba416889111349247e10282c505a224444aa848311ea14ec61a954b247d24461658299074a24440f48874922b0a641d28551022a00748ac89118c862c6a14cc11505fa0abc3748203053213b44888115001e0074077892b09063b2a488c97f059624da276c3a3231d0a6608a956b05320abc27682c12c32251a276c91f058a24a214cc20704060e8c3218298855f045400e82af09da256405444ed8e020e642a8891522b10abe1578911074e258446e890309da31fc4ae4961855e244408a83a72b96169c2d08669040a25a416488f4855f0abc36a80a911df0e9c4be42af8dd2169c2d085990b560abc4a788ef295e47da157c6e9022a169c2d08669055e25842d385a10cd20454ae5820512d303f44b2cefd054e3c2a4b0c8dd115e255429f848d28cd25061688940927f02cc0af493d87123082374c115003a152449e83a50dd24eb466046e98dd224fc168889918fe23d24aec89910fa52bc435495789fe44a249fd07312791ba649e83a503d21ba4381893e92830b244a3493f910631fc47246e98b4216ac374492b81ae24aa43fc343067e21fa17ec00f003a03c417e493d822a24f4a0982fd840e080c49f82fd07460a4249fc20704060e6414880a8927b0454ab542af802e0074089820511ba23d441f88ef091a3c147b882af1f711b961c186e4927719547104939917e26a248cc91912bd24ce1a388e2924b0824101839b0631246645f896d1156243e0118907a80a1e8245fd1af117d240610382091aa635541bd48fda58a1d5a47bc90711fe12461cd849091d70b4441b44918412080c18d84910631238e10482031be122fe45583830412080c19c913b0f421e8c412874b1032502c4d088e32646311c85586a3029225a4190839b01ba24ca455c8cf0d7a219c1c28343075a1e8465688a290e31e84841882511c11af635e85a10b561ae235ec6bd10e20ce4467819b0412080c7f588bf05ce13f40b7900b06323ccc1cd800511561cfc3ec88eb04fa367a475c4930986166400788c509ee151c1fc83db09711af619c88710b4216ac35e8f8e917f16642d586b51166263c8094871919e0e1443888bf29e6) (ReplayFast.packedGroup 6 0xb42db87290ec21fbc0459135059e180a019c03318ce3f4a3dad2911b0d00ce92f8f0f00d200cc76a803d251e04b43b08a9b1f4210cc92592bf1fb2095c2dd8d3b04fa3e3c01b820f1e5a0bc438ac4b51fc100ce9598fdd089e3e8421992d70066179c69d931f1fb23f84340931486471ed4191806b016e02d412b81af0e2a3e3a191c83304ae0c8c7e4883b89be0f545ca483399ba3d123dac06f0f69204e9598faf0d9a3a2403786750bc6045409081271e1e3b5401e86e91f424aec7e9842d0f6b4b0405a82571f1e1ed43fbc3251e891ed60d78715a5be3cb2374c06f041608bc48584271fa602dc05a85b71026096c0d980631e891b36094883a89a7458432b44cf8ce6176c1028129083e342c26786031f5e015c3fa8f450e5e00440478f2d0336069c0c984d31f911b06123828d1ef646fc4238f0e8d7b1b247c74677885e182e2268fa08b4f0e9497e459983aa163c1b144918292078a23cc33f002d0a1e652860a819b0334143437789fa22da186c54d10a50bf634090c885d700fc88a42e98a8e11e2157c4050f690a662e094b0810f0da404341cd8b920732147c3352b0d09fe2b295bc8413159438a420782d64a220fcc6ff0fed061e2e18f1a829b170c62940d3819a0c32054c349265d021e1bb86c08043124c27d8868803b13c417c401792e215b2007c0a9040e0824010800f072a2c6c31680d1002e190c04382a2802f0e5458d820704060a4400b80eb01a6169c2cc86470c5a00744ad8943071615043718817104a1e7c46e401d840a572c00e868303ed034e67f8016803b3df41528f10802f081c10183950522033c58d862d002e00744ad8d0f115d00761ca8b1b0c5a081c1018291019e00746878933112500761038203072a0a4406788cf0a8600740ee8149124a0d1448d4017802e256c46789750712081c10183950522033c2a181e1003b1d243a59083104a1f941ca86e9003a26a4382883f0ded00768fc89a111f215642b7856d03ea07cc23d84e501f605ecaa98996802f081c10183950522033c58d862d0b3208142d58d0f115e22cc1c586e90a821b8c40b9083131e1ad400b88c5114615640fa82a51ef1005e3828fe2801f008405482070406003c58d829520f20df41d183a1019e246400e8989002e22d200ec919019e22ac00e82c501a620dc197814d123624c446d414d839e033c1028203188e1d243a9882324b60bac1788795053e3d52069c8ab10c6151419f8270803b22ac4ad80178a8a5644623400f804202a400e814d06ba003c0438298801f081c1018291019e18b4102800f002e190c0c380d312b60e142a086e31046240c3d483ad065e0964ad98611067e02d4471894281a70814007801704060b144318843070a150437180d310461ea41d6832f04b202d419f88e3109d061e103820310e222ac41b8d0f065e246c498887e829b18b406882070412080c1518299029a21c445588bf0a86061c4ad894f1a1e033c148839b11da24620c3c209040e18b406882a3040621c44558383030e09fc48d839b051e2464adc9477113905363168209040e03441518299029a0b140c38863074209fa0a6c209040e0344151814d03f20dec1d088ae85330a6415789551282212a157c2c5058e217a151c6d52bb50a66101820710e21ba4455839b12320a6416388cb135d0a66101820710e222ac465895a84ff190c4558383039e18b410282031aee0cb440b8821065e1c94248932312320ba41778795053e0a8c7f486831fcd07e64ad884b01ae343a0a6c06501a6256c1c285410dc6240c41186110f5257dcad940d3858a218c42183850a82184437195b310460cbc702401d8c5a008405485a70b32034c067814d1312343c45a864701d600720c3c62d01a242bc1028d2f1abe0a9c3418900803b005c4288947003a044c1028905054a0a9c78886831e150536147862d01a2081c10486d50c861b32069c0a9040e080c14880a9074222d431683a31312343c010839b12be35dc4108725264615146b5888301a60bf42d385990c8e053401889470b561ad435288510cd620cc10281f90406242416c80ab04ba1dfc343871704623ff2010c0a90042061c13f82af040a003c103820305322c6c14a835d074245f415a429990a20a644c48205040e080c316854105fa0a44ab58677102e420c41288e111c919de10482030dc61b741c586a32336257a17ec299131215041be83a10dc656d445a427f8152081442d88ef1f021b541ca88d10dd1061e01080a9040a081c1018187055e216c477839508061b547c082910dd21a0c13f42af8406081c43888b511ca0bf4157898885fb081c104820311510abe1028203258a20a43ab88e0830f008405482070406061c0ec82fd055e262444186770ea6208c6bb862d20f2398c4af46778a8a081c1018c471ad6033c851895e855f0814007820704060e54201917d0521061e05482af015208140c3885b11de3e042d385990cc6191a0c3c0210152169c2cc82051106214445a83a11636191c0c389090cee095c9288683057203ec49388e48cef0814101825d0c221a1c4bc808508fe3aca0c3c00f002e19dc48488d50169008605482050d7a061c010887d055e22ac1d08b1b0c5a21fc43a8817210620941a188e110d521fe1a1889c90fb00840c3800f040e080c00e81d910fe0e6ca7b42fd8406))) (q (ReplayFast.packedGroup 6 0xa47e98f2d006e047442081a90e561cbc7ec91090fea17343ef821304e63f842e9805f9fba176c3398a1680a700047b3800f1ef600a47e98f2d006e014c14e82a91fba05147ec86791a7644243f8805f1d1204740d4405f80523f4c8af8f8f043e3ebc40d805e843f177450b8409054d06a60148fd300023d9c79680371a761da43978679001e3dec420821f266210847a28faf14523f220a2c0011ece003c7bd80291fa63cb401b805305523f742f9829d0b9a0f6c00490fa80a7014c744811d028a3f649258ed50aea069e33e8fbc828b19e406fcd3b04fa316a029c04301be014c76a40df8aea19e492e8fd880a7010c0078f7b24963f6433c8d3b04fa1d943c082d5022a47fc90e85d1064500060148fd31e5a014c000803100563b5474480df048e01b486f92af23e23ebc7ec85f31fba1964885880107f2381a029c0291fa6014c7448145048e01b486f91f11f5e17cc0308fdd22160fe491891dd0f763b543fe92af0cb23f620a2c0531d1200a47e980df9ef648943ba87bd100e3ebc1578fbc80a7175402780291fa63cb408e8053034a06747c78f4501be3dec91287750e5e55041fc83da81bf09149948077047647c47d7829d0bb210340a24053902a3dec88580531f5e437c211824501131af47e44053a2160fe49b18729226e015491840299e5a014c78780891f5e00a47bd800f084a3d9a014c90b1d1204740158055263a10940248f671daa09ec060802902060a7468d824d1f1e06a46b0876326c500a6060802b0e6e1ce439991090e5a037c106814f005102267de80531e1e01842e38f2d02420bbc2f38089034e08fc7bd800f0dbe3d9a11fc5c70565069e79680531e1e0184090808905de179c74481350056101c8f48f7b034e0f8c7c781a91c6e08fc4e0872b0b0a070488482f287c7093498741a780a604d47448f2d083a3f22044c3dd07f210cc2178e891f9200ac8f481a71ef602243958729221244dc1f183e10b0a0f54179c077223a13047c792f11ecd0bbe029929e8567093c980423f880e0bca029cf2d056601c4034807500e63d147448faf1ef6003c7b3802b027606740298009047e3f241928f8f04a64c3cacd85e705ce3f740a9877323950ace1598f6705de31b47e442ef85663d9c21282ef1f5d1096027931c85df0acc7b38ce71d1213047bd8f2d034e00ac02c840b23b10ace7de8f2d001e3dec21682b31f92480474481290fba09347c781a9095a3cb47c782ef1d12082c7f0831f1b5626f402d81c123723eba159cf2d001e3dec21682b3083a3a241278043016d1076272807f025210740d389f9138209340e542b389ca3cb4216803707f210cc2128e891f5e04a40d3805b101e342c642872b1fba3f64884915505661a0412685731f1e26ec4e382c31ac110b62f68205006e171c08a842d1f92127c1fc8433084a3a247d781a700b6342c6428dab1fba3f647f086210d0214a4323449f885a3f2424f8e89049e043462f449f822a00dc03f841d034e04dc047924b0e563f648848d3a885b045421792011d1204dc024924b263a3f647d785bb04fa1d6a20dc19d079b04ec8da41a9835206947e484af1e590c8e02f8f8e854f3f24256805f8d8a3f82019c49f08d1003e0198faf0d9a3a240078fa112163f4c7de867d00be3c3c2358fdd054e0c8c08a812d079a3b52191c00f1f421b3474480331f5e017c787846b1fba3ef44858fd30086109c037820b045e2174374841b1f91017e3668e8900663ebc0078fa112163f4c7de867d084e0a94912857502421dc476a878124960b5413e8fd8801f3ef40078f0f00663ebc1b8800f1e1e1b3474480331f5e178c33a805f089e3b5401e812d25763f4c216832280bf19d402f800f1e1e00cc7d786cd1d120fe4208840f1fa63f242f589c31e8a018c61b827304f646fc76a405f801e3c3c3668e89022a3ef40938ed5007a017c54d464b88d63eba02fc00f1e1e00cc7d787610fda017c1b8c46b1fb9017e7de86cd1d1200cc7d788132396103c0318fc92c563d12007c00f02423ef2007c6cd1d121dbc76a803d00be0a940198faf00de3ef46c18fd30bd610b4325884706e21d843b287350f02161c16a80bf0cd619ec7ec800f0b864c542f886a10049211e0198faf0d9a3a2421685eb04fa37747ec464b80663ebc3668e89085a01bc2f58fbd00be03ec7ee90ed0cea111461b827304fa3f642e1864b0d0e3f923b7c44f1f791b363b78fa1107e211c7e9876f1f4201647de81290d9a38ec7ee844d04e648447ec48478ede3e842e0802d08320f923b7c05900663ebc4238fd30bbe1dbc8e592251fba20ce2358f0e8edf00b43b787ed221220cc99c8d3b07f23b549258fd8908f00b402c80331f5e1094423884b1e1e0a94420872b0e5244243f68d3b04663f642c2924b25ea3b52425c0331f5e11ac7de86cd1fb9211e0198faf084a17ac02c88471e1e11ac7de8fdd025210748e58fc90eea12bc4e1872f1e5a087c7a24847908e3f2420e8fbc908f04740198faf084a17ac01684af13863cb47a2821f033a1cac90d91091fba47ac69d86811fb120fe2098fbc806700cc41f8e89080e3ef241fc033107e3e841fd8fbc907f339c41f4033908e00cc74448479f7a00b4421c12923d120fe7e985b7107e210c744802d07cb0f947de4843907e00ce0198fbc907f3f4c2028fbc9067) (q (ReplayFast.packedGroup 6 0x47d0844f1b063b54787828d237d00d60008fa11f7a00d42268fd8806b00a47e98033006a17747d7842b1f92176c7ee80291fa61b0c109403580523f4c0d380011f4200a47e992bd00023e8401a803b1daa3d9c12392af1fb200e67de80010c1500ce0198e8900023e840148fd319be1fc439580011f4200cc744802f00523f4c2da922310823f74787846b1f5e361c7de403380023e840148fd300663dec036805300721fc491182411fb900e60008fa1009e00cc7bd806d00a6485c79680390052162c7e9405380be013e0148fd300663dec7e4804f04961af2027cfc9009e00a47e9805310764b9435e405380663dec86f805300bf13940198f7b00523f4c0008fa1048e092c7b38f8f00be3b547de80791fba11343628fe503523f6203cc0291fa619f40008fa10bb6488c95d87f308963c3c3e68121293a123a02fc0010ede3e82029cfc900a600cc7bd824b1f1e00a43648fd280a700cc86f8f7a809f00a47e980011f4200f40208ed511ce3d9a019c0331f5e3ef40148fd300023e842da87b48067003c7b380011f42014c787804f00be00ca029c0011f4200a47e98d831f79013e0078f67009e3f640148fd300023e842358fdd24461fbc3f686c10065013e0078f670082080c0148fd30bbe00047d085b5009e180c3f887ef21c21fb422a8ed500a63ebc02f82511f1e48941928f0f1e8a04b400892f91e5a1eac7e4405f80523f4c0008fa1291e04b47de8d831e1d014e0008fa100523f4c2ef85b525aa013e01486791fa500a60148f7b00a63ef40278e8900023e84226844f1fb254dc76a404f80523dec0008fa100be3e3c0278401082e3ebc7e4800f1ece1724895404f80be3e3c0008fa100523dec03c808b1e5a02347b38253009e016408085b90111023602c85c10201022e02f8f8f00523dec98c805281134a647ec404f9fba01e402f8f8f00523dec02c804f1ece4c6479684d3245901e60148f7b00a601e47a2805f1f1e00a47bd805900023e84017931904a63cb40ce808d0e561ca487087ed2506195c7f08fdd238a4a6476a84551fb101e602f8f8f1f9200a47bd8079009e3d9c2e482530cae3f742f392990c323f6433b8fbc80f33f248dc8faf0052480c7bd405f80523dec02c80011f4200bc04480790eea1cbc3de8d9b011a3f240d08f452372017a044c001107e3e8203cc0291ef61fdc0148f7b00b200047d0802f017201fc0448faf023e022c39487351f7a3c3c0278f67237201e47e4813d1e5a04042c287e6827b080c0148f7b009604f401280bf054a161a05cc0891f5e00a47bd846b0cae3f72044c0291ef601640008fa1005e0c946898f45053a02243df8731011a022c0cd81152a9e04747874089805208ea02fd16b1f5d013e027802980023e8402f824f1d1220fc0008fa100be09247b3802901123cb40008fa100be093c744802f049a3e3c1248f67040a21043db8f0f1e8a0044019c0331f7902260008fa100be093c744824d1f1e09247b38fbd0112104c3d8407b80f61302044cfbd02523a2202fcfbd00023e842f6844d1fb224bc7f24033889e3b52014d2dd0e5500060198e8900523f4c00092011ef5000600080291fa600cc744843300be410c7a2800f1ece4c6466e405f80523f4c0198e8904aa014e0078f66806700040148fd3095e00cc7b393191f923e3c25a86c71fc100ce000804d00523f4c019931d1f5d00ce00084af1f92102c02d83dd005a00cc7a283d5034612ca019c00f1ef600040148fd3095e3f2488e8f8f00661c52027c00f1ef500ce2df802d1b2e0bc49a24029800212d47f080290d863f22014c4af000306947d780291fa63ef433e840500523f4c02f84ad1fc216cc0d28faf0bba180c0298f670baa00cc02f843100023c3c034804f1e5a1fc43f7873f011208ac05c80b724820b9c0cd812d1e8a3b5409d803102a5022601980531ece069410f8fae80bf00a47e980331f92014c7b380890776017a11dd16b1ef502260448fd2843f091c9478f7a834b00cc02988071ecd017e3618fe08067000478780291fa63cb46ac8d5b1d1200ac02f81a51f5e087c2108fc9094e00ca10fce891ef601647e98fbd0252022c39487ed1cba0dc20d2ce8900be3dec0148fd31e5a00ac20688431f79017e0148fd3034a017c7ee41a5834a3f640148fd300a63d9c0008f0f1e5a45541228f8f0c9610342ee8c4b1c6d06960298f6700023c3c0148fd3034a3f748aa82451f1e1b14109cfe5035320247f041a580523f4c02fcf2d0056014c7b385db0ce6017c39787f51f7a107c0948d0b0c063ebc2d990df1fc209147c786c9095a3f2202fc0291fa6014c7b38f2d1f7a00ac20f81291a16023c7d781a526523e3a029c0011e1e00a47e98f2d006e003c2db8f7b00a63a240d48fd90b9a017c3f8910926721f7c1098ed504e63f842e98fbd028b133c7ee405f9fa6087c7448fd3028a11ac02f41a99d12003c7bd8fd3006e19e469d91090fe2051450b85db26ae3f720a2c41f1f79014e0078f7b1fa616dc029876522121fe43f881451fb219e413e81a9043f3ebc16b8fbc83533f6403985f908d6109c1fb8fdd0c3e1a3431b86db1fca46bc38341458b6e17347de8d8706ca3eba029d3390fbe4ae476a400180523f4c0008f670b6e014c0a28e89084e3ebc7de82af239a361a0a2c05307f200047b3800f1ef6) (ReplayFast.packedGroup 6 0x62c01246f1a8060cd49c446df8a061b7a374c55306f51b7e012809b28d91b368d5818d26a11b2614882950b863d22362d18928051b062ab94948d7b0f3c9e5831e8d53085c85282950dce489a350c74b0f464d72344ce0926b91a0626082b881db03b40124323a23e0c8a33bc53b28cd18f6322863d023d199670480228b1f157c2c746598aae163a325d4c9105518de1c481e08c3f0e84aa6460b8a7a15bc86d941a8a4f1d2c29346038ab21c9c4374423a74a1d2c3f2842282cb05940769594876b085c1da45ff842e41e20bac1470049003e0ba800e8be305d451c400782ea001a2f3c1750e25178e0ba87168bbb13d42edc6010da11766316948d0d1d10a631794fc8117022c21445d7888e51e22eac65325e5174e1a28dbe895314f49f24127895204640938c348b9b069483845c18aa23b622dfd4b90e3116ee3d180228b730d0c00b45b58c56190c35786a9043607e430286888b6715bc2d5c7eb0f524d722ccd083044f1e843f18817075a08963c286c727a500e611282270071163e1c286f920ee4e5a2c0c5450e92205c8238d768a53099c28cd0ff27b5135e2b3933a895b259c66944a78a864264b2143c78e921f8c40b8c47247615ba1e2c0ab02610f0605581c682eb0f042ab8175078e0f14a538456894b0e6411f43f587ea1d3a1e0c1750a8615d40ba81cf078a0f1c478855f095906061c181890aba223a0bac1750aea0604252899a830315d40ba88f1078226ac46381810b5512962ba8175118e0f044d585a112de23c41d281e9112a461c0ba85750f3e23c21e0c1750aea23c42ba8175118e33fc4b7854127b607441e383c50b010df61d080eb03d905d629d837d078205d427284f109d222ec46084a709262db40bd818b031a22942ac8035094a147c22394a507b20092252c1d10aca0f1c1e2847101f61d7c0f8403589262db40c6856509b206bc01a93491932075c22384d7094910762e285c30b4d0f0e1f98b6c86fb0df40ba8557078613cc44f853b28b6262c1e383c519fe43d44bb8197067e23ec0e8851907590f0e83983c182ea13cc436855703a214ec20e845686fb05d41be84e909e60f04446437d8786155c29e83c7078a07a487a94731d0e0df406786a30dc2205c3cd81d10b1d13260b39151289a09ec0c6809303850f0e0ba84f30785115e41486f887870f0c26488770c6a115a264c5290ef220e21e1c5291072155c29e83c707860f1423d888907d234e43cd881728361322294c5570a7a0f1c1e2848308461f8c69f879a89931de443b445f8a9e124c2cc43c18a7a43d4a3980cf078224d20bad62f02e90efe0e991912906111c0d241ab89fa3daa0bac45f099215d44cd81750356516c19d8894835715d44cd817513020cc467f896e82eb15d4478855f02ea26040d58529135506ae2ba8175130223c42af85a1077e25ba0bac57502ea516c44a4175a30a15d4478855f029205d40d5896e8b63134400045ad89fa3f2a2d5d073112916a61d885512a5e169a2d0c175061a0ec22ccc4fb0975165e2fe86d088bf15d4463853b0aea527446343c187820f1422f458f87820f1422f88d88b17180436544d589aa00022c3c7c90ea6347222bc3c1078a150422b941a88c33a1c6bf846128e516161ed82e88aeb15d42c145818abe1e6a2bac4f9099d14a60e883c7078a150428c84c68a4301bc05a450b8f424d72277c4ff12ae16042a4870889a70f64a5244cf8d760002264c3c70786502c2ad87d488bf506c31a881f07eb1f1422f4181878613bc1fa8180898f0e141d6418183a20f1c1e2855d09de1e643e88180896702b40e144ad8f3256b2253c3e91181127e3178d76891b0fa444243f587ea1f4c415940a83030f1c1e1818109910a1614280d28897057c519442da106209437d442b8646109e86e893c884b085ca5e44238a822282210cd6b299a230a20ec3c5078e1e621fac5110a1e131a1f2c37f029e429c0ed43e38722175a1eec3a101d642b21eac33906760cd454343cd870a42a4a0f43c980ea3f42046c5490de5022e045808c877b056413d43718bd254e2191c53b11410bcea408dec85df229c5fe41eb804a05e407281ea85af1234a4a4089825a53c201ac08900690aee044859880230224008409b8112026a159c0890be10abe044884c854f02241fa427b81120f22124c089057507e604481f884830224728423f81121e9211dc0890ef908ae044876a843f022433242098112082210dc0890dfd084e04486f0840b02242ff4203811216c20aec08902b906a604485ac834f02242d441a58112165a0d0c0890b1d05160448528827b02241de411f81121482012c0890049045e01b83cc820309d43ce40b98a761fea046c9831d91022e2148983121902262d085ab0d72000203cd38b2815017e285912880ab086c33040539e22045c76b403999f64b3201ac15d21ed00ce1c284c4805f08d49e44029957249f45af400f80ba030438d400180523f4c0008fa1001e10447de400f801e3a240008fa1005e00e43fa872f10823c3c01a8f7b006600a47e985b51f7a10ec227846b028a3b5201cc0291fa6069c01c404f819e04ba01cc0291fa600047d092231fba003c744802f0b6a180c2ee8faf1f7a04a499b8055106500d60008fa1001e3a2401780291fa616d41f2400f9f7a00e47ec80351ef6003c7b380291fa6)))) (q (q (ReplayFast.packedGroup 6 0x1868419368805b1204a91402b8a9a0dda013c66b05ce09cc10b861105aa3da47ea877f0b6e3962002c005005a00ac1b881390986198c03083f907d23ec4348847307be18443dc821122124544013821280c300b40a8802b000a0dc43318061027236c4133839b1986459427e8565092612540b784bd097254e428f951880c3099c1cd92eb052649d4345889b0d0100b6015837101f205440158139000a0dc43be829d04ce0fa47d884c307f235741ef87bb0e7201840168565092613ec8c58622805b130c1fc8d5d07d23ec41ef87bf0eee099c14e839b005a45041588d131ef900b633384c307f20fa47d883df0f72442435c821f005a2032081c2991f45009e1738273004e08841068f6880c30e6c149829724ea08840788f11017e018408143718056159cb2a92b4841f0ae4260868c800b001427e820e8533442414c420f800a13ec09c9164800b00ac107816f000a00041b884930b46357429d839b0aca1cac1d4873107d21b3432f88052a72450425d80c924991cc6b1a935a86e3085c1a4924306e210922d1c0050b4600aa002c20f033600ac17384c3256a1df41fc856507d23ec40b794eb278a3cbc0bd83df0f722c5c39f906d000a420c3d08022841f04e401587311f96581c3ef83f909260fa44348fb124663df48b587b9041e1efa3efc1390e623f2c40696068e6300ac2d18493027200ac26185670e1e1df41fc83e9236221a47d883df24661ee43df8f7d041f4424398820f04230d4ca8e8f90841f0b9c13982171ed20a6410782111f4616dc7458ce71fa91f761cd8df48beb17d42f4843e8fab0fa49a847d3a36e063c00d80f1224912562b2849309b20fc424a81f8827300ac09c96530fa51dc62788b3a827300ac2b3933b02a200ac2b387110efa13ec1fc849305ce130c1f488691f620f7c3dc873f0272066c0b78f2f2762001209cc771236e063c87b801b02723cbc0788ed70062035c0aa47d185a20b145c147b789e22c1a093c53f024d1ec629e853f160106c62e4861280571edc3e8802b2916279a015c56700561edc27d81510fa2124c43487b10e160fa43cd81b10162184464c47d180561edc27d849310d205442b387d10f63190c2a683a30de61ab435387b08fa7159c3e8c70b0f7b120c7df47b78f7a1edc29d89e70f6a1f362ac87c9a23e15b23dbc15100561f443db87c88f7b05443e687bd0a76155c2b687eb0f524d7401189d28f9b00ac3e681510fa3120c32183a30a9a1bcc35686a7043608243d88d4104fe00623e6c7bd0f93159c3858fcb09fa1e6a3dec7bd0056190c1d1854d0de61ab435381f907e213942b293c502a21ec60fc83f10436159410487b100e246aa3dec53b0f6e155c2d784f111da28ba3dbc151090614ec3bac4f10ee91ed62788a208f630e8c321866309da42b423987a5808e45f23cdc34f07aa3e42366c5030d9916be50e822313c90f5e4e589d7044711ec9f241b18446155c37c88310f520eb489d92a0805715942618493256a1e6c27e877d07f20fa48d888690316357c6ae8fcb1f620f7c3dc90e107ae00ac7f19539234617a42a68537088e026c37d83d9087900ae0cd86c70d863e447ea81b303620d341268e8b1e5e3df4015914c87af0fe42d783d71f46479c8a18e8b035e3cba3cdc5670edd1e662a68445088e05140ae84ba87bf0f848b583df00c23df42f08f1126ae3f7a3c0c46309991df64d68fbe88331df420c83ff1d0510667d484191cf91df67c98f99081a39ea3bac5570ade1f8c6568773957210ac5a34771913601c403580528edf0d3c1ea936e88630d246e44223866227d210ac1450b5100b617382730b5e088c7b48215053200b47d184311d151dae4d68fb28ebf4954271473381da079200cc3d500311c6e16282d115051b361f486cc8e2f140c30880b12b7d07b608e8e7882a305442a886d50e36074c2b3849302e61c5c0f684e523221114223814507e22db439486fb0b3b13cc4da41ed82a2168424981ed0aa21b5438d81d30ace1c5c8c88445028a0fc429d8ca90ebe1fac0bd87a91c4a4d744f242e585ca16748f841ed8e360e8429d81e9115a26fa0a8c15102e607b4355c76f1afd07b60a8871b22c905463b583a10a9e05cc27d87711afe05a474385d103da039437d86ab23424bec0a8945f01d91aae0b983a10a9e05a40f680e50df63a1c27d91510e661aac04d83ef02a2209c03e477189f6159c385871b0a763f2c67f84f3137a26fc4d389c88e670e840b391510e651dae3b580750742081222fd4a52342117a3b7d3e71d0d1daeb2d83a10eca01c4102476589262db23b1c03f07611d7e3f48b6c8eb711a427142bd8692085c04c82bc8e6f120c61a473589ca005a37dc18d0df51cce0f680ed81ca03b2396c64321591cae0c684db00de070a38dd0f50e3633fc29d83a10926153c0b0817320e207ac1f987e90e5352245b6471ba1ea33fc38d4727842e13b238dc71b0ace1c9c1a184f3069e0e842a790711f223e14387870b0962190c2d3472794a214ec2d588a08e3714ec4568a528e2f33bc2d386430e1d18ae1ca862b062627ba315d4031052206437f925b068e41ec35193b8862731e432187010c560da4149937b017a0c4cab64715a87e084c2014713a89242cc1d3861f04ce074ca3490cd054605640d881bd26b2039401283f309bd1bfe1bc89e48df7) (q (ReplayFast.packedGroup 6 0xa8c38983070dd614dc233885b21fa0b940c5875a86ef0e54858918d080617cca5f8e8c860f099c1ca872a81a7016c00281fb01a60f842b3800500b607ec06983e9074e099c38382a309260b4e2b283df022243e4271869d100a0ddc42d40d380b6001485983a7072a0eac2b380d30cc6216c24182d30b9e24fc1a842d38cd6099c14e8273048a19846618f5d05a63e52069c00500b6103403290b3074e099c1ca85670e0e26b46a0852f06f60f2c71680d3061e0c1c375952f05210f2e1ca8065074e099c1bd811121f2159425c854d08d21d6caba83ca881b01942b3840d0e0e198c8c68111049110361ca83a704ce074c1bd90b3295215448669469060a168c0a183cb0f0217da1f0c3e90aca0e9c13383950cc6462ca72918d10b61254296811106f643e41bb869d0eb50f2e2b283a704ce0e5425c853707be044423382130796216a1efc565231a100c3338ccf23fa138a1e5d1f306ef43e441384e2828715941bb84b90d3a050c35c83f109b50bae24983cb23610a160ae81ca835f034c14840998daa02620b9d54f004102662a691908107170cac5406b86de051c2a9405b80d6026400283df00b6020c034824329c1020e1ef806b035e57b202dc09907be01ac002856700b6020c0b9420d8bd24812041c06907d215941ca80a70a0645748c994e923560a449ea8d17068e41ec26f836705d6020c18e417387be016c034809929c1020e373870680b702641ef9459000a01ac1fc83e92bda030c02d83e90a06002c21f93490df605ca02dc4c3090657b41398d411f4a39fc7b8805b07c21c7c3dc82c9221229a419d80831f060ebc1a8828505ce08347ae43df80d60fa404c80050eee44947468733250a0bac010437187d21eca121c565072a1b3434194e882e710bc2e3913d0fa901ae00282430e0226b404c800504861c0430d806b29b657b473f8fb502e6464c20680751f49090e04c96350ace026403594db0e0e24fc121436d8b2a42fa12dc6731f7101ae04c8005072a3a3405d9125007a02dc009806b00de4934a2286172b49090e2ab853b0ade1f9440c824328c22e143018b2484872dec3018b18831f3aa408e8f1682e72dfc5cc94af163903c60b080ec81330264002839502e60ecc1b4856507d203c4308818f002a1a2c15386832355063e00283e90aca0e548928e8d0eee11c4399809d088e1732078c09901e206bc00a95ed00d202c40c78020835f464c038802081e3026405ac3e909f61cc204cc005072a05cc2b281af013202d4a1280f100d25364a7486410d0e471c27e84250c3903c60b981af013202d4335800b01e102d6002839507660da41b385670e0e18a405a806929d2464c3738291135a0734af740b58aca1f4a04cc0b509fa3a3405a8099000a05cc12d9425035e159412181c506e244640ae8425088e11d4342861c816b05cc746825b035e159405a836d0aca1efa1b6c4e50f75096e002839502e60ecc0d789ad1f063d043d99631064a3dc20d7c005072a05cc1d98369035e0054038954f23264294af683df0e7d06be002839502e60ecc1b3836d1d1a06bc9ff800502e6096c1ca83b306da1e9437d83690bae1cfe241853b0eea52721b6d1331d19096e002839502e60ecc1b6836b0ace1c1c12d800b002a01c439f80250dd6032c8c8425b9d1a44cc05286fb088e36dc4d6901c816b02d410c803d052a1a1c12d94bd21d2475a3e9c3ef0fa6475a24cc4990d711db62b283ef0eda01cc038868b0d1a41fc0d8476d87de1db48d585f30d191f7e1e790a48fa730ec12f85e903611eee2ab86f9105e1f1c2418570884b54e48d1860708490a6e27d84fd09261eec2228219007a010c01f829b052912d692e84b50de51efe035806f27891eee97c8739816a01bc3d946278c4e454a35ec2170d790fbe874873880fb0fbc03e47b38aca11cc92a91d109c51e96adb88bd21d231ca3bbc3e924991db687d81b08e7306c42f5825e8e6315942398471240a1114a1341b184be06c412c468d84be09642e4927e82e71a340b980050cd613ec1a582730e62002ca6c80f1abda464c1f980730186019400283ab04e645ec078854f2322119c2418fa51ee21db47dc473186964494746824b04a200f405a806f249a14bc94284af09061cc2346c17309f6124c002834b0aca1ce4aa794d92bda464c039807509c647448c5868d135a4a147d28f711cfe3ee425792b308023e5239cc565224a3a3401e92f9016a01bc39c84e285370a6c25f473f8aa60a9a399c56508e2111cad247319e0a3dc47ae8fa521163e520b9c493000a05cc1a587330e623a3404e87d310d10f2e1e584ba8e734744239473382e600141a5868c83d7105c3d94173800a0e541a2834b0a9e05cc0b0907103d6124c002834b078601c4a768e8c8e63553c434472ba1aa1e94149469faa16002c9eb468d8a5e5364a8595ec8d1701cc034825e84b7086412d46818b224a72311c5310971173e13394ff016e0104a6245a383aa4362299d36d0529090e874824309bd14be74691251136512a28fc6270cd1130614b85cf05210dde25c856523620ddc032837a897314bc34f837a892b14cca72806487bf06340d7873286ef1a7c26c84dd07e643e21b8c60d2bad0a6628188688423431c91e415185ba053caf2400582a200144f385590a76522c1118a2082a314ec09cd1211141) (ReplayFast.packedGroup 6 0x4f429d852f26b611ec24084f3153d02e636a8035088e15340e980b907e20fcc0a283ca8a5f04f429d866d08f6120454f934716b910fe8cc927e827b0b4c1cc843f0e0258bc272854d0926438c8d88639055e04f43028690887f0fa409184812c5e139439880fb09e610fa0d3c1a72431134e2a684d2896b120424189c68853013425a43e58a8210a20a1c33d07c904460a181150221016e8e7805a81e30e84078415187120542293c39b280d148626184ce8a3f0e8c3964089800a133a034c069011107ee08a81fa835f42cc13383a706c60e540d744e3867e399a26fc41518dd136601b91b489ab0e8c32186f284131a9c3568208897314fc2cf42158ab214fc1c18214887f249c52d42d3887a048c240847b087e12e426a8a7f14aa15641698aa1070a32b411342d394aa32b43d082d326ba594c54444d5887e13542ab948b14ba0e149d0822689ab048c23d8483090212e426a948b1369135621f948b280620c410287a9004628da25cca9f2916296a11fc53d070a085627985b8840b0e942a881d3017208fc1d29483040a085224cc5650ebd10fe091847b0a7610fc5a88c7f152110fe2ab843f09e6526a21fd48b14a510f629d88ac87c334741ebd4050e91067e317819e879f0dfc97943cb834a16a21dfc0c7013108fe32f823f028a1a0c2d3421583a6154405c86d508e60efc1f882148413086c10443c38ab215bc21687e2860f03ec1548306876b036c186c13b001d001e3a08006830f0e6c962830d030d0dee09a8fb9255a3dc2186c21706a50c1e78c8473054a43a47fc42eb8c16506c31a851526e10b4e15f8a7285670e049cb429ba4b22c02121c37914dd08b60d090a482e703e43cd414382862f9c1678ba682870b241608bc2824714ec9ad411185a234841658bae81930324290404b824639e2023c22d0096011c1d840c9807a1d8a02dd1990565015e66c843c806b074c34b4005800a00d49e3800500ae00d402d8567016e198c088918c80b7016c00280570a7600d405b83e12cb1015e02b8035000a159c3838713072a42c406483072c760442064c005006a0e9c133918d080653e4333933f092613f41e14057800a00d41d382670ace015cab087070daa4a8c31680d11c7e0c3c1864057800a00d42de8057016f0344738836280af153436a8493074e099c1ca837b0132050c169878108ca463201ac005053602dc7f98057000a0e5414d856528b613f424983cf05320fa48d886cd031a00d42f7953909761ddc064869e80af124c14d84fd000a015c05b83cb0696034c0b9816f076905ce002805700b6155cae1853b0b5e52742788379145d02de2b280050536516c27e805702e60bac1a3915101661efc0e680b70aa600941f482430e66513a175c173000a0a6c02b83cf09fa570c249829907d2063401a82430eee0baa1e7c05b000a015c2ab95c30a760f3c65686ff13dd0f3e3f196350add05ce0028057053613f4249834b079605cc968816f0d0e1f720b9c29b09fa124c0028057079605cc069c0b10c22034a1e5c56505cb43a4b12417380b6001414d80570aae516c29d85af07ae05cc07d89270c5505ce002829b0696015c02d88bd0aae516c29d84fd07ae43ac3158369195a1d2431b9139019e05240b9429b800a015cae1849300b60a6c29e949d09ca581c2ce83e90e51061e40c8186853727bc63f89c8839b010401f83cf239105ce0e2944f0df5015e02b805b02e5061e9e8852682e727fc4f9802d8a7600b2065c6551ee502d6a5686e880af015c002937b0196553c01080b48197015c05a83e90aca0fe424984fb004213649198f111f62497c7be40b98db2550a05ac77d00af00141ca8057016a02e403994e902260f2c87d817d030e032c2cd80990c8d02e605a80b9039a02c40b941cd800a02d48ae8069232642941ca83cb039a044c06594e902fa159414d82e523550a6e4d680fb00b611ac29d8c351f6a3ee433989ec8173015c12f80b90c1202d41f48565002a002c02b80050536004c36f817301690a6e1ca94e9234e46aa05cc0b500ae1db205ac29b016a4ab48748472816b02d402b805b135a02e2217d10b19860a4a192c41d0c2502e67828f831ee20a9419280b88537001402b839507660a6c21f836b02ae17cc217443f800a0e5402b83b306d60a6c12f8609085f0fa42b281570eee495428f429b8aca015c0028395135a0ecc6a0829b2c62493492a862708e50a6e346843e80af00141ca805704a20a6c03483ca8537015c25c8005069610bc1f485650eee11c414d8730885f44cc39c4057800a0d2c24c954f00421594aa78005072a130c2b389ad00ca39fc6a08f4100ae124c26a91d71f4a47447dc842f18763dc226ac07508d253a43758706817302e44f14499816a00141a5805b2c0e1dac26a8498897300141a591b700160dc4002834b236e002c02d96070ed612662d887b2892b32841338245046a443c33080ed23e6080a21fc3ef08e510be2f083e723a6195a212c6910d1e11cc2e183e907e2186220dc49909bd103637d829887bf172c190405b80b61ef21e5c0c923260a421bbcf391ea2418420d8eb285cb026414040d38696097a02dc00500b607ec069856706ee04461ca90b12166512413383a709721594088866310b6437c87e84e3036e1362088c111072a42c42b2944904ce0e9c25c87070daa))) (q (ReplayFast.packedGroup 6 0x26f2345c673147a52bc4d946739db60c32121c5330a8219cc859832f048628dc9c081490d161a7e9f78a508d174b8c52542438a6618bc68780cf048519ce1d38533298619cc3ff938101ca0c1e1d38e1519fe50fc0d240cd8a66033452d93dd148e158c3cf8829104a20649e893dd148e1d2462380cf026e04cc96382950ca24dd2066d3dd0a6603341838a37093e205c4128a4f28fa46bc52b43078a6603349ee81150abe0c3451e93fb105e158c3ae8ded060e11f43288a42861b157c3178391093e343c85b88171042036c43d90830e4a4da46f681af861a4c8a066c62f01a24f741ca83a704ce42cc1978673146e0e4424f8d0f103a033c3c490d5035e0a440668a508ce7099c1d3862f01a20e54a6190ff2172205cadd8a3f2282209c00040cd8416033435290bc8cc30e447df842d0e92205c37a45338a6629e4556866105862a12330c3a714ba29ac83e9511151d14ce556853314ba2724a578a85074e099ca6190ff0e9242cc3308a8f287e24f4524938110ca0692330d2e314d514ce52e8aad0a662a1432a94531c4220bc0bd875d1bda03ec18394d108fa2a9c0008aa12aa613443d94533821a04d486b918c87bf14cc1b783de894b04ec2f8445b8cc21a7c22d8aab0ce64f7432684a50dd1116e34f86df0dfe2a54529868b137e12143178541195a1f0440b86dd0d461e7c417875d1bda046422d83d105d11bfe36f869f05a2193c4da46df8d3e198436f8a9527ba18bc32686e88dbf1a7c36f86608dd31c247ed46df859a1b7c9ee864f14991b7e3278a588d3f296c556858f152d14be29792ff14b51a5e527887b0d1b4da41868dec8ce72a6416889c88cc319cc34687090cc11a36339868b29a22a9a345d4d11526193c552467394b6294c51b8a5d0c5e373c687832d149a0b1c067919d149e433c52546618cc215f455546618afa2aa454a864f8a824bfc0cf41458e020512320cbbd1a3a2be2141c77b050504460888a1a8c57120431584ac85f70a4c17d86f28c732f14ad08bc28c5718cc9c8462785d62e9a310ca071a3a275230ed41b13b9186670e86908c2f009c26745e18bc2083e085820e8baf241c9ae45cb8702154e483939682f3168c0bc407b821a198c239925300f60ae2260c0231475115e3198c1e843b0874130413d8c1a193a013c43d004e115c529813d000a26d41658a4c896b02bc09b413d804e10f409e84b514b6048e2408122896b12d40914457827a009c21e855708ae00144da8a4d0982296c013843d000a2934289c2cf13691306260953114b9130624180d90a7618d4289941b103e198c3e2845d0aa6110ca724457887a009c09e84570982172c013843d14b604f42eb813d087a009c526863301a2043430b85530132111c0998135014603da30bc4810cd9172e9e082670732296c2408557074e14ec890856b09ca154c9d490b30926153419785cb21aa0a4c37991c5048a1a8c42d9195270e19e47ec45cb8a9a18b437380d1097612dc15183d90fc11306013843d08ae13043268a5d14b6120431785670e0e416a260c13d0ace55f222bc13d2a6204f421e802714ba16bc22b8a4c896b11ec2e58a54848742cc1ca8267035e130486a853306a2191c122862110b5083e04b813482730acc53b4103952e008c5234027804e10f408184b50ced040e88f85590a7604f42b78cd30ada11ec2728a9f021a1232013c43d004e048c23d848329162702013c027040a04f4013810309da190c08686632906083a013c13d087a14ec013861726b5009e21e853b26b611ec013948b14e5009e0138243087a04f4a9881388c17120c3054139800a14ec09c935b0906115c4e441398a7604e44dc4243827a10f4a9882430246185e23d84570b962a82121c5af14f218241218a3a8c1315642ffccad078d17de1d0826701d613022dcc26710e10426082810900491096075851e85ab2b541668af4820704342b29415026604d422385b8804f04f408a85670e161e6c21280270e4e1c2a013c2e70cd60a741398267042e0e6c01382d50bfe3da466181030efd175e1d38e150b420d4424acd7b0bc10fb636d870687bb099c2eb83ed074e3854873839707ba1254341885a8bc30e5c9ec816104f5175e07581ae8b9f04343319454884b043433184248b9b194c35945cb821a198c0ab43c7872214ec1e343e38c5e0f8a2dec133026a16e601e80f68b5f0e9c13394708b534dcc865459d888602622cdc4430069090e67f8242893318cc9c642af87d207d40f980fb02f611cc3bb82af09310fb61cb80eb10e24c84aca425d88f6120c5044145a83a18fc2e0804719de18e40a28397017a43340b0835104f6181c11c809504b90b4e65683ec827b0b4c091847b027a14ec2cd84578aae4e14a0d42d38246120c29d82d3000a22b44dc42d3824604f4169847b0a76115c2cdd49d0b36522c2798aa088af167429d8457072e527427292e709264f640b0872907e609ea2cec77908af58bc2ab84f30b3a115c51b459d88f61674a458a4288af33d422b459d99ea56b2175c53b05d5166e2798a5c86f70364b0f4307860e194c07d837a8aa713c42798a5486f70a941bd452f94ee506c55644a58c5e18cc53c420d8c5e18cc59a413d85a604f438083990daa58bc272854d21c61bbc31686390c7e1a9c25280d12322086c1f8820d0d210f2e1608ab0827b) (q (ReplayFast.packedGroup 6 0x37421becabd1612157419c818927d20d5c447437186720602192c1ff04021e5218bc31717ca0b345f9431785860afc60d4305a6ee1b42180d081222d0b46a7a941a854711f4300867e85431e7416e943c8487042ca3f4185a166099c1d382a3219a52a4a34813f060a1c5407640ff866a08ec16e93ae803f157c19c89270df203ec415883105721e443d4822f003e0ca200cc575003103962168748816f03742534019803202dc07280ff2a622aac2a085af138a057c5458267074e146452c40ff84862aac2a08a8114b203fc4e2815f15161d5498140ff9502090c55580e505422964448879f105220bc493874b0eba03ec07f9369030a1bb42f88a4485432a04140c38b0a820b7419a873b27b5090e05b80192b86039605b801914ea0394a988aab2abe29620c3d2ff1a19039652c8a7501ca557c55540e5816e006407290ef151503963698a80819b10b43d040b7803202dc4e2815f1516032654a868914b102de06680c9019a02dc54a84250a3e291406781030e961e8c8ea913a819b2a5453a838114b24754a9940c99556150454a91d5019a0f343528a8a816f2a545408a59016e29d40648aab0a82269c5459017148a1c2c33040cd952a0e149cb87a3030e405c52240c98c86296454a80c9148a1a24545842d0e92299c9b38102819315441be80eb0b4e052414a86a304160c5c545837f067e4d748508300816f2a5415f8a808033006406680c901ca27141218281150202dc52c83a704ce0a8c16d815f1516530c11793aa8503006407289c505922aa2121c019019203944e2815f15162aa453a838714b2057c54594af150204e61d38dd881cb006406680c9155229640728a4502e629d409c83a704ce530c12185230576112411a8307187d090e15180010d3a209a09ccaa902e629d42af854303a20e645409453105220bc3a5875d1bda0a84533823b151647041a2813884770e243ce41398d52146c35e40e58032296400c80cd01924f0453a8aa905862a0453383a725c6544454540c98032032481889c48193006406680c914b22aa454a82cd14ea2aa47df8a95278229141c1855f0cea475497940c98e1e0066066943b019a00640648a9714b632b43d08138819303240728a71058629f2072c0c9059a0b1c53640c9819229c407282cf137d03960648a5314e203945208173a1323472072ca63219a0384a348d7b0349032607280c928d2433407082cd149a297c65687a126ba29bc6bd823a81cb039406441038a86590a072c2cd147613041c187a10f46420c3a585431a3a1b940f080310485032616682d113710066064801914d1032606480cd00322a0c07293dd138e540452d40e5952e2a0c5238543058a271ca2b8a5b070603941d6935d085a0cbc54687492c8a1aa2072c7a10f46420c3a58ded2902590a00cc0c9019a05cc0728a7d0caa00649ee89bf090a00048e88fb88033039400c8a5314fa1954a298e21105e05ec3ae8ded01f60dc4a688a9281cb040c9ee80e4831f13fc9a4410381ca045408182c70501040e1638a3d0a86218489d88370f42036c84186968193032453480c90206298c16889b68193040c06680c9152e271c19c888b148e296ca688aa50f3e20c43d4935d0b422a32064c0cd0746144c081852f04ce13bc4df8a53090a249c3cf80fb105e133c3ae936902f6032427f8001085e2a4486184d10a9503264df9445091a0fc40648a91064a18040c744ef819a040c1d182d1136a099c26784ef085e157c4e084cf067218049c386a305d1040e9ee810327ba144a081ca5b1c12040a299c1a10261144e0668173252a006222dc3a30de64c9cab6430d8cea3f3a184c3092ad90c1e1d186450b8a1bca00cc019061a11f43008fb5060e17a400043078746184c98a8645011900661d18267085e0c1c289845b1f2a18047da861b0a5e49fc30985ed0bd6006415c8fa5214a45f420091c91cfd14be1d18532860f043409a8133019e14bc23e8019060e199c30d861304ae0532333c47d2b9d152e23e8d24860f199c18384728a67191402a452f9522290c2538a548a2711f424289c088b72a4416889c082e705cc066430d95220b1c53f43078bf20ae2140c33914f903960728a7d0e3626ea072c2c7059226fa066c0e5019a1c1a072c0cd15562aa4317955b019a2aac554862f08b603943388a810caa0a02072c0cd0256116c52c8aab1552291485c830c819b116c066852f0a660334326830701ca152c3ff839722b20314289867305860b3c4dd467393720b2453645138ce6144ca0d8817074e43fa339c62f137212147db40e58c5e0392183c3070ce61a2ca0d8817104a0b0c3cf8a4e8d172934536855f216e0e2c67f8a6e8ce70c1c9c08149072e18bc2a083a722e60cbc339941b102e20943458a4b20fa1a7a345d4510cea3eda339ca4d14be0e9c83e8e9114dd0c1e1838a3b2836205c6568a36860f18bc24f8dcf1a1e036c40b882121061c9499182430ce62932121c873022a0a743468a4c81cb03d476880e501b2035c51d40e5936603744dc40cd819a14cc12189c70d16296c07295011505039652d87ff01ca4e041d3830729851a2e4e38a47274a1d248418a5b138e42e49818a8284870334121868b136a0b2452742819fb60a047ef468b848614cc066868b0abe1b7416493852b7633fc53d46dd8abe26ec85b838b19fe) (ReplayFast.packedGroup 6 0x543c55e40c9819208145e08a7515ba08b45db4205819208145fd8a8b15e60cdc6654205819247541a78f21019247541a782051c1a0e1c16e87950a15081613b827904ea3b1c7c48a151ead03260648bb717821a2459840c981922fec5458b4b07021312064c0470192543c1028b5485430afc5c04205a06608145b04047857a2e7c15e804707720a8424a8c1a87730af45548c7f16cd011e15e8b9f05420af460d84c117a6301c1c38399069642c40238bf316ce38341dc44c1857a301c554950f16cd129e1cc936b076510b616e8b8a877b02b428943a5866a2f6a17dc1d10abe1e72147c28f0df10af61d282a117820bec15e9449175a0d1c32a8b310abe51ac56e94531c4220a4417817b0e961d740fa80fb16ea02ac0e0812f0292033c2a181dc857b0e945db82a117820bec59883bd074e451415e43bd874a2eb417d8b310caa514c710882902f61d2c5ba8bb705422f041a580ab008e070456e81490a8644e21d2c3bd085a0bec1508b5528920e921dec42d05f60ef40cd9449001d12561a3936b20f910b617d82a1085a2d541cc82c3167e42c4590442d85f60ef42168399074e42c4a888b8a877b0bec83982c302e62baa023c0ab008e51a48668259077a01cc09a442d8336003a17dd53f092a10b41be82fb25c62c8224ac37d16960e1c17d842d074e29641a084951c1a2af416e8d1d021a1d243c6879521a20ca224ac37d05f610b424a8b20885b0df41d2c2c3167d0df663f8018862f543c5ed42fba6760a845aa8a952a1e2fea16dc4eb0bb50ac61a18c8285430a845b3852305430eac63f800e850f49b41ab93e8808f0e942a89423008d08b62a1892083c3003c05b81030cca4f04b298af282070b9cae4810303c104263c381090e39078617395c906fe2cfc34c87a10759042613182fa82070dfca9940b7820600640f080b7176e51aca00851b166102de00c810303c2042405b8b4b0672006459080dd0702150c01580ab073e35ec1a486bb1dca07645b0940b105220ac3a587910e42078c143814905b607048809506816f006405b810982122d2ca358abc821308b41cf946b06721e7c41587910e422b340558349050e0b6c084428786560ca40bd822f0392097c2728596845b2bcc1168b8a83c30b9cae481e1050e2b74598837f228a007c1588866850f15441d29071219a0ef4049941883c30b9cae48ccb05ce57240f0907315990786055822d157a0b741bf81d10abe1e7c9f4882910562c243c387910fb605ec150814903c108b62a883a520e243346bd83bc83ff0cfc66541038032040c5d6833920e6332c5754103803207fc08182bf06724c145984103857e040a0ffc33105ba0dfc39d850a833f05740e14109a8ee3d0c083950682072b74a358bb681b7099c0818286801f036c5aa800f01b6307460d80192b060e2c1c8838f17f62bf46528bc081b7003c00c80db02122d9c2918b69070a15040cf8817104220943928b21021a02ac08183c5157a033c07480e32816078c5b081490df6078627e81c28213036c5b3831701b7003c00c80db021213bc13381e1050e14bc58741e182062c3c1be84a6821313bc084864f17410426081864f053a074408a8b1103fe5344604822d1855040e1d0861f01d607941e281590211036e007870d0032036c6178bf3070a15040818779161e039465c81e124763efa081c2bf17a5036e2af84ef079e036c08143cf81d60e840f281590c3e16340978449035f042c012410396222bac1c290b681b7150c2af8115058e2fd44a6862f033e343c40b882101b6420c3929369035e07d2007c00f02062e42185c267215a0a44acb812e84e3038c0d086fb01260722081c00f0032040c1388b5527822bf41d180ab0e1e1e7c414882b0f0e1e442168c15045a2fecae4838905ba0cac0bd854d09fa1bbc18581c284e3003c5aa800f0032157c60d8be502064f0457e81cf01561c3ca29882b0f2203fc5fd8349042e1abc268410382062f940868f4282072f041618c1a801f040c5cf8271090a0ce414e93c1022a2b340078b20876b0434820427184e22e7a007c1d1001d09c61668b7484030b7419893e88207006408184c12782080455e854327822af419c827106fb033c08683c484030e8c9e081d10e1e0df410083b486fb157c1be8339003e08b432983cf15e513062608b670a4613062608bd30702146a260c11503a20a7483985a10a31040e0818b67062f0b1c59f410380320c5c9e0855d0b4e2fcc072868902061b9460380cf029213022d3c1d1022a0b1c2d0c339001d157658782c715d50aae15583288a5f0e0c28d400f870644ec3d18da5001d146e2af851a83ff0e0c9ae833105ba1e8c00781ff0e39003e2af83830a8644ec138888f10c21e8406d813b2106003c0fa422da2a208b21dac5430a5e0ed2100c38303fe080438e85ba8a5f0e0c197827110ce033c122910e876b043414e81150672157c1c1854304e23c4c43083b5111d148e1668b308a37007c19c85d48a330b3456e43178a320b1c18b8bd28a330c5c5d644d184c2134412c442d912e10b2289c509039513fe049802489df577caae42fb87460bea116c267045913462f684d121f509be085826e89a3083c30942bda0e62b720b5c15b02d60092116c2bd0459130610b83490fbd12161638b80889309a49fb442d81f22fea1e6c31f0dce))))) (q (q (q (ReplayFast.packedGroup 6 0x8945718ba500fa05cc59b422580fa185c1378617033201f45d28b370ab20e041128bdf044e420c0fa80fb1e862dea112d0730c2d066603e8a11033201f41128ae304770f5ca4c422580fa0b2c11d8bd680fb185c03e834707260bfc29e82250ab20a140b7839d20f60d9c18c831d099e0884351915109fa09c40e292c702f618b4a7781f2873b0d1c0b7839320f6133c1b3836b89fa09d613a908c850b022430b82ff00fa08942ac853d28b60a145018ad3062f0e44241949318410a166e7945b044a156430589d0844b08941a3853d099e05bca4e87710a063e9a112c28528b6373c559407d85fe196430b82ff044a0c5c2ac83b909ca13c41b58be122a20e745728dcf078e2e9c8418089086202b498981f303ea05ec07d807d0a650e76264839d1426022406784830c4d0ee64a2861705fe0c5c2ac853d033615b43f2874b190e2b941c88e25084a1a52112c61705fe0c5c2ac853d0336321c1dc895317ce2bb41c28227210641b40fa84250e961d4c3d187e510460894263442580ba12940ef43b98c2e0bfc64383170ab20ee41c295a087732b941bec3912b410c5e32c8b3885ff185c17f8347062e133c8d9817b29ad0c5e5a1802b167a51ac0fc8ab285ff185c17f831706fa13a42788bf129162fb21bec02b06d613a4a35866515d10c5e5a184e900562cf217fc61705fe0e9418b8bf1045214e429f909315dd0c5e29d837d0ab2185c2b687eb0f5251ac114831686fb0df45f143a5967a0df629d822885ff185c17f85590616321c577853f0f910dae2748be2862f008c57443138312132a185c02b0c2d0bfe0158b42850b0224593426fa8b62f5a11dd45b0c2d08e62749616840b120ca4a41f989d215ea0f0c0a1026d06660448ba4807b00f48d2417989fa0a120bac2dd285e4ada0a8c09f037205d2084c7070559040e0068009033102de7db84071f55025e7db8fcd08223e6a03dc0a3012e0092023c4490049003e03d80f9008e02dc03d800f020631fc5904103868a042416f810282130d14314836920f9040e99386b10d52359c0d082e1012a18f411c93f481ff2e442428b9e816f02dc07c807a816f1c3c03d9653008d01ee007946f00f6040ca9882ad001e011c03d93c1040a0ccc08183a704ce066c1d186d505ba133c2a1906b01fe082c37386eb016e0a42081c00f28de011c9e0800f066608140818317167d040e1c486990e92579a05bc0e902f254ba03dc07b021202dc57e854317f602dc57e800f0336011c9e7810309da082c4644109808e01ec007819b0206109428f93cf019e20dc1028af280f701eca65800e81ff053c1c481cf20d6077c10587492ae20a4a03dc07b28de003a03dc047001e4f0403d80fe819b17ac239407b801e011c9e080cd00f5040e007819b0edd03fe1168abc819b003c06685a480f72bac1168bda801f011c00783a300320c4c023800f2ca6011c007864301fe01ec27640ff82062e440f080ff16a9040e023806b001d03fe0818b4a80d7190c2a680ff09aa1ab403540ff8a9a1a9c26a406b83f2086c92b400f801e006403580bd068e0ab2035c00f003201ac1a384a680db45440368093034101b607191510df648e413781a080d7011c1d1800f003201ac13383a72162043420194f900da04d2035c00f00d600640a88109173e011c9e08e0d1642011c2af80ff15d62f6c11d82630547153422d4109801e00640358151008e4f0470682a3161e2d9c60383890abe0b7419a81088547011c007801900d605448758c8f04160dac1a580e901c64f04706804705462bac59f8bdb074a0e242af82dd0213042437c42a39c1a011c1518abd169650b41c482dd066a0426414854d02110a8ea29882910561e1c390854d0156011c1d186f30d460a8c26780990df614b40e4829909ca162c5fe42a385ba0cd417f94290d9d054602393c10c8a0a3437586e702a22e7c06782a315d62cfc5ed83a50a86157c1c482dd0df24fa44148bef0e961244a9742a39c1a2c8407fc55f28a620ac3c880fe82a30d2c05584d080d7011c1d1800f0032054400780190546011c963834b052a0e8c14b80c9026e0e8c04f8093077606cc90a86f30a3a01aa151c62d0dd61b9c15140ff959a03fc5c542a380320a8ca3b8b9e8547006402393c11c1a03241d182a315d62cfc1d28bdb0abe0e243ce82dd0df2098c9f48829052210bc5f787870416571c87242a3819251dc590865528a620b439182a3172d0af61f8953882a342c4086830a819302b409b40b7a782011e0a8953d02a203240238019016e09de3808ff282a303240a890ef008d05460a88b5506fa0324a35817315f909d6055955082a3054400c91d504ea0e041d68c7f0f4657f455e427599fe0322118c6630d6503260648047046209d4380937b16e909d611880c9033602de05b8bc084630324023823104ea1c049bd8b8a84eb08c413a8bfa84630324023866b04ee0eac3808399017a4e0c9bd832f20e6383408a8231170109e6056809f24b908c616e95cd10521e3c59083290abe08c47e386fc84ef09d416e8b5504ee03248398afd2b92157c68e8749210620943c6952884ef09d45aa86d317c909d60648151833602da0a2c105294503260648b31176e543c00c40c9808e032400c83990e0205142a686ef0d46054457995671695054600c820502a21e2c3928d1c840b) (q (ReplayFast.packedGroup 6 0x84e84181d103ea0c9421241a7960212b460f40618ab22b5c5e283910c71009e17386170052321ca24855902de159c1a480ab004e10e42488e6100c2084c0d3878509ca071c0bd859920d9069e2ac83130f42420c83681a702f614fc6eb81c686270b3421142138fd60c843d4817b059a071c21184e50a7a084a030c55903360f8c20d906d02f6071c272856d0fd61ea40308053062512463d88559087a116c2b684e5038e05ec2388485a83649a440b4471a3f2306222dc7e30fca0c84841881908b617ec6f28c1688b7062460c443d842a2efa21cd4492675009e30b802901560d24643855902de13f401581c702f6009c730906d21061e8420d82cd044e108e0118b128837420c3d08e610773089c030c02315c1009e30b80292892321c015832109fa15640b787b10ade0ee4013838f00c2490c25e81072215018635186e100c2205a013c4fd020e009a1dcccd317850c862ac90f2805300a4190837b8ab25512190c617069215640b7837b03e507060e581c109ca588a18fc5590ade123412e431d979e18bc5e8431386262b6a18cc229177d0b7e2ab826d92ce15b212fcd1d0e961f9443c4213870215642b6899d0fd5058e36386e0808f46cc49380470f3d0496212936880a715642b687e503a20e446d283188053185c0298029073e05bc99386b126ca0c7caf58321037e0d9c16f84bd248e010c109402999fe00a412f80530c2e133c8a8812509e209b451741258c2e05bc092825f0052133c18e834709ca499c35183b902c614ec97f92da82c727bc6e789ca805333fc30b825f024a014c1dc80290ab2106c1c9834702c6182c13682050f6d106e30b8567099e4544136870b01ea21541be40298772185c0b7825f09ca0494029841b07260d1c0b192670d4613c4136802888372adc1e5cdcf16b10ee612f812500a60ee41e543e38a7a14fc57043cb8c2e13c42678bbd22a209b604d80f504d9097e67f825f024a0f2c1dc853b0ab215b43f2874b0c410f2e4f789cb1b9e278212fccff024a097c1dcd4490c2d0dee267817b29a5097e3d8837b0ab2097c30585590ada1f943a593a515ad0dee5958849156d097e58094971789049667f8125139a28046e789f083571a8c93341258356049c09241ab8756159c07a837b0e163b5a092c2cb1585014e30b84cf005633fc0d584e5099e185c12f8347065e0ee42ac816f038605ec1e3831d0f62185c0b781c302f6159c38580f51d16014c76b80fb024a58721e3ce61111d0ee630b83b904bd06ae267861704be0d1c2b381aa87730d1c58a431383120c4c2888e24876f1c041db425f9f16185a11bc4fd099d08765b880231585069e6f28b0c810f097c130823502fa087412f80250f961ebc11b91e1010e12740d3439daaf21f9213dc0412bf10876050821c84eb0e3429f81de847f106c26d42159bca062484187e3274e47e428885690995011ea8a8424804f304c2438c1e800b133c10a8027047e00147f98047004e0d1c1c9827b0765001603e827521de0ee400285590a760bfc1ce8a0f0bfe273a1cec53b05fe32b43a488171a3a187213ac027068e0e4c1ce8ff320f60d9c13a8047a2a202cc04f80930156011a13ac275004d0e76877800507720e742ab83c713c2108c59a43c79b9e08144f743b9a8b6009a1cec3cb139509ee1b38274847f085411f802682cf45440b3944d01c2039c13d86fb0126070214dc42503e509d627e816f04e909c604f84fe847f159c01592ce802300440e44215842a133a036d5ad0e96206414d8d1d0bfe2f12023c06d008d085611f821500fa009c138802b073a022429d859f0cca196427281070f6d0e7601383b9073a13942788107057e19645e643b98a760bfc2b380f50b3e13c43858ed7291633da1cec53b0b3d0856013802b0a7613f411f855900fa09c417f831d042a041c2cf85ff06fb13c457c421580560bfc18e84fd020e08543e6431d800a27545138dcf140d0c661c885590d2a38942b690dd08490c2e05985b485ff120c301428589e2041c596423f80fa08fc32c830b0a76009c16289ef09fa5274278810716bd09c66438026847f009c03e830b047e13f42b381070e162d44278847b209d08fe002957713cd08562788c12833314f429f8ac082230d2405582171b7e053426840cb822201f467f80cb033208fc1388b0b042a2a941c18559097213942788c2302de02b419c93f1111d09c603e8cff01960664163823f8ab2305c57d84d706fa30620ccc07d0196044467f830b03320b1c13884e5047e13c42ac8027020e309c1e39083173241b4055817b296508fe2728559162608fc2788a47020e2c12138c4b9044b196458941998332307c57f822509ca13cc2788a97020e3042112c3910a7a26142ac8e250d2a15b43f2874b087a10920ccc55903321394112802709e2041c24083e31825041e249856507d202b421c83d9081a111c0838470844b13c4a458af88333159c38885ad004d032e03e80cb16c60b1c5a940cb80fa044467f830b01960b1c32c8b6a81972d5c55b8b590722009c06584e509e22d4405684810c5e568428a88810c75032e5ab853f019504462678005022103ce07980c7006901f603e819917be08945718609166d089611290f50c2d066603e8b370332089430b93c115c614fca4e84f1124e2f6407d904084df447c669422580fa) (ReplayFast.packedGroup 6 0x272a00ec00701f603942ac801c81cb14ec00f8ab5000e09e4272810d20660c840838aba80db0e0416583ad067e274a00ec1f521061e8400f810d003a4d7456a401d857e4d7403e4007803e001c00e806d0a7e03945958a071762049e2ac848303e50396003801d00da02642ac82050ab214fc310874b0fca15b427287b5091a133a04cc01f168a10ac4f3406d803a001c4ea8ad701ea120c06c8eca803b007c00e806d024e0b2c2158b2880db007429f800700da156400f8099140a16ac2b684e5063e133a04cc3e1003901b6003801f13ca1a84b10401d803a0c8c02ec2cb1561007600389cb0cee11ec4eb84cf0a061232003c01d0aae001c01180310a7e05cc18c84fd0926041c394806d177a0fc41f9809908f613c470840318046155c29d822915f613f40838cad06fa325a011c55716562ce429d80230ade15b423d84e516a2041ca15401d800e00740568509020e071c29d803100ba0394098405d80fa07fc8198baa80631424083801f00ba0afc0188ad4838f1424083801f074a0afc5949033165d007600381c70446007415f853b01ca590c06783c5078611ec5b9401d80fa07fc5d4847b003907fe0ff807c8447088c15f853b15b211ec1e142238a7615641118ae6838f001c00f853b0642071c15f8b29165a155c23d85b2838f01f45938b3b0aae11ec0e343218a762ae45588ab308f6008cb26431389e2200a17cc2f91569071e2b787e50fd61ea40e342f99652373c5a741c78e96590c83781cf038d001e00390410462198c2de84730026111c2fc90ec85b723b45e641df89e22bc20a9c17b111d017602e807c800f001c0a9855903be2bfc5e1853f1a3a1d2c3f2856d0ade139416d405ba54e016c92a42db88f6304408384e9182d077e0ef815305ab14fc142c48128cd097e29285310455077e003962f09ca0df4274810715f5069e44b8793034d054e0038ab7165614fc2c38382800f097c0a98007050a13a427286890a7e156400f81df180a15bc23d810717fd0a16003825f0ab2054c272801f15ea16ac29d856f08f62c1408384e91615001e12f819b050a14fc16680070ab209b2003c5590902334c61a87e30fca420c3a5800720d90a162ac801f059a2b54136c5ab19a5097e00f825f169a2ccc0ff8abe84bf054c29d82db059a139412f8285165d097e2aa84e719a62cb43f280ad0e9604c6b22813082a714ec0a985590ada1f943f5874b0f52097c136935d003e34745dc426d84da0c9212fc1530ab215b43f587a90fca1d2c712869503360b349ae800682a70c4c0a9825f1665054e00f832109020be2060c4fd020d01768198ae8806340cc56d400780ba007c16a892320de590c018813b02a60304003438396562d5c06e862a864b007c16a41df870614fc00f87e30fca1fac841874b0f5241b40ef83ad02f6052419783c116de0b345c64321969a0b345944313957e0b6e1668ab084f30dfc2ab847884db15641bf84788427268c31b4099892613f43cc809883e7109c2b741c7870e49841d641ab803e10ac5d841a7866a0b6a0bac33502e9058e19a82dd0d89021e0b783bc8053192ca0540278e0e4dea011c7e50e960afcb0a401f85ce001400f86170046321c01385cb1561009e4878023803e185ca248c8716562adc1e586172892321c55b853f00562d4c27482de803f069c2e58617190e008c01381a7003e1964570401f81f24c9c341801e804700a401181a680c314fc2ac826c805307cc0d383830a7e0b9c30b8c870ab2066c043802900c20c4c19780532c4e0f1c27287a10356084a014c1a7070600a430b816f0d624c9c2bd84e524ce12f419782791089021e0f981a7070614fc01480270ab20b9c30b819b0156021c422831300a6071c0b14313842a2f420f9c1a703e6008e01195fd0f4507ce01380290c2e13f40d38559190e00ac0f9906d02f6173c05594b283e70e0c84187a10771069e0d380290b9e009a0e3c8171042420c3928312834f185c0148c87289215640b783490156069c0f9832109fa00ac0e38b0102f6121210ec819283507ce30b80292892321c1a480ab034e009c0f980871b9e051610a8c18810f02ac1a486d5073e03e49938caf0d061a1c31f86bb06ce051404341f38c2e00a4a248c87069202ac0d3816f09fa071c0bd85592ac607ca0d3c5590c2e05bc56b843d0a7e13f401581c7178a05ec0f987fb19ea1d5a030c3e31cc21564173861702de066c030856d09ca499c35181a70dc206ac1928816834f47e45e8406187c639843f187e521061d2c836847116f1009e2128061004e0b9c30b8c870336087473081a708b61e843d190830e96106c1668de51615106e166842306e230b20d3c42505ce185c643821d1cc2018401394490ab2066c1f18b790836069c21c906d09ca06ac23891f915b511c62ac8213044d116e1668023159d10e62ac81a70ada14fc10a8ada884b018430b8c87289210f4190853f043a116c6e784708643085457d421d8ace10e430b4061804e0b9c30b8c87033613f401580611cc2087419082cd03562b3c211c53d0ab21604192c21310ad06ae30b816f0e961d4c3d188232c4e4f4c19781aa86430b345d1421d9cc22de41908b76834f1fac3d4821c80c30b9c30b8c87289200ac3d88559033601840d3838f2836205c41090830e4a0c841898afe86431564ad0431383e6))) (q (ReplayFast.packedGroup 6 0x2064865806c806300c400e800728b600e44eb8b070a76051201cc031003a001ca2d8061012227743db80388123549c0034061800e516c5688031003a0184244800728b6015c27885712a621f8c841886f15890186003945b139900c6003801d00ae516c00f803102062c144eb8387295e04e45734031800e007402b84f128b600c44ed8039891219b2018c4f1090e0b4a00ec0570ab2001c018853f003a0d2c055947701223d0a00ec0311b9e026402b8031071a001c00e855903a2007c5c4803900c204047b440618e022e6a01cc0570062007c01c84e500c1026601880570a7e1564278856d0fc61f94841874b05e64aa2018c007003a516c00f803126f61c0404c8af106f22c1a04cc0570a7611eca334031800e516c56484f1013200c4073853d00ae1564a3088210f8e11ec2b540e7800e516c5684031800e516c00f809915ee0e3c0ef80308133001c00e945b003e0e64380854d0dde1a8c04c84f10de102660ef962e8123033c07d92a90e921d2c84187e503e215b4039c17b2525007600385670122009c04880ab000e0d2c02b945b003e0e642a6917300e633640b680e70a7e0e3404c81c109ca052400e40e781ce2bd4585813115d9039e073815305862b9a0b6c4fd0926072c62784b682a70b0c0d38ae881cf0b0c03e4091800e015c2ac809101ce12b45cc40e78a7e2332048d45b159e58dc56484870cd9015e0b685090122001c00f805706961844058826119b2110202bc0e700ae054c003945b033206a40e390cb10421c94a4c89de838f06a4073805702a610ac4f741a980ae054c003945b06f22b020a9c00728b6007c17c405782da14240488007003e0e64380854d0dde517435381a90c0a054c1a580d3016217e402b826082a7039c003945b01221c040a98aaf0856277a0b6c0e7000e516c00f816d0ee627a20b6c01f000e516c073816d03fe08140cc81c713de12240f34205800e549c04841c7a196071c41041ff81ce001ca2d847b155e1b044ef41e793de1b0456041c7800e516c0cc87c70aae06ae23d856e82db2ad45a3816d13c9039e003801f0356079c0568509208204dc073834b038e2c620f3c1ab003e079c5a381f386f22d7a0f3c00728b606ac00f81e709e2001ca2d81ab03320b7a0f3cab515820e1c27880308357001c048945b0e024decb1784e509e2011458e40918122001ca2d81ab157e08ec4f641ab83ce001ca2d8091059e272a0b6c4890d810246003945b003e024455f8b4d039e0e342ab8dcf16d60e6459190b113322d02048c00728b6007c2b381f326f60d2c04885090ae605b43838303073215341d381ab00e502460f980ab000e0d2ca2d801f0ace0c0c1d383ef00e633640728237012107ce003945b155e079e2ab84ac838f0de459240738156098412c85ed21f601cc8d4812e8357313cac286f2832f252c2b7415381ea007c4f280d909063bda0a2cab92a6205120a8c2651079051617f8ae682072bc45ff8a1d168e156416b406d95ee274c5788ab5091201b2008c0110395039e05680111f4d01160569041026e030c07b80450092070c9a4810281cb00b459d40e180fa00b45ff40998a7e15640e081c9029205ec9698274806318d41b9401d8ab20e742b64007803e001c00e809916562ec429d85590062281c241856f0fca1f0c40c9461178a03840b483b1019e14ec0e98d7f07a2167422c40e18132007421e8b2a8133001c00f816901c2139407285590a76026406c84830ade1f943e180e7099d026600e809901c203943da80f3a916133a072c0e1000e05a404c801d13ce036424184f105d6133c5a88b5909a61b5407983b081c3001c0b4801f0a76038406c84830ae21f943e180e509fa039e7438d7f0a6a0f442cd845881c314ec04c801d0f9a279a04cc01d000e007c2b3814502d241cc0f380e7013203840a882388133193438880991fb50516003816903ce039c07280e181c21aaa072c01d000e41cc29d80e50ada1f9440c941b028a2d620a8c0ad02d207a428483bd06ba0d841a686111932110466c94d528e243a2072c5550ab22d4a04cc63508ad01b62ac84a8803b0074072806d02a2133c1bf853b0ab20cc439a809882a314ec00e80e50ab201b400f8a05090645ba04cc53b0ab20cc49ae888f0f421e9c0bd90830f8e07d42b780fb2aa6097200ec0e500da001c00e80990a76007c0cb855902a61e9c3e3856f0ada11ec272815105b5054e9ae8099803e065c2ac8bbb044e420c836817b013208545da4151815a05a41de81c3065e054a072c06d0a76007c594801d134e2cd2070c1691afe02640f383d901c21bea036c06d099e00c400f85d7059614ec2ac82b30f421e9c84187c720da15bc0bd847b00422872036c031003e175c036409982d213f424981e903ce07140e1835f01c2024c0a84031899e001c0b484fd1afe079c02480e10d561bec25940238aaa13a423c401da0e6001e00380fb003a00c401180990a7e071c31080e50355071eacc874881cb521c31040238046001c07d80310a7e00746f687570e9630d468e847b0632522c3204023800e043400e8022806300740038ab70062275407d80e482eb14240e44031803a001c0868030826307440c4817480db0b2c4f2405d81f60dec0fa401d921e001c07d801f003a01742ac81f521061e8403689cf01cb14ec39b405d80ba) (q (ReplayFast.packedGroup 6 0x48ca928a98826319ac3844127800a160c60e4123800a4ed460e411f8dae1b6408f41118b921622025c04b1d8d02a61cd83492b6e081c054860705c2080a084cce3020f11942664103800a039457e8bfb001e040c60a402d84ca00b2081c0052b1e3072080c005180653445a540ed813e039a072c0e5276a03b400290331612568c61540ed800a066c601896b18122bcc2ad940b105220bc3a5875d16960e442a2829b124d039e0d0813681cb00149f1800e81c7095c1a64031806211842674031a0e6133c2818169092600c48d840e1877e23ca069c005143e1a244f540cb800a2ff43448b5a819300148b440b3800a2e4204cc005181e0cfc5fe4089800a042200dc01b020101f6002958080e700145fd8c1d16aa15049ce406b800a2f94a808b5480cf00140af405d866a1a6202bc0052061007600282ac800f1c0413b801c800b185c0038005011100d601a84ce80730e8407690ac805b42ac9be8816803b55bc9bd83690039008e118810d0cc611cc8208ce2802f07140e4809302b9001601c83b50009003600d8106800b00e40028efb20810016003802d0072011404c800d0202005c0028b48802f001c011802d0aae005c29f84e9281620bc3e3856b09022d340888b22805b00e40168559002e14fc82080c901f6033c0fa91e30c6d00b62908007005a008c01c80ad002e14fc0228099001a04045b1848100e60d2c58f402d804600e400385670e1e015c016807d00ba001403380c117f1019e2ac8659058e302ca3a8c0507460aba016c02300ae0174344803900ce00b40608c1680cf522c5f140578046015c03e806700ba032a033cb4d058e2d1202ec1f9002d008e01c80ad0046156402e8134804700e400380ad002e008c09b80cf01d2038c03380b3013204042908b4880cf14fc1eb86368047034c011806b000a19645a7402381a600e400b80c10a7e019c1c4853f2b46008c5b240d3800e570c0038039015a005c29f8057061608a40608b4880d700145a240578072005c29f80570182019e1148b5280af005c1c485528073005c01c806700d6015ca2483a70a7e039c5ae914517fd015e01c8067002e015c16a80d280d7019c01c801700d60014072853f01c2500c41489270e9603ec109406b80ce00e400b853f17d6500c417875d16ba08a4a4e80011bda308c27291d10aca124c172952c80af005c4878c10808f153425d8429096d00e601c8067000e015cae180170a7e066c002806b168e30044b18391008d01ae0f98379124e2e6c07d8f4280af019c02b8017000a01ac0818bf70cb23002081c6652af6304a035cb510cb22d7a02bc067002e001c002805700d62e2202bc0070c86034c29f82290712015c272855300ca30342a6806b09261354081872904120dd423440d3921e2d42033c4f10af6005a02bc53f000e155c2b687e30fca1fac412874b0f5218dc9ae80cf052a442c3cf940b00ce13f45a94017800e0f3c29d8057000e005c056813701d2038c04c8101041e410407d812701a604c409180b302ba0ef41a58ac682472beca05882f0eba07bc0bd812282632ad455b80b381663fca069c007002e015c05681310c2204e406990eb2c62326209cc007002e015c0569041026218442b3861908d63262098c057015a001c09b80e901c602640808aaf205a2b2a093c007024e249c55a8431155d049e2ab837f067e56a455d8aaf09d20a2c0358ac0824714240cf4107869205ac2934057800e005c01c80571572001457895ad10325184583806b1591040e32182a28073198c0868f4328a9005e00b8007072a00e42c680eb03ca0594097815901e701140d7403981e60de401c80170ace1c1c9bd8ad081e700e400b85670e0e4dec05e8347158d00e60038017278200e4a018001105620bc3c8875d157e37b408180fb05ba0cd4194822f08062bb48e881f680e7058c039846c807300e4079410189361032079c00727822afc00393c10a76120423684f109d22ae40608aba802f001c87a8017156e00e457f401782022afc079853b0ab20dfc19f8023002e2c2c27880c116090406079855704d903ce08080f3044a040e57a94d100562c2a080c03901e7048c55f40e789024d6a04cc0c9041e0682048c36f061101b61cc83b680c301f45ed400585ce0012022c0e3089100c62a7845e803f1594366401d874646b2003c01f003a001ca2d853b00c200c4022806d0ab2024418b957b1409024600e800728b600c403685590a760184022801f15aa273c2418196808b007c5708b35141e049c5dd4031800e516c022801d000e516c03080910a76007c0cd809900622eccabd8ad88063156423d856f0fca2064865801f00622b5204cc01d00c214ec4668bcc81232cb400f8b2915622cd423d85570625018600e800728b60184036809101e60972048c01d00c2001ca2d867700db007c5948ab108562782030c007003a14ec0488061015a142408391e5045201b2048c3990a9a1c04a9886ef26f61a9c35692ab04363df464e8fde80c301842ac801d00ae09bc5e5406d979e00b45d54061800e0074a2d8057165a0116284804480af13c429d847b08d9014e30d8fa8803b00740798056807314ec142401d80ae05cc00e40318a7e13c4029401d803a015c2ac800728b600c401c860b13ad00e6018853d0db6007402b8559000e516c00f81ab0fca) (ReplayFast.packedGroup 6 0x46648e781f7001e1c1c8e886b5286506261548349068e03fa044c089040d00a611782a9065e0a0416a802903120a2a140c323033e0aa41408153069248e2140c28103ed0ce6154834b03890c8e0fb800f05520a2c1918347074e1c1c0a990e72af6065a191c27503ee163c14542a98552067c191828b06720d0406d820725fe506c0fb434184ea0a2c332819686730aa40cf83a706050c8e0f782a9033e0a2c033815306460e9c70a9145032d0aa619c82a903de03f414542a986720aa40fb828b28a220a440c800d2836081a19cc92705150cde1a081528647015c0f7431f87324e3a0edc0bf06b6076a184c2570c350c067dc8fad080e3a120bcc66f02f10bb613093fd04b10bae85c941b04dd0b96342870685c707fc1a0820485b7043409942d98a92003a020c041026d0b46118826f1b9e072a163c2cb01650a461488584856318cc5e6429185d2013484340d982c61a940b640d781ae03640ae4287863e0702141c66b00ad08ee1cd829507be0a42119c0f906a60f3210ac549060d080e1588b0c83fb1744046416995fe05a4585418398fe00620b4c183003205a49da828a82d3060c9da81970452003c1728169194a0b441034169801e0eac3888153001e0b941c281d10ef205a4a3983250c9a081c79d80cf2836138c40f835905da0a0a0c1c19b09860eac0c98183066e07f455f8cff069e1aec7a641fd866e0a1a0fbc00f05c907be2ba82ea831b063410482c70611075e13c82c705e507563838d26831b0b0c166819883170b0c0fa41798cf6417a0b5c213001e08520aec15d0a422b6a0aed1af03dd056e97f909a817f053c77180be824b126456f4103916233cc10a863305d503be0ea852b0a62075c01286fb00ea136a070c70101de074c86680e1099d03be2a8800f250a37049ef40ed84da0a141cb80ef0616070485880ec81df09b4077821504ca0e1c17d828481df09b414290f501db543c0d540bf85ba053c93c40ad86720c8c03382de8153003c388409f816607d416681c4810f20a441789270e9601e63ae8124801b01e404f83cf020602fc056808701da36fc62b814d0bda184c05481350486003407940ed879e027c03c80ee810f02b404340e7a4aa498c95340bf815601e42c680ef013f02b40228017015a01140c686fb013e05e203cc04500f202fc0c686fb031603b205fc04500f202b400b4079822a02b41d5839507660da435d800f017a1c1c33580bf06ce0f3c022833502b604d407d810b01ce01e40f9800d055901e619a855f00f208ec18086f880f300340b5820303e201e40e3415b801e02ac138820303e2071c0ff815b00f315041c893bd00f102fe139900705b21e0c3e782d707f210bc7ff841308220fec749900d24ee4002056c00f079e02b41a3834b017d044e74d8eab07f63a8a056c3cf015a040c1a480ee811302b4089800f011205720e1c173055e127c145415d8ef2040a089c0ad194a0d241a380ef8406071c0f983710165032e3858692815b02b40c681b30316039a056c0ad008a13f40e180cb07e60572065c4fd0ec902b62b28045015a024c0558271242a06fc24d945f16da137417183f10d7102fe0e381f303e255ec0ff401789fa005a01bc35f26bd00562678015006e3d6405f86c31ec902fe2e88365278a3d6c2b0840900c7032c13b4037882a018a00ac13b006e136400a40638f56434c16d401580c6137c00a83571f3d00562ef806303fa00543b087ed0bce08cc05f829d022646540fb401580c6137c2db85df03fa44d469d933904e60dbc3ec87d70bc61fb405f8233244a0094077829d002a3af21b7c2db08120dbc7cd84e11f450dbe8d085d106ca3eac3738fb086af0d5c3b08d3b26723f5c9258ed286af177c03181fd0fda179c1199225017e0a740898f0c82a7054c5a64005800a10b207fc00501fd0a8600282a0801f00140074019800a00621a6c00508a10cfe002844a85df00141774331800a2a8a095c00502550c9e0028e0c864b0014aef4323800a5722190c00523a90c7e0028e548633001452c4317800a29d2189c00510b10c2e0028a18861300145d642ff800a2cfa17cc00515010bce0028bf485d7001451842e5800a30ba170c00516210b7e0028a2285b7001427b42d7800a123a16ac00518510b4e0028c2a856700145ad42af800a2af2156c00516950a6e0028b54851700145b34285800a27aa13cc005183909de0028c0e84eb001460d426f800a2eda136c005143d09760028a8a847700146014239800a2fea118c005181108a60028aa8844f00145224225800a2aaa111c005153908560028a0a842700145ea420f800a2cc2104c0051781081e0028bd2840b00145334203800a2e720ffc005171507e60028b8083eb00145ba41f3800a2c820f8c005174107be0028adc83cf001457e41df800a2c0a0e5c00515e5072600289d8838f001456641c5800a2e7a0e0c00513f906be0028b96835700144e241a9800a28ca0d3c00515d5067e0028bf2833300145f24197800a2c3a0b9c00516d105b60028c2482cb00145154163800a2ff20afc00517d105660028bc882a7054c63f8a8c82a700149da8c06828b08fc32f9350808f1ac4023413d8abe0cdc0bf84c50e320d5c19340c3818604b4ad2412784ce574c8564123800a3074093812309f2306209cc6910d1e111409e412396b2)))) (q (q (ReplayFast.packedGroup 6 0x21c177816500ce022401882230b4a1e84841944705650226035808702ca019c1d580991115021e0438159001e05b41c29397043a1e8a043c00d001e05b41c282b307560c8498283ad00d61e8c67f8819216a058a039c07902b1011e03180792876011c03982e7010e4f7403593b5003254941168c0c80e701e4031943b008e01cca688c0c80e701e40448062808f124c27c8073008e0226332806b27ba33fc5d94047977a2fdc1d1804680e732b43d084c326ba01ca043cbbd176640cc5e3406380c631fc3cf8019105e141c3ae84cf00024da42b0849306da05ec14882bd09b5018e03c815905de0b9c03182ef00fb00aca87822280f356b4a3a8819283601e42ba816c80f301e43a58d1d00d61b6c002936902f6133c2b084f901724f1203cc81928360b3c2ba8165001e05b2039d1af181901b6059833d03fd01ae26791af03bd017635f8dca80ab01ac02e805480d70bfcabd81a680bb0bfca2d8c7f05f101564c88198805f09bc7318316805b03b400a402ba8b6003400bc01500ce005c15781cb0d120b7419a879f124e079c41580fd0f22069c19483a71bb208bc1c394c302b9005e193801500ce005c156802d00560012016c3892156568c40b8023053500ae00b801500ce0ab41c483270cd6015c01187491279008e19a82dd104a1e3402e87950dee0ca417f826328c9005e493801500ce03f400b8f3f00c1005e00a8017000a19ac02b834d0732019c0118c7f04ba157c08086f9105220b4417874b0e461d749b4817b00563474137402b874e19ac0958cf901f6019c13394c3231a188c2f9865305320bbc2458601023a19fc0ff862d00aa08d4149821f0c2605f4aee821923e602d475b4023802a19ac02b83a72289005e07e806725fe1b6c85580610cca0bac039401586260724142801705ce00542a283910f3e31fc0434015802a008c00bc017002a0a140e4826d2a1e06ac1368285033600acabd81a8805702fc00e402381f206a200ac015002f0a1416f86650391005614281c9002e008c01581a918fe157c9fd89270356133c4158791002a0e2416e833505560bea015c1c9050a008c33583ec80470c4c0028545072231fc9ce8022802f0a140e4831306160e9c00b80050a8a0e4463f8dd9004732b43cf89270e9201e441740178cd60724142870706160e9c63f91450356133c00ac02b04d9001e1c2838f0411001601680190046005c0148015000a001c00b81150052008c00a80050c860a1c13382a2800b019c0ff81f5000a0e1c163802f00d601b40f9815103f101ae0e383990e02001419781f3184215343a4945d0dde420c3c6863f0d4e0ca49818ded043608bcaa481f8805f1c0407080bc802b008c00b802d005201f408a9073099e0054017889b278601ac32183a30cc613b41338245054e0ae2035c34b20e60cbc03582c51116069a017c643074607ec14b829504d2086412886fb04fe046a00ac4cf09860d2c08a834920e603d406480d70cc600bcaf681bf036606e405280b101c609441258ecd1d823afc7678ec5002a000203ec023002e00a4a128115015a41cc03e83a30c860224763804b052e04648ae8efe8113045426780ad20e601f40448d311136464c77f811d1cf20efcad24089822a198c276851f043245f415c8eff048e07b203ec11501ea035c7634023802e0454011807d067e08c203ec2790d1205ca011c17303e200b4112834b002e157c37c882f0eba008c98182f280470e9cab08e150462451417040178112005c0d4802d044a00a403e80d50b9e035413c802301b60b82011c34902ce008a06ac27905e6003415f821280fb022400b81a9005a089406a82d300fa0b8413c80db8cca05ca03ec27900fa05cc2af81d104620b7413c837f0df21e74414882b0f0e1e44194829f05e6036c10992cb1b250356044801704f208c41008172802f02240d4802d044a0354118801705a60cd4a088172802f022401682250352005c1a581f0802f05cc0e880d504620cd416e800d04260e1c2af86f90f3a20ac13182650f220bcc194832b074e08bc0bd82b5020a005a06ac00d20f60d9c0b9855f0df220a4417874b0eba037406a82d281bb05cc83d8367068e0e4c006911701f63d0c099816f269503561a383930426059c170838d01ba150c0f1814906d502260168029011202fe00781ab001e549c0e04089801e00b40d5800f05be41cc0e48665050900b663f8089001e0a14044802d18fe00a40c480d5032e0b1405f8067055902fe32183a30286082c05f82ae8287190c2768295034e033c0a141978c860e8c03381e70472073c1c4814f05ba02fc1058293052a098c0678750817f0b7419983890f2e55fc05f40d580ce065c16e819f0412079c1c381cf01aa053c0ed419f8596083a0c4c189041e0b2c14d419784720b2c13741898aa21354351829b28d2019c0a482ad0eb242842d2408998fe05ca016cc7f005200b43808172805b31fc0b9802921de00a4ae18c7f00520224a98802c81130e6400780ed04da072416e8333029e0e242a191390e9a1e24a8f402d841e0b0417f4029805208a463f828a80530ce401481ef05520cbc13a80670062222c0cb402986460aa40cf80890312054c0fb8029032e0e440e7802c83130aa41a481c480530624014945b0ef207a413a820706ba0d8415b82bf033d0626191818902a6) (q (ReplayFast.packedGroup 6 0xafc17f40ed86423e42074c3252ab5039600c850101c9039e3bb912881c72e4c4fb82c916f903861fc82d6811f0fe40474039882e00e206ec47f0071036e27a803881b3104c01c40d5882200e2069c3d300710206040803881a3102c01c40cd880e00e2064c405007102fe2008038817b0ffc01c40b987fa00e205bc3fb007102d620f8038815f180401c40a58c5a040a051c685087d00f6096803c812f17b40884095814a460a049c1d3030902461c58210810f047c1204085881e00e203ec2a103e901ee0bf84210a1e16fa037c12b0029008e15680730056083c1c3802300dd01ce387870b0cd6018a037c06f055a205c28790cb00e501be40b82ad00de0c6403986db21561c2ca2d82ae80e700140b9866b001e1c3c00a802b059e083a037c33505ba1be44158791065605ec405819b00de0cc400285dd004200e2011c825282e008a037c6db0d4a0e2c3858053851e143c28b80530dc1014619380510722151463f82ad2196014e011881680a30abca8781ca809b021401c40438bd6041c1fb4025814202540124041886601ba01fc1a303d63d3a01bc05301d2078402980e9007e00dc007940d28760c54110804c807f00dc1978053001e03a4a06943b039a0c5201bc05301d200dc01f8136806f014c0748037008604da01bc00f0746014c07493ad287650340208295006e0b6402880a300e60d5413d86e70afd0106074804080e700e430d8072809b01ec026823280f705dc02840739efe3e0c2088f8680b711f401c405380a604cc079800f00a60d8c05a856328764f749d682d90daa44a4a2b813709ca01fc03986e700b605240a0813f037614dc00c8467010e0cbc0d687430e96024403e80bd00f501f603e80be812310d41844087826e021c7638f7f089e3e0a043d1290376042c2b180870ca2485a043cd6707a901f633e825a80f705a43728b571906305a02dc00f28ae01cc373864505b202d42b193ad0daa016a039c053016a022a037c2550c35017e7db867d1f99014e00785630ca2003c16c805f2252042c15d812d0746014c04680b50daa01bc250846880df00e400782d90746438c04693ad022a09cc0398087060e49fc98a85ed00fa0c0473f83eb1ee1017e037800f0746014c046804505b244a409a807b00be4edc0498271015606d404880e7028d01ee007806f00a602d42b1943b27ba4eb405b807b0ca2006401c861b012d01ee05b8019026a01bc00782d90746014c87180b528764f749d680af007201ec04bc0c90172025a03dc00f275a0b64183807a819317f404b867901923c942088f228193054c0a791af02d102e67cc844d1f6902de00783a300a61ac4046406f801e0b641d1805328f60232029c00f27ba18b432280d100a602dc03780b90186003c9d6929500f61b54007856305b244a494a84a3007202d406484630a95032601c8601017f0c347da40b9801e02dc144943b07461b5409a810d01e60ea42d1407d832201f205bc00f05b215fc36a82d9001e4eb42b180b50c8a1b9c02d407ba4fe0334309405b8c5a034425f807b0a5a03cc02d4093812645c2029c00f05b215fc05c80f300a6003c9d68645016a0b6436a86e7097e14b405b40b980a602d416c806f0dce01ee24b84be80df515c007405b8456016a029c6d5001e0b649d680b50c8a0a3431680d10192006405f8149019e158ca1d804527ba0e8c894945709ca1b9c0b4854303ba1d3c3a687c50e8a034c03f80c3110e06b403d80390946110c05c845d08220fec06a81a1012a01bc02940d5a51a0cda03dc32f2c0601ec18a813f0635034e0a4854303ba1d3c3e280d10ac604d407981410a6e11a422180b908ba064432880388193017c89481bd03760bb409a861b01e657ec03940bf816a003c05ec2e90dce15f205cc54307ea077205bc25f00b502d61d1800f252a49740fe83da814b0b642a4802c80ab0154179408983b2005a043c0b7022501f673d84071f2501e619d95f280db01b410240738876106401c402d80ce00560168cff002900b601680d305bd00e62678087007246bc13b40398aea00e2035c66b000900e6159803918fe088a023c115002d00e60238039227d011e01c804680c71b6c0024047a6f606ba01cc039008e1c0c0078016808f00e403580470cd61c140028dcf00560562023c5750e0d00e626791af0072021c13b80290566011c0af8063001e0f740b6955f02b1018e0438277008e057c1d382b305de018c2a080730a520562039c16500ce1b6c06c818680c700e40024047808e059401c802900c60b040ac4063810e09dc159816505de1704ae0816c808f1de403982b2807333fc01c816300c6011c97f82b280c7021c13b82b30c6601f40ac404780720acc896816d001e018a01cc0a500f233fc01c941b2b7628749ee8bb28073205c67f8079014a02249c08047007219ac65689e9168e4f74a2186a50c9a12c47eb4079814a011c5178b5f27ba01e45e640a58112011c08a80a500c62d7a052c115014a56ec67f8063168d02963ff80cf102e207c3e283e50a2a4e82044d4310262011ea1880870e06011c5a84039807250c438180870c662ef49ee808700c62d4201cc62d01124f7405293810c5e0e8403281d3145e2d7ca578bed074e099c85985a3298600e418790f5287d0296043862f1825026633c8fd4811318bc15840878aea) (ReplayFast.packedGroup 6 0x172400180111eba00e40a9803b85e23eea01cc0950d3641f438440378c1a00a400885c90b8a18c4352826f24860c8438393928023093412b80030b92171c2e1860f1eba00ec01c801100fa34ec3b087ed226e01640218e9f1d1e00fc6898e47036e0a7473480372a9d010e30785c70006095c12685c91eba004401d85c300fa34ec3b0913700b2010c041802d00c9016674b8ff1202a016405784c3220a03f2008c039002217240018f5d04ae171c2e291b901023a5c8138f3500b63d3a040c039237200fc3078081010700dc0504081846e01960268018807f00e400885c90006095c2e3803b1eba170c2e28eab1d5e39b47398d3b05ee04ec3b38741006e010c04481548073172400182570b8e00ec7ae824d0b861834307859500ca00fc01c8eab006e010c01480150cde3ab42358e8c807300fc01c8ff5209234ec3b087ed0cae412c402904c807f019480f90231d2e3fc469d827d0ec21da43f6872f0cae40942358f1526c640a423b803e80cb019480f8e9701a24052032c065007202fc81b40659d3e02e475340118b92000c12b85c700763d7412685c30c1a183c0de8011003201f469d87610fda010c014850d0986020401b8015009a0b24032408180fa34ec3b091371d2e405404080ae80fb030c81140659d3e344c74740118956183c032801100063502008c60f0022095c09a8e8d0141016e0ce81168087171c2e282e9099d00de3078037000602141a48019068a170c02d832f00fa010c04180cf0c5e021a03ec0850b8a171c1748085014e50c4307803700060d142e285c3012a016c197860d008618bc106807d0126060409140a7806e0d142e285c3012a183438440878b8a170c04a81230b92171c041939901d6052441b8ac105d2080a042c60f0c1a00dc1a280650b8a170c04a805b00061724388905b1c5218bc19281d7191e390a01bc05b0c1e034c12b80030b92171c2e185c50c1a3d74042800f006e021c25e80bb0186029c31782308177003c8dc870706ed021e82c80bb010d00de042860d0b92000c7ae805b04ae171c2e185c50c1e052405e803720b202ee337915720b900de307860d0b8a170c2e3800304ae016c2e48f5d010a052405e800f006e0314317832504620bd405d40c580ca353c7558039209204d425581068177003c306832f010603ac06780330a86078c3a587530f46208cadd80bb038502f6007832f0186021c22984550c5e0c9405e823102e603ac17a803303c61d2c3d180bba27609e41a580ba810b021401b40a7814e0bdc05f8e6c817701ec00c403784ae000c2e1860f0176003c01b804384ae3aac0618039008500de2c885950d6e107401b85c708aa03f477a91a91fa102ee05d85910b2a1adc30687090006418a061d03b017e3aaa05ece65017e3ba205dc60d0c1e0d2c00c81930aea14343d683310e0e3d4a05bc6a50b5102162e385c505d1016e02d860f04ae000c2e3836d01f9016e306860f04ae171c2e280bd0269010e6a7806504ae416c02190488007171c2e185c50c1a183c2c8806500b600a406e81ef0006021422680d9016e353c7d580bb04ae3ad475c80438aee04d41218042817700a406e81ef089a02dc7d580bb05d249da05dcd4f01b202140328eb51d7206c42bb81090269000e30785c70186000c12b80ba8007183c2e380c30006093c05d400380b6183430780dd0b92170c2e380c30006171c2e1808a80073e6c7b681ef04b204b47c98f591e021794152814b0006037a061c05b0c1a183c06e81ef0b8e030c055801901b649dc2d88f968187183c306805b01ba07bc09a860f0c1a17142e3805b017b00a417483c8817739ec0668f9280b7183c02d40b38d3641f2050c5c70b8a133c1748014807b158c30685930b220284127803d01ee031406384750cd245fc15a40af87ce179474780bf1fe1024e3358092814f3cdc17b903c813718cc0a94087810e40f475780bf204d024e319831c80773d747e1803b1d2d021e043901b019a3a72043c0d901c501f6092863302b9006e00d807d1f3202dc7d4407d81aa03247c9407980fa02ca03ac00f002900ce03c815d002e003411382af00ea079c007803305c101e603a8079000a0b840078283002901e6aaf82ae80eb0abc03a815d008e0054007955f05c101d6015822718fe0aba034cc7f062d01861568c7f04b9015e3358015069a015c0cd82c901260bfa029c6a50716014a024c17f03360124198404b819e052410b823a80930cec0bd8049004202ba024c17b0cd6003c01081c301b60c12018c17f02e5007e07586c880373e947ca80bd1f69004603a80428017002c03c835300223e0a005c031022a08dc016804b00d2006c030800b0ac61aec1b680ef003e119c2f7865b0a8e021a00dc069009600b411b80310d76043c00d80492bd9006e053801b0135012635d83e90ac217d40c7823f00921bea034c02d0062012c11b80e70d75012e016823700624eec8d884ce802301a400c80bb002200b49d981211dfe030cae24011846e3a34008804a8177048449393ea80d3066c03c81030336571409080691dfd00c60188353006200640268101017639e2082cf83020704a473c4101806201e205dc115017600c62ba802d822a00b4018801681fb40a481f80bf1d61038e75280b71d5d018608a87d101c5015602a806081f3516c00c40f3841e))) (q (ReplayFast.packedGroup 6 0x460038011002f095c0114011803600fc01840078bfa0004014800b002a01d40118007002e00ec0088397005e094c00f8035058605aa01ac541069600641a2832f006a036c00585e1002900d60008029016e0b0c137402f80160004014807503e200143178cff001601d40f8800103fe56348e14011802e008c003802f005600cc005801500720e442a2801103e6081401a88171042420c3928df9188e03ec0274035806a1b8a008c0170046001c0178345006600e402880108073002c03a8038805f00cc017803a807307c4005807502e60d141a5823100f60892017c001005200e40c582c3068a0d2c017403b801601d40fc834500a900e60008029001601d40b582c305e5005e00380010052063400380010052002c03a81d70046001c19780010052005c3168039006635dc40b8825065a0664a29829a8073170c0058015074203ac01c931903c9005e03980011c9200a2003c0230016005401d801704a6001c6479408800f0004014800b00ea001c0b5803d059a048a01ec00b00ea001c0b9801700464b8c1a58231044a01ec019803f0ce1001e00b8023007a00fc1978007062e4dec0064007841e001c3389439006601ec1374007841e001c4338208807b00ec00080290c6200fc7ed401783e6002c03a81f100460cbc000803d28a220a440c803f006a35dc0198671002d00fe000800b00ea1c1a01ec00b0b9a005201dc5c30002002c03a803b05fa19243129463001900ee000800b00ea55f400640398002002c03a80150c8e09ac4384035801601d40f880010c5e00a2018c00100523f6c33d8fbe805b00040058015015203b2011c00d00430004005807502e1006e000800b00ea54ea002c001001601d434092968003003433580050016005400d802b099e0004010839320f60d1c1b38167006632c4414875728a237b432980fb1ebe16f2010c001003619ac002802100661514005800d005601d49ce82d08043516c00640018016003400d84cf0cd6001403a800106da0084156802323465762010c02b041e002c00a834702ce373c019401b801a060c33580050632014c1568cff0066373c107801b0d4607cc10b83450165006e19d866b000a002c00a925b286e208406d8725188e033c25a81f2802f002c00a80750e1a027c1d080eb0072049c808400d80e60032007c00b00ea1934192900e801b003400b8029001a0c8400c800f0a82006c0078385075a00ec3d086e3104a176200bc019002e006e63f829a802f0c840078385215236a2006c00b002a003400b801b005200b416680c10061006e0058015001a008400b8565001601d4385800f002a003438b801b005a00c4a0d8817104a1e7c0794031841e19942308032805b003c14d955f0411006e005801500ea198c09c9414802f002c03a870b002a003435d80170cd6418c00d8021801600542e780788037066c005801501563aec00d80d9016a033481a9065208a3f44004926a8037038498d808e802f002c00a80750d76003432683251fb1003e005801500ea048c0b980170462003c00284c5044a0034166816a802f002c03a812302e6005c3328032802f002c03a80050cd61c34002866b001601d400a8017044a32940744017800a002c03a8173002a048c018813d1c42075c11785cc8017011c005945b002e002c08a84cf27b2555c2a7928527b2045412490f71d1a008432e4017803233fc19d8061002e002c267856527b203c41f9801b028a1efc0388e8c8037002c2a792850292005c26783f30cd6001401f84e5095e13ec0d6801b0e8e17f440886a50d95002e005802d00ce0d3a005c00b007a011c08a80ad00ba010c04e8035088e55940d294688087045405680dd1f0500f608a802d00ce02b401e8355020900f608a802d00ce00640568043009a00f2021c02d00ce005c33586112bda010c50a80630196005a021c34f04c100f61a78e78802f0454037870f0e0e00f400b403f899e00fca2d84fb00c900fea2d81150086015c037807f007e006402695bf07d215941cb8161278a4e7c172815680af010c03f945b00320134adf861118fe07ca021c0f9009a1414a21403fa8d215441cb803d0dde1b6c08a857900d601ba01ed45b007a00643818701005231fc08a8056807b1c0c3808029059e01a4107403b90461ea440b90831bd2511c14d403981d60e842dc85f71b46079201bc0b102e900460158018801f0dfc1c582788007000c01c913e800717240018f5d007200442e185c50c1a01bc82d90612012003c13e803b0642003401b821280774e4c00e40398b86000c7db8011000617242e385c30b8a183401f8f5d00b200e4384841d042a022c04a80f5007a00ec7c1403d808600f47c1404381362ec201ec34301c900e604085c30c1a171400180590b9200440ca8397072a00f402d803901ae029201cc03d0c1a170c2e480110c1e000c02c85c5032a02041c980431eba00e416d807c807b18342e185c90022183c00180590b8a0654040839300860e541cb8f5d007203d401e91e500fb028c337807c8103170c008860d00b2171404687090072164c2c883b322fe0db40bc407da0ba0bc4802405b8e123d747798ee105e202cc02140598b8a170c02c403f807e170c2e2860d00b31c1c18f870e80871c2441a823c807300e400880031f0500fe2e385c511d100e630685c50b86) (q (ReplayFast.packedGroup 4 0xc444384013802605ec0078001005207e449d81f28027004c003839b0006002c00a82170ba60d14a2080248027001c00580450029003e006800b074e01d400081d4800f000c0008029001601d4192864d00bd001600680f9003200040058075001a4b3c019800d001600ac03a80050426083cabd826e800b001400582ad00ea08c4019800102b600a2002c033001a000c00080290016005416e8335000a151431886a50122082c00380ab06960982003c0332af607ca002c00b00ea07c40068005074e00041a58302800b0034005800100ea009c005807500aa00ac000818b0051000e0018005000e09340104003800a001c1268003005900260248f46800f000400580750e0e00142f68003000e000404b9113252e00241a8839327064de2004c00127264d54171800e800f000c000800b002a001c004806d01523e42004c007000a17b40008615029a027a003c009000e000400285ed012e4a5c6ea809e8013000407f400786aa000e002846f000217b400380030c26002c00a824d0012479487d400980ee00da003c00d00160054002802b08de17b4ac491f1025e004c0048436800b001c002800d002e000430d8021008210d41dd931909790016000800d000a004601f801c800b004400680170002002c03a81d5000a323a00bc017000d) (ReplayFast.packedGroup 2 0xaea003400180010021000e003800b002a405c0028001001600540548005000200a4019800f000e000c00580750132075c07f8d0f00961cf2002c001001601d400981d500420ebc00b8005000200a400580090029005e010800b002a01d400081d506d2001c1cd80eb03ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40748 : (runProg 6 (evenMask 217) (s40748,get4 s40748 0) p40748).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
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
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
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
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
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
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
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
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h24 h27 h38 h60 h63 h64 h79 h80 h88 h91 h102 h103 h104 h106 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u27 Z1566 27) 29) 63)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u63 (R u60 (R u27 Z3006 27) 60) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s40748 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3824,(R Z7703 u59 59),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4797 u20 20),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1822,Z5615,Z1822,Z1822⟩,⟨(R u60 Z2645 60),Z6586,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z150,Z4072,Z150,Z150⟩,⟨Z1114,Z4974,Z1114,Z1114⟩,⟨(R u38 Z2044 38),Z6048,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2867,(R (R Z6786 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z321,(R Z4256 u20 20),Z321,Z321⟩,⟨Z1333,Z5146,Z1333,Z1333⟩,⟨Z2275,Z6220,Z2275,Z2275⟩,⟨Z3305,(R (R Z7072 u16 16) u80 80),Z3305,Z3305⟩⟩,⟨⟨Z519,Z4535,Z519,Z519⟩,⟨(R u29 Z1502 29),(R Z5335 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6392,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3547,(R (R Z7435 u16 16) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,(R Z7742 u104 104),(R u65 Z31 65)⟩,⟨Z926,Z4849,Z926,Z926⟩,⟨Z1838,Z5774,Z1838,Z1838⟩,⟨(R u113 Z2708 113),(R Z6618 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z179,Z4116,Z179,Z179⟩,⟨(R u24 Z1151 24),Z5019,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u106 Z2165 106),Z6086,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2942,Z6849,Z2942,Z2942⟩⟩,⟨⟨(R u24 Z363 24),Z4316,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1358,(R (R Z5203 u20 20) u79 79),Z1358,Z1358⟩,⟨(R u109 Z2316 109),Z6278,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3333,(R (R Z7191 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z573,Z4686,Z573,Z573⟩,⟨(R u93 Z1534 93),(R Z5410 u20 20),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2514 113),Z6432,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3614,(R (R (R Z7451 u16 16) u59 59) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3984 u79 79),(R (R Z7775 u64 64) u104 104),(R u65 Z64 65)⟩,⟨(R Z986 u91 91),Z4910,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R Z1870 u104 104),Z5976,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2773,Z6660,Z2773,Z2773⟩⟩,⟨⟨(R u1 Z195 1),Z4167,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1204 24),(R Z5071 u79 79),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u106 Z2188 106),Z6134,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R (R Z3051 u91 91) u127 127),(R (R Z6917 u16 16) u80 80),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4364,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1429 60),(R Z5231 u79 79),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 (R u38 Z2337 38) 45),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,⟨Z3417,(R (R (R Z7299 u16 16) u80 80) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R Z612 u80 80),Z4741,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5459,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2532 49),Z6520,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3671,(R (R Z7468 u16 16) u80 80),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4036,(R (R Z7816 u64 64) u104 104),(R u1 Z101 1)⟩,⟨(R Z1041 u88 88),(R Z4939 u20 20),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u38 Z1950 38),Z6012,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2820,(R (R Z6716 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z275,(R Z4202 u79 79),Z275,Z275⟩,⟨(R u93 Z1287 93),Z5100,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2240,(R (R Z6176 u16 16) u80 80),Z2240,Z2240⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z6984 u104 104),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u106 Z492 106),Z4428,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u93 Z1486 93),(R Z5298 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2409 109),Z6350,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3488,(R (R Z7406 u16 16) u80 80),Z3488,Z3488⟩⟩,⟨⟨(R Z695 u16 16),(R Z4769 u79 79),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1787 u39 39),Z5532,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2587 49),Z6554,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3756,(R (R (R Z7486 u16 16) u59 59) u80 80),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R (R Z7711 u64 64) u104 104),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4803,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1826,Z5645,Z1826,Z1826⟩,⟨Z2664,(R Z6594 u59 59),Z2664,Z2664⟩⟩,⟨⟨Z163,Z4083,Z163,Z163⟩,⟨Z1131,Z4981,Z1131,Z1131⟩,⟨Z2048,Z6060,Z2048,Z2048⟩,⟨(R Z2887 u104 104),(R (R (R Z6791 u16 16) u59 59) u80 80),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z332,(R Z4270 u20 20),Z332,Z332⟩,⟨Z1342,Z5178,Z1342,Z1342⟩,⟨(R u106 Z2283 106),(R (R Z6236 u16 16) u80 80),(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨(R (R Z3312 u124 124) u127 127),(R (R Z7077 u16 16) u80 80),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u27 Z531 27),Z4546,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u29 Z1506 29),(R Z5342 u20 20),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2493 49),Z6408,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3566,(R (R Z7439 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R (R Z7746 u59 59) u104 104),(R u1 Z36 1)⟩,⟨Z932,Z4862,Z932,Z932⟩,⟨Z1852,Z5853,Z1852,Z1852⟩,⟨(R u113 Z2720 113),(R (R Z6626 u64 64) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z183,(R Z4126 u20 20),Z183,Z183⟩,⟨(R u24 Z1158 24),Z5047,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u106 Z2174 106),(R Z6094 u59 59),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2979,(R Z6857 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u24 Z372 24),Z4326,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R (R (R u27 Z1382 27) u31 31) u59 59),(R Z5209 u79 79),(R (R (R u27 Z1382 27) u31 31) u59 59),(R (R (R u27 Z1382 27) u31 31) u59 59)⟩,⟨(R u109 Z2320 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3351,(R (R Z7198 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z585,Z4702,Z585,Z585⟩,⟨(R (R (R Z1604 u79 79) u91 91) u127 127),Z5421,(R (R (R Z1604 u79 79) u91 91) u127 127),(R (R (R Z1604 u79 79) u91 91) u127 127)⟩,⟨(R u113 Z2518 113),Z6440,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3619,(R (R Z7455 u16 16) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3992,(R Z7798 u104 104),(R u65 Z68 65)⟩,⟨Z1019,Z4919,Z1019,Z1019⟩,⟨(R u38 Z1934 38),Z5988,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2782,Z6674,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z232 65),Z4172,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1211 24),(R Z5078 u20 20),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2211,Z6144,Z2211,Z2211⟩,⟨(R u60 Z3072 60),(R (R Z6936 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z459,Z4382,Z459,Z459⟩,⟨Z1453,(R Z5241 u79 79),Z1453,Z1453⟩,⟨(R u109 Z2358 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3451,Z7323,Z3451,Z3451⟩⟩,⟨⟨(R Z616 u80 80),Z4749,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5468,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2552 113),(R Z6530 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3679,(R (R (R Z7472 u16 16) u59 59) u80 80),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4052,(R (R Z7852 u59 59) u64 64),(R u65 Z115 65)⟩,⟨(R u93 Z1076 93),(R Z4948 u20 20),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2021 103),Z6020,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2835 u127 127),(R Z6740 u104 104),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z285,(R Z4214 u79 79),Z285,Z285⟩,⟨Z1310,Z5109,Z1310,Z1310⟩,⟨(R u60 Z2248 60),Z6184,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3196,(R Z7001 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u106 Z498 106),Z4446,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u93 Z1490 93),(R Z5305 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2446,Z6364,Z2446,Z2446⟩,⟨Z3495,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3495,Z3495⟩⟩,⟨⟨(R Z720 u80 80),(R Z4774 u79 79),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u103 Z1796 103),Z5546,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2603 113),(R Z6562 u59 59),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3763,(R Z7500 u64 64),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,(R Z7729 u64 64),(R u65 Z23 65)⟩,⟨(R Z906 u20 20),Z4813,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1830,Z5713,Z1830,Z1830⟩,⟨Z2673,(R Z6602 u104 104),Z2673,Z2673⟩⟩,⟨⟨(R Z167 u20 20),Z4101,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z1142 u88 88),Z5002,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z2096 45),Z6068,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6817 u64 64),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4292 u20 20),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1347,Z5185,Z1347,Z1347⟩,⟨(R u45 Z2298 45),Z6256,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3316 u124 124),(R (R (R Z7081 u16 16) u64 64) u80 80),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R Z560 u79 79),Z4572,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1510 29),(R Z5368 u20 20),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2506 113),Z6416,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3575,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,Z7750,(R u1 Z40 1)⟩,⟨(R u27 Z953 27),Z4894,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨Z1859,Z5954,Z1859,Z1859⟩,⟨Z2749,Z6636,Z2749,Z2749⟩⟩,⟨⟨Z187,Z4136,Z187,Z187⟩,⟨Z1192,(R Z5058 u79 79),Z1192,Z1192⟩,⟨(R u106 Z2178 106),(R (R Z6110 u16 16) u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u106 Z2991 106),(R (R Z6861 u59 59) u104 104),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4332,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u27 Z1414 27),(R Z5217 u79 79),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u109 Z2324 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3359,Z7245,Z3359,Z3359⟩⟩,⟨⟨Z594,Z4716,Z594,Z594⟩,⟨Z1645,Z5432,Z1645,Z1645⟩,⟨(R u49 Z2523 49),Z6494,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3635,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z87,Z4006,(R Z7803 u104 104),Z87⟩,⟨Z1029,(R Z4924 u79 79),Z1029,Z1029⟩,⟨(R u38 Z1940 38),Z5996,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R Z2786 u102 102),Z6690,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z255,Z4184,Z255,Z255⟩,⟨(R u24 Z1221 24),(R Z5086 u20 20),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2223,Z6152,Z2223,Z2223⟩,⟨(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R Z6941 u16 16) u80 80),(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z482 u42 42),Z4404,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R (R Z1463 u91 91) u124 124),(R Z5258 u79 79),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u109 Z2365 109),(R (R Z6332 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3456,(R (R Z7376 u64 64) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4754,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1712,Z5497,Z1712,Z1712⟩,⟨(R u113 Z2556 113),(R Z6538 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3718,(R (R Z7476 u16 16) u80 80),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4058 u20 20),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1091,Z4955,Z1091,Z1091⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6028 u64 64),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2846,Z6770,Z2846,Z2846⟩⟩,⟨⟨(R Z295 u102 102),(R Z4235 u79 79),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1322,Z5117,Z1322,Z1322⟩,⟨(R u60 Z2259 60),Z6196,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3208,(R Z7012 u104 104),Z3208,Z3208⟩⟩,⟨⟨Z502,Z4452,Z502,Z502⟩,⟨(R u93 Z1494 93),(R Z5316 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6376,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3501,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R Z746 u16 16),(R Z4784 u20 20),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u103 Z1808 103),Z5575,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2613 113),(R Z6570 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3794,(R Z7589 u104 104),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3874,Z7735,(R u65 Z27 65)⟩,⟨Z921,Z4821,Z921,Z921⟩,⟨Z1834,Z5741,Z1834,Z1834⟩,⟨(R Z2678 u124 124),(R Z6610 u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z175,Z4106,Z175,Z175⟩,⟨Z1146,Z5010,Z1146,Z1146⟩,⟨(R u109 Z2121 109),Z6078,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2928 113),Z6841,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4300 u20 20),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1354,(R (R Z5195 u20 20) u79 79),Z1354,Z1354⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6264 u104 104),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3320,(R Z7148 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R (R Z564 u79 79) u91 91),Z4584,(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,⟨(R u93 Z1530 93),(R Z5378 u20 20),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2510 113),Z6424,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3593,(R (R Z7447 u16 16) u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3975,(R Z7770 u104 104),(R u1 Z44 1)⟩,⟨Z972,(R Z4905 u20 20),Z972,Z972⟩,⟨(R Z1866 u104 104),Z5964,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2762,(R Z6648 u59 59),Z2762,Z2762⟩⟩,⟨⟨Z191,Z4150,Z191,Z191⟩,⟨(R Z1197 u88 88),(R Z5063 u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u106 Z2184 106),Z6118,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),(R Z6877 u64 64),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z406,Z4352,Z406,Z406⟩,⟨(R u60 (R u27 Z1420 27) 60),(R Z5224 u79 79),(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨Z2329,(R (R Z6313 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3385,(R (R Z7271 u64 64) u104 104),Z3385,Z3385⟩⟩,⟨⟨Z605,Z4736,Z605,Z605⟩,⟨(R (R Z1656 u80 80) u88 88),Z5439,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),(R Z6504 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3644,(R (R (R Z7464 u16 16) u80 80) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4029,(R Z7809 u104 104),(R u1 Z91 1)⟩,⟨(R Z1036 u88 88),(R Z4932 u79 79),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u38 Z1946 38),Z6004,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R Z2810 u39 39),(R Z6698 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4195 u79 79),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u24 (R Z1227 u20 20) 24),Z5092,(R u24 (R Z1227 u20 20) 24),(R u24 (R Z1227 u20 20) 24)⟩,⟨Z2236,(R Z6162 u59 59),Z2236,Z2236⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6948,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z486,Z4408,Z486,Z486⟩,⟨(R u29 Z1477 29),(R Z5266 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2386 45),(R (R (R Z6342 u16 16) u59 59) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3463,(R (R Z7401 u16 16) u80 80),Z3463,Z3463⟩⟩,⟨⟨Z671,Z4763,Z671,Z671⟩,⟨(R u106 Z1753 106),Z5511,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2575,Z6546,Z2575,Z2575⟩,⟨Z3726,(R (R (R Z7481 u16 16) u59 59) u80 80),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4064,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1099 24),Z4964,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u103 Z2029 103),Z6038,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u24 Z2853 24),(R (R Z6782 u16 16) u80 80),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4246 u79 79),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1328,Z5138,Z1328,Z1328⟩,⟨(R u106 Z2269 106),Z6208,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),Z7017,(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z506,Z4514,Z506,Z506⟩,⟨(R u93 Z1498 93),(R Z5325 u20 20),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2482 u104 104),Z6384,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3528,(R (R Z7420 u16 16) u80 80),Z3528,Z3528⟩⟩,⟨⟨Z830,(R Z4789 u20 20),Z830,Z830⟩,⟨Z1818,Z5602,Z1818,Z1818⟩,⟨(R u113 Z2617 113),Z6578,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3813,(R Z7608 u104 104),Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3825,(R Z7707 u104 104),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4799,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1823,Z5638,Z1823,Z1823⟩,⟨(R Z2651 u20 20),Z6588,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z152,Z4078,Z152,Z152⟩,⟨Z1120,Z4975,Z1120,Z1120⟩,⟨(R u38 Z2045 38),Z6050,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2868,(R (R Z6787 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R Z323 u39 39),(R Z4258 u20 20),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1335,Z5152,Z1335,Z1335⟩,⟨Z2277,Z6224,Z2277,Z2277⟩,⟨Z3306,(R (R Z7073 u16 16) u80 80),Z3306,Z3306⟩⟩,⟨⟨(R u27 Z522 27),Z4536,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u29 Z1503 29),(R Z5336 u20 20),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6394 u59 59),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3550,(R (R (R Z7436 u16 16) u80 80) u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R Z7743 u104 104),(R u65 Z32 65)⟩,⟨Z927,Z4854,Z927,Z927⟩,⟨Z1846,Z5775,Z1846,Z1846⟩,⟨(R u113 Z2713 113),(R Z6620 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z180,(R Z4122 u79 79),Z180,Z180⟩,⟨(R u24 Z1152 24),Z5042,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u106 Z2166 106),Z6088,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2946,Z6851,Z2946,Z2946⟩⟩,⟨⟨(R u24 Z365 24),Z4317,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1359,(R (R Z5204 u20 20) u79 79),Z1359,Z1359⟩,⟨(R u109 Z2317 109),Z6280,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3335,(R (R Z7192 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z574,Z4688,Z574,Z574⟩,⟨(R u93 Z1535 93),(R Z5413 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2515 113),Z6434,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3615,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3986 u20 20),(R Z7781 u64 64),(R u65 Z65 65)⟩,⟨(R Z988 u91 91),Z4911,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1871,Z5978,Z1871,Z1871⟩,⟨Z2775,Z6662,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z221 65),Z4168,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1205 24),(R Z5073 u20 20),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2189,(R Z6138 u104 104),Z2189,Z2189⟩,⟨(R u60 Z3066 60),(R (R Z6932 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4370,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1432 60),(R Z5233 u79 79),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 (R u38 Z2338 38) 45),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,⟨Z3433,(R (R Z7303 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨(R Z613 u80 80),Z4745,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5460,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2549 113),Z6524,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3672,(R (R Z7469 u16 16) u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4042,(R (R (R Z7817 u59 59) u64 64) u104 104),(R u1 Z102 1)⟩,⟨Z1042,(R Z4941 u20 20),Z1042,Z1042⟩,⟨(R u103 Z2015 103),Z6014,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2823 103),Z6720,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z276,(R Z4204 u79 79),Z276,Z276⟩,⟨(R u93 Z1299 93),Z5102,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2241,Z6178,Z2241,Z2241⟩,⟨(R (R Z3182 u61 61) u64 64),Z6987,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u106 Z495 106),Z4429,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1487 93),(R Z5299 u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6352,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3489,(R (R Z7407 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨Z696,(R Z4770 u79 79),Z696,Z696⟩,⟨(R Z1788 u39 39),Z5536,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2588 49),Z6556,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3758,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R Z7716 u59 59),(R u65 Z20 65)⟩,⟨Z883,Z4808,Z883,Z883⟩,⟨Z1827,Z5648,Z1827,Z1827⟩,⟨Z2666,(R Z6596 u59 59),Z2666,Z2666⟩⟩,⟨⟨(R Z164 u20 20),Z4084,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1139,Z4986,Z1139,Z1139⟩,⟨Z2049,Z6062,Z2049,Z2049⟩,⟨(R Z2888 u88 88),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4274 u20 20),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1343,Z5179,Z1343,Z1343⟩,⟨Z2286,Z6238,Z2286,Z2286⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7078 u16 16) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z542,Z4547,Z542,Z542⟩,⟨(R u29 Z1507 29),(R Z5347 u20 20),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2494 49),Z6410,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3569,(R (R Z7440 u16 16) u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,(R (R Z7747 u64 64) u104 104),(R u1 Z37 1)⟩,⟨Z933,Z4863,Z933,Z933⟩,⟨Z1853,Z5855,Z1853,Z1853⟩,⟨Z2731,(R (R Z6628 u64 64) u104 104),Z2731,Z2731⟩⟩,⟨⟨Z184,Z4130,Z184,Z184⟩,⟨Z1160,Z5049,Z1160,Z1160⟩,⟨(R u106 Z2175 106),(R Z6096 u59 59),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u106 Z2982 106),(R Z6858 u104 104),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R Z375 u16 16),Z4328,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R (R u27 Z1383 27) u31 31) u59 59),(R Z5211 u79 79),(R (R (R u27 Z1383 27) u31 31) u59 59),(R (R (R u27 Z1383 27) u31 31) u59 59)⟩,⟨(R u109 Z2321 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3352,(R (R Z7199 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R Z588 u16 16),Z4703,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1606,Z5425,Z1606,Z1606⟩,⟨(R u113 Z2519 113),(R Z6442 u59 59),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3620,(R (R Z7456 u16 16) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3994,(R Z7799 u104 104),(R u65 Z69 65)⟩,⟨Z1023,(R (R Z4921 u20 20) u79 79),Z1023,Z1023⟩,⟨(R u38 Z1935 38),Z5990,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R Z2783 u102 102),Z6676,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u65 Z233 65),Z4174,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1215 24),(R Z5082 u20 20),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R Z2212 u59 59),Z6146,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R (R Z6938 u16 16) u80 80) u104 104),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨Z460,Z4384,Z460,Z460⟩,⟨Z1456,(R Z5242 u79 79),Z1456,Z1456⟩,⟨(R u109 Z2359 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3452,(R Z7330 u59 59),Z3452,Z3452⟩⟩,⟨⟨(R Z617 u80 80),(R Z4751 u79 79),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5469,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2553 113),(R Z6532 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3689,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4054 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1077 93),(R Z4950 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2022 103),(R Z6022 u59 59),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2840,(R (R Z6749 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z287,(R Z4216 u79 79),Z287,Z287⟩,⟨Z1311,Z5110,Z1311,Z1311⟩,⟨(R u60 Z2250 60),Z6190,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3198,(R Z7009 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z499,Z4449,Z499,Z499⟩,⟨(R u93 Z1491 93),(R Z5308 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2456 u64 64),Z6366,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3496,(R (R Z7412 u16 16) u80 80),Z3496,Z3496⟩⟩,⟨⟨(R Z721 u80 80),(R Z4779 u79 79),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u103 Z1797 103),Z5547,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2604 113),(R Z6564 u59 59),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3764,(R Z7520 u59 59),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R Z7730 u59 59),(R u65 Z24 65)⟩,⟨(R Z907 u20 20),Z4815,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1831,Z5715,Z1831,Z1831⟩,⟨(R Z2675 u124 124),(R Z6604 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z172,Z4102,Z172,Z172⟩,⟨(R Z1143 u88 88),Z5006,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6070 u104 104),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6837 u59 59),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R Z347 u79 79),(R Z4294 u20 20),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1348,Z5188,Z1348,Z1348⟩,⟨(R u45 Z2299 45),Z6258,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3317,(R Z7127 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R (R Z561 u79 79) u91 91),Z4574,(R (R Z561 u79 79) u91 91),(R (R Z561 u79 79) u91 91)⟩,⟨(R u93 Z1527 93),(R Z5369 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2507 113),(R Z6418 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3579,(R (R Z7444 u16 16) u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3931,(R Z7753 u64 64),(R u1 Z41 1)⟩,⟨(R Z959 u20 20),Z4896,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1860,Z5956,Z1860,Z1860⟩,⟨(R u38 Z2750 38),Z6638,(R u38 Z2750 38),(R u38 Z2750 38)⟩⟩,⟨⟨Z188,Z4138,Z188,Z188⟩,⟨Z1193,(R Z5059 u79 79),Z1193,Z1193⟩,⟨(R u106 Z2180 106),(R (R Z6112 u16 16) u80 80),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u106 Z2992 106),(R (R Z6862 u64 64) u104 104),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4346,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u27 Z1416 27),(R Z5218 u79 79),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u109 Z2325 109),(R (R Z6308 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3373,(R Z7246 u59 59),Z3373,Z3373⟩⟩,⟨⟨Z599,Z4733,Z599,Z599⟩,⟨(R (R Z1653 u80 80) u88 88),Z5433,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2524 49),Z6496,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3639,(R (R (R Z7461 u16 16) u80 80) u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z88,Z4008,(R Z7804 u104 104),Z88⟩,⟨Z1030,(R Z4926 u79 79),Z1030,Z1030⟩,⟨(R u38 Z1941 38),(R Z5998 u104 104),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2787,Z6692,Z2787,Z2787⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z4190 u20 20) u79 79),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u24 (R Z1223 u20 20) 24),Z5088,(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨Z2224,Z6154,Z2224,Z2224⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z6943 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z483 u42 42),Z4405,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R (R Z1464 u91 91) u124 124),(R Z5262 u79 79),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨Z2382,(R (R Z6334 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3458,(R Z7382 u64 64),Z3458,Z3458⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4755,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u38 Z1725 38),Z5499,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u113 Z2557 113),(R Z6540 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3719,(R (R (R Z7477 u16 16) u59 59) u80 80),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4061,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,Z4956,Z1095,Z1095⟩,⟨(R (R u103 Z2026 103) u104 104),Z6030,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u24 Z2847 24),(R Z6771 u104 104),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4236 u79 79),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1323,Z5122,Z1323,Z1323⟩,⟨(R u60 Z2261 60),(R Z6202 u104 104),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3209,(R Z7013 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u106 Z503 106),Z4454,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1495 93),(R Z5317 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6378,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3503,(R (R Z7416 u16 16) u80 80),Z3503,Z3503⟩⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R Z4785 u20 20),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u103 Z1809 103),Z5577,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2614 113),(R Z6572 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3795,Z7590,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3875,Z7738,(R u65 Z28 65)⟩,⟨Z922,Z4822,Z922,Z922⟩,⟨Z1835,Z5743,Z1835,Z1835⟩,⟨(R Z2679 u124 124),(R Z6612 u104 104),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z176,Z4108,Z176,Z176⟩,⟨(R Z1147 u88 88),Z5015,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2122 109),Z6080,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),Z6843,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z357,(R Z4306 u20 20),Z357,Z357⟩,⟨Z1355,(R (R Z5197 u20 20) u79 79),Z1355,Z1355⟩,⟨(R u109 Z2313 109),Z6266,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3321,(R (R Z7172 u59 59) u64 64),Z3321,Z3321⟩⟩,⟨⟨Z565,Z4675,Z565,Z565⟩,⟨(R u93 Z1531 93),(R Z5380 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2511 113),Z6426,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3595,(R (R Z7448 u16 16) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3976,(R Z7771 u104 104),(R u1 Z45 1)⟩,⟨(R Z983 u91 91),Z4906,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R Z1867 u104 104),(R (R Z5970 u16 16) u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2764,Z6654,Z2764,Z2764⟩⟩,⟨⟨Z192,Z4151,Z192,Z192⟩,⟨(R Z1198 u88 88),(R Z5067 u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u106 Z2185 106),Z6128,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R Z6883 u59 59) u64 64),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4354,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 (R u27 Z1423 27) 60),(R Z5225 u79 79),(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,⟨(R u45 (R u38 Z2331 38) 45),(R (R Z6314 u16 16) u80 80),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨Z3395,(R Z7286 u64 64),Z3395,Z3395⟩⟩,⟨⟨Z606,Z4737,Z606,Z606⟩,⟨(R (R Z1657 u80 80) u88 88),Z5441,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2529 49),Z6508,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3645,(R (R (R Z7465 u16 16) u80 80) u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4032,(R (R Z7811 u64 64) u104 104),(R u1 Z92 1)⟩,⟨(R Z1037 u88 88),(R Z4933 u79 79),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u38 Z1947 38),Z6006,(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R u103 Z2816 103),(R Z6704 u59 59),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u38 Z265 38),(R Z4196 u79 79),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1254,Z5096,Z1254,Z1254⟩,⟨Z2237,(R Z6164 u59 59),Z2237,Z2237⟩,⟨Z3158,(R Z6951 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z488,Z4414,Z488,Z488⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),(R Z5272 u79 79),(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R (R Z6344 u16 16) u59 59) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3464,(R (R Z7402 u16 16) u80 80),Z3464,Z3464⟩⟩,⟨⟨(R Z692 u16 16),Z4764,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1761 u102 102),Z5516,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2576 49),Z6548,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3733,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4065,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1107 24),Z4966,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u38 Z2041 38),(R (R Z6042 u16 16) u80 80),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u24 Z2856 24),(R (R Z6783 u16 16) u80 80),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z300,(R Z4247 u79 79),Z300,Z300⟩,⟨Z1329,Z5142,Z1329,Z1329⟩,⟨(R u106 Z2270 106),Z6210,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z7053 u16 16) u80 80),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z512,Z4516,Z512,Z512⟩,⟨(R u93 Z1499 93),(R Z5327 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6386,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3531,(R (R (R Z7421 u16 16) u59 59) u80 80),Z3531,Z3531⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4793 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1819,Z5603,Z1819,Z1819⟩,⟨Z2626,Z6580,Z2626,Z2626⟩,⟨Z3818,(R Z7630 u59 59),Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R Z7708 u104 104),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4800,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1824,Z5639,Z1824,Z1824⟩,⟨Z2660,Z6590,Z2660,Z2660⟩⟩,⟨⟨Z159,Z4080,Z159,Z159⟩,⟨Z1127,Z4977,Z1127,Z1127⟩,⟨(R u38 Z2046 38),Z6052,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2871,(R (R Z6789 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z329,(R Z4260 u20 20),Z329,Z329⟩,⟨Z1336,Z5153,Z1336,Z1336⟩,⟨(R u106 Z2279 106),(R Z6228 u59 59),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3310,(R (R (R Z7074 u16 16) u80 80) u104 104),Z3310,Z3310⟩⟩,⟨⟨(R u27 Z524 27),Z4537,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u29 Z1504 29),(R Z5338 u20 20),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2490 49),(R Z6396 u59 59),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3563,(R (R Z7437 u16 16) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R Z7744 u104 104),(R u65 Z34 65)⟩,⟨Z930,Z4855,Z930,Z930⟩,⟨Z1847,Z5781,Z1847,Z1847⟩,⟨(R u113 Z2714 113),(R (R Z6622 u59 59) u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z181,(R Z4123 u79 79),Z181,Z181⟩,⟨(R u24 Z1154 24),Z5043,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u106 Z2171 106),Z6090,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u60 Z2959 60),Z6853,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z366,Z4318,Z366,Z366⟩,⟨(R u27 Z1368 27),(R (R Z5206 u20 20) u79 79),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u109 Z2318 109),Z6284,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3337,(R (R (R Z7194 u16 16) u80 80) u104 104),Z3337,Z3337⟩⟩,⟨⟨Z579,Z4694,Z579,Z579⟩,⟨(R u93 Z1536 93),Z5418,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2516 113),Z6436,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3616,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3990,(R (R Z7796 u59 59) u64 64),(R u65 Z66 65)⟩,⟨Z1017,Z4916,Z1017,Z1017⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5980,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2778,Z6664,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z226 65),Z4170,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1209 24),(R Z5074 u20 20),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2198,(R Z6140 u104 104),Z2198,Z2198⟩,⟨(R u60 Z3067 60),(R (R Z6933 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4377,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1450,(R Z5236 u79 79),Z1450,Z1450⟩,⟨(R u45 Z2339 45),(R (R Z6322 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3434,(R (R (R Z7305 u16 16) u59 59) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R Z614 u80 80),Z4746,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5462,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2550 113),(R Z6525 u59 59),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3675,(R (R Z7470 u16 16) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4044,(R (R Z7842 u59 59) u64 64),(R u1 Z103 1)⟩,⟨(R u29 Z1044 29),(R Z4942 u20 20),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2016 103),Z6016,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2829 103),(R Z6723 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z281,(R Z4210 u79 79),Z281,Z281⟩,⟨(R Z1304 u91 91),Z5104,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2242,Z6180,Z2242,Z2242⟩,⟨(R Z3183 u61 61),(R Z6990 u59 59),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z496,Z4430,Z496,Z496⟩,⟨(R u93 Z1488 93),(R Z5301 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6360,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3491,(R (R Z7408 u16 16) u80 80),Z3491,Z3491⟩⟩,⟨⟨(R Z718 u80 80),(R Z4771 u79 79),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1789,Z5537,Z1789,Z1789⟩,⟨(R u49 Z2591 49),Z6558,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3759,(R (R (R (R Z7488 u16 16) u59 59) u64 64) u80 80),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R Z7721 u59 59),(R u65 Z21 65)⟩,⟨(R Z904 u20 20),Z4809,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1828,Z5711,Z1828,Z1828⟩,⟨Z2667,(R Z6598 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R Z165 u20 20),Z4099,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1140,Z4987,Z1140,Z1140⟩,⟨Z2050,Z6064,Z2050,Z2050⟩,⟨(R (R Z2889 u88 88) u104 104),Z6809,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4276 u20 20),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1344,Z5181,Z1344,Z1344⟩,⟨(R Z2293 u124 124),Z6242,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3314 u127 127),(R (R Z7079 u16 16) u80 80),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨Z547,Z4548,Z547,Z547⟩,⟨(R u29 Z1508 29),(R Z5348 u20 20),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2497 49),Z6412,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3572,(R (R Z7441 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3884,Z7748,(R u1 Z38 1)⟩,⟨Z934,Z4864,Z934,Z934⟩,⟨Z1854,Z5858,Z1854,Z1854⟩,⟨Z2734,Z6630,Z2734,Z2734⟩⟩,⟨⟨Z185,Z4132,Z185,Z185⟩,⟨Z1161,Z5052,Z1161,Z1161⟩,⟨(R u106 Z2176 106),(R Z6098 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u106 Z2989 106),(R Z6859 u104 104),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z380,Z4330,Z380,Z380⟩,⟨(R (R (R u27 Z1385 27) u31 31) u59 59),(R Z5212 u79 79),(R (R (R u27 Z1385 27) u31 31) u59 59),(R (R (R u27 Z1385 27) u31 31) u59 59)⟩,⟨(R u109 Z2322 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3353,(R (R (R Z7200 u16 16) u59 59) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R Z591 u16 16),Z4704,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z5426,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2521 113),(R Z6444 u59 59),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3632,(R (R Z7457 u16 16) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3996,(R (R Z7801 u59 59) u104 104),(R u65 Z70 65)⟩,⟨Z1024,(R Z4922 u79 79),Z1024,Z1024⟩,⟨(R u38 Z1936 38),Z5992,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2784 u102 102),Z6680,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z244,Z4176,Z244,Z244⟩,⟨(R u24 Z1216 24),(R Z5083 u20 20),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2217,Z6148,Z2217,Z2217⟩,⟨(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R Z6939 u16 16) u80 80),(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩⟩,⟨⟨Z465,Z4401,Z465,Z465⟩,⟨(R (R Z1461 u91 91) u124 124),(R Z5243 u79 79),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z6329 u16 16) u80 80),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3454,(R Z7351 u59 59),Z3454,Z3454⟩⟩,⟨⟨Z618,(R Z4752 u20 20),Z618,Z618⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5471,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2554 113),Z6534,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3691,(R (R Z7474 u16 16) u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4055 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1082 93),Z4952,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2023 103),(R Z6024 u59 59),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2841,(R Z6756 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z290,(R Z4232 u79 79),Z290,Z290⟩,⟨Z1315,Z5111,Z1315,Z1315⟩,⟨Z2251,Z6192,Z2251,Z2251⟩,⟨Z3206,(R Z7010 u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u106 Z500 106),Z4450,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u93 Z1492 93),(R Z5313 u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6368,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3498,(R (R Z7413 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨Z722,(R Z4780 u79 79),Z722,Z722⟩,⟨(R u103 Z1798 103),Z5549,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2605 113),(R Z6566 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3765,Z7552,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R Z7733 u104 104),(R u65 Z25 65)⟩,⟨Z908,Z4816,Z908,Z908⟩,⟨Z1832,Z5738,Z1832,Z1832⟩,⟨(R Z2676 u124 124),(R Z6606 u104 104),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z173,Z4103,Z173,Z173⟩,⟨(R Z1144 u88 88),Z5007,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6072 u104 104),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2893,Z6839,Z2893,Z2893⟩⟩,⟨⟨Z353,(R Z4296 u20 20),Z353,Z353⟩,⟨Z1349,(R (R Z5193 u20 20) u79 79),Z1349,Z1349⟩,⟨(R u45 Z2303 45),Z6260,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3318,(R Z7129 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R Z562 u91 91),Z4576,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u93 Z1528 93),(R Z5376 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2508 113),(R Z6420 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3589,(R (R (R Z7445 u16 16) u80 80) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3934,(R (R Z7768 u59 59) u64 64),(R u1 Z42 1)⟩,⟨Z968,Z4899,Z968,Z968⟩,⟨Z1864,Z5958,Z1864,Z1864⟩,⟨(R u38 Z2754 38),Z6640,(R u38 Z2754 38),(R u38 Z2754 38)⟩⟩,⟨⟨Z189,Z4146,Z189,Z189⟩,⟨(R Z1195 u88 88),(R Z5060 u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u106 Z2182 106),Z6114,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z2994 u124 124),Z6864,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4347,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u60 (R u27 Z1417 27) 60),(R Z5220 u79 79),(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R u109 Z2326 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3382,(R Z7249 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z600,(R Z4734 u79 79),Z600,Z600⟩,⟨(R Z1654 u88 88),Z5437,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2525 49),Z6500,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3641,(R (R (R Z7462 u16 16) u80 80) u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4012,(R (R Z7807 u64 64) u104 104),(R u1 Z89 1)⟩,⟨Z1031,(R Z4927 u79 79),Z1031,Z1031⟩,⟨(R u38 Z1943 38),(R Z6000 u104 104),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z2796 63),(R Z6694 u59 59),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z261,(R (R Z4192 u20 20) u79 79),Z261,Z261⟩,⟨(R u24 (R Z1224 u20 20) 24),Z5089,(R u24 (R Z1224 u20 20) 24),(R u24 (R Z1224 u20 20) 24)⟩,⟨Z2225,Z6156,Z2225,Z2225⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z6944 u16 16) u59 59) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z484 u42 42),Z4406,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1465 u124 124),(R Z5263 u79 79),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2383 45),(R (R Z6336 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3460,(R (R Z7398 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4757,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1736 u42 42),Z5501,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2558 113),Z6542,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3722,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4062,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1096 24),Z4961,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6034,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u24 Z2850 24),(R (R Z6779 u16 16) u80 80),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4238 u79 79),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1325,Z5123,Z1325,Z1325⟩,⟨(R u60 Z2262 60),(R Z6204 u104 104),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R Z7014 u59 59) u104 104),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u106 Z504 106),Z4462,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1496 93),(R Z5322 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2467,Z6380,Z2467,Z2467⟩,⟨Z3505,(R (R Z7418 u16 16) u80 80),Z3505,Z3505⟩⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R Z4786 u20 20),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u103 Z1810 103),Z5579,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2615 113),Z6574,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3799,(R Z7605 u104 104),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3876,(R Z7740 u64 64),(R u65 Z29 65)⟩,⟨Z923,Z4828,Z923,Z923⟩,⟨Z1836,Z5745,Z1836,Z1836⟩,⟨(R Z2680 u124 124),(R Z6614 u104 104),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z177,Z4114,Z177,Z177⟩,⟨Z1148,Z5016,Z1148,Z1148⟩,⟨(R u109 Z2128 109),Z6082,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2934 113),Z6845,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4308 u20 20),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1356,(R (R Z5198 u20 20) u79 79),Z1356,Z1356⟩,⟨(R u109 Z2314 109),Z6270,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3323,(R (R Z7188 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z567,Z4676,Z567,Z567⟩,⟨(R u93 Z1532 93),(R Z5403 u20 20),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2512 113),Z6428,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3596,(R (R Z7449 u16 16) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3980,(R Z7773 u104 104),(R u65 Z62 65)⟩,⟨(R Z984 u91 91),Z4907,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1868,(R (R Z5972 u16 16) u80 80),Z1868,Z1868⟩,⟨Z2769,Z6656,Z2769,Z2769⟩⟩,⟨⟨Z193,Z4152,Z193,Z193⟩,⟨(R Z1199 u88 88),(R Z5068 u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u106 Z2186 106),Z6130,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R (R Z3049 u91 91) u124 124),(R (R Z6886 u16 16) u80 80),(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4356,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1425,(R Z5229 u79 79),Z1425,Z1425⟩,⟨(R u45 Z2332 45),(R (R Z6316 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3412,(R Z7291 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z607,Z4738,Z607,Z607⟩,⟨(R (R Z1658 u80 80) u88 88),Z5454,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2530 49),Z6516,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3649,(R (R (R (R Z7466 u16 16) u59 59) u80 80) u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4033,(R Z7812 u104 104),(R u1 Z99 1)⟩,⟨(R Z1038 u88 88),(R Z4935 u79 79),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u38 Z1948 38),Z6008,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2817,(R Z6708 u64 64),Z2817,Z2817⟩⟩,⟨⟨(R u38 Z267 38),(R Z4198 u79 79),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u29 (R u27 Z1255 27) 29),Z5097,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨Z2238,Z6170,Z2238,Z2238⟩,⟨(R (R Z3179 u61 61) u64 64),Z6956,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u106 Z489 106),Z4416,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u93 Z1484 93),(R Z5273 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3465,(R (R (R Z7403 u16 16) u80 80) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R Z693 u16 16),Z4766,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1765,Z5517,Z1765,Z1765⟩,⟨(R u49 Z2578 49),Z6550,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3735,(R (R (R Z7484 u16 16) u59 59) u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z139,Z4066,Z139,Z139⟩,⟨(R u24 Z1108 24),Z4968,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u38 Z2042 38),(R (R Z6044 u16 16) u80 80),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u24 Z2859 24),(R (R Z6784 u16 16) u80 80),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z308,(R Z4248 u79 79),Z308,Z308⟩,⟨Z1330,Z5143,Z1330,Z1330⟩,⟨(R u106 Z2272 106),Z6216,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),(R (R Z7069 u16 16) u80 80),(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63)⟩⟩,⟨⟨Z513,Z4532,Z513,Z513⟩,⟨Z1500,(R Z5329 u20 20),Z1500,Z1500⟩,⟨(R Z2484 u80 80),Z6388,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3545,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3545,Z3545⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4794 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1820,Z5612,Z1820,Z1820⟩,⟨Z2628,Z6582,Z2628,Z2628⟩,⟨Z3821,(R Z7631 u64 64),Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R (R Z7710 u59 59) u104 104),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4802,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1825,Z5643,Z1825,Z1825⟩,⟨Z2661,Z6592,Z2661,Z2661⟩⟩,⟨⟨(R Z162 u20 20),Z4082,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1128,Z4980,Z1128,Z1128⟩,⟨Z2047,Z6058,Z2047,Z2047⟩,⟨Z2877,(R (R Z6790 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R u103 Z330 103),(R Z4262 u20 20),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1337,Z5155,Z1337,Z1337⟩,⟨(R u106 Z2281 106),(R (R Z6234 u16 16) u80 80),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R (R Z3311 u124 124) u127 127),(R (R Z7075 u16 16) u80 80),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u27 Z529 27),Z4538,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u29 Z1505 29),(R Z5341 u20 20),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2491 49),(R Z6398 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3564,(R (R Z7438 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z35,Z3881,(R Z7745 u104 104),Z35⟩,⟨Z931,Z4857,Z931,Z931⟩,⟨Z1848,Z5784,Z1848,Z1848⟩,⟨(R u113 Z2719 113),(R (R Z6624 u59 59) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z182,(R Z4124 u79 79),Z182,Z182⟩,⟨(R u24 Z1155 24),Z5045,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u106 Z2173 106),Z6092,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u106 Z2978 106),(R Z6856 u104 104),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u24 Z369 24),Z4319,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R (R u27 Z1381 27) u31 31),(R Z5208 u79 79),(R (R u27 Z1381 27) u31 31),(R (R u27 Z1381 27) u31 31)⟩,⟨(R u109 Z2319 109),(R Z6288 u59 59),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3339,(R (R Z7197 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z580,Z4696,Z580,Z580⟩,⟨(R u93 Z1581 93),Z5420,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2517 113),Z6438,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3618,(R (R Z7454 u16 16) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3991,(R Z7797 u104 104),(R u65 Z67 65)⟩,⟨Z1018,Z4917,Z1018,Z1018⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5986,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2781 u102 102),(R Z6668 u59 59),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u65 Z227 65),Z4171,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1210 24),(R Z5075 u20 20),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z2210 u59 59),Z6142,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R u60 Z3068 60),(R (R Z6935 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z455,Z4378,Z455,Z455⟩,⟨Z1451,(R Z5237 u79 79),Z1451,Z1451⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z6324 u16 16) u80 80),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3439,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3439,Z3439⟩⟩,⟨⟨Z615,Z4747,Z615,Z615⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5467,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2551 113),(R Z6528 u59 59),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3677,(R (R Z7471 u16 16) u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4050,(R Z7849 u59 59),(R u1 Z104 1)⟩,⟨(R u93 Z1070 93),(R Z4947 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2019 103),Z6018,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2832 103),(R (R Z6733 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z284,(R Z4212 u79 79),Z284,Z284⟩,⟨Z1307,Z5105,Z1307,Z1307⟩,⟨Z2247,Z6182,Z2247,Z2247⟩,⟨Z3195,Z6994,Z3195,Z3195⟩⟩,⟨⟨Z497,Z4432,Z497,Z497⟩,⟨(R u93 Z1489 93),(R Z5303 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,Z6362,Z2435,Z2435⟩,⟨Z3493,(R (R (R Z7409 u16 16) u59 59) u80 80),Z3493,Z3493⟩⟩,⟨⟨(R Z719 u80 80),(R Z4773 u79 79),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1791 u39 39),Z5538,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2602 113),Z6560,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3762,Z7497,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R Z7726 u64 64),(R u65 Z22 65)⟩,⟨(R Z905 u20 20),Z4811,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1829,Z5712,Z1829,Z1829⟩,⟨Z2670,(R Z6600 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R Z166 u20 20),Z4100,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1141,Z4989,Z1141,Z1141⟩,⟨(R Z2055 u39 39),Z6066,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6810 u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4290 u20 20),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1345,Z5183,Z1345,Z1345⟩,⟨(R u45 Z2297 45),Z6254,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R (R Z7080 u16 16) u59 59) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z4568,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,⟨(R u29 Z1509 29),(R Z5363 u20 20),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2505 49),Z6414,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3574,(R (R (R Z7442 u16 16) u59 59) u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,Z7749,(R u1 Z39 1)⟩,⟨Z936,Z4866,Z936,Z936⟩,⟨Z1858,Z5864,Z1858,Z1858⟩,⟨(R u38 Z2748 38),Z6632,(R u38 Z2748 38),(R u38 Z2748 38)⟩⟩,⟨⟨Z186,Z4134,Z186,Z186⟩,⟨Z1167,(R (R Z5057 u20 20) u79 79),Z1167,Z1167⟩,⟨(R u106 Z2177 106),Z6106,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2990,(R Z6860 u104 104),Z2990,Z2990⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4331,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1413,(R Z5216 u79 79),Z1413,Z1413⟩,⟨(R u109 Z2323 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3357,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z593,Z4714,Z593,Z593⟩,⟨Z1639,Z5427,Z1639,Z1639⟩,⟨Z2522,(R Z6446 u64 64),Z2522,Z2522⟩,⟨Z3633,(R (R (R Z7459 u16 16) u59 59) u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3998,(R (R Z7802 u64 64) u104 104),(R u65 Z71 65)⟩,⟨Z1025,(R Z4923 u79 79),Z1025,Z1025⟩,⟨(R u38 Z1937 38),Z5994,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2785 u102 102),(R Z6688 u64 64),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z247,Z4182,Z247,Z247⟩,⟨(R u24 Z1217 24),(R Z5084 u20 20),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2220,Z6150,Z2220,Z2220⟩,⟨(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R Z6940 u16 16) u80 80),(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩⟩,⟨⟨Z471,Z4402,Z471,Z471⟩,⟨(R (R Z1462 u91 91) u124 124),(R Z5245 u79 79),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R Z6330 u16 16) u80 80),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3455,(R Z7354 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4753,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5495,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2555 113),Z6536,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3694,(R (R Z7475 u16 16) u80 80),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4056 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1083 93),Z4953,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6026 u64 64),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u24 Z2844 24),Z6766,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z294,(R Z4234 u79 79),Z294,Z294⟩,⟨Z1321,Z5113,Z1321,Z1321⟩,⟨(R u60 Z2252 60),Z6194,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3207,(R Z7011 u104 104),Z3207,Z3207⟩⟩,⟨⟨(R u106 Z501 106),Z4451,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u93 Z1493 93),(R Z5314 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6374,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3500,(R (R Z7414 u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨(R (R Z745 u16 16) u31 31),(R Z4782 u79 79),(R (R Z745 u16 16) u31 31),(R (R Z745 u16 16) u31 31)⟩,⟨Z1800,Z5572,Z1800,Z1800⟩,⟨(R u113 Z2612 113),(R Z6568 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3793,(R Z7565 u64 64),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,Z7734,(R u65 Z26 65)⟩,⟨Z920,Z4820,Z920,Z920⟩,⟨Z1833,Z5739,Z1833,Z1833⟩,⟨Z2677,(R Z6608 u104 104),Z2677,Z2677⟩⟩,⟨⟨Z174,Z4104,Z174,Z174⟩,⟨(R Z1145 u88 88),Z5008,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6074,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u113 Z2921 113),(R Z6840 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z354,(R Z4298 u20 20),Z354,Z354⟩,⟨Z1353,(R (R Z5194 u20 20) u79 79),Z1353,Z1353⟩,⟨(R u45 Z2305 45),(R Z6262 u104 104),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3319,(R Z7146 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R (R Z563 u79 79) u91 91),Z4582,(R (R Z563 u79 79) u91 91),(R (R Z563 u79 79) u91 91)⟩,⟨(R u93 Z1529 93),(R Z5377 u20 20),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2509 113),Z6422,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3591,(R (R Z7446 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3974,(R Z7769 u104 104),(R u1 Z43 1)⟩,⟨Z969,(R Z4904 u79 79),Z969,Z969⟩,⟨(R Z1865 u104 104),Z5962,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2756,Z6644,Z2756,Z2756⟩⟩,⟨⟨Z190,Z4148,Z190,Z190⟩,⟨(R Z1196 u88 88),(R Z5062 u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u106 Z2183 106),Z6116,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6872 u59 59),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4350,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u27 Z1419 27),(R Z5222 u79 79),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u109 Z2328 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3384,(R Z7257 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z601,(R Z4735 u20 20),Z601,Z601⟩,⟨(R Z1655 u80 80),Z5438,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2526 49),(R Z6502 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3642,(R (R (R Z7463 u16 16) u80 80) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4028,(R Z7808 u104 104),(R u1 Z90 1)⟩,⟨Z1035,(R Z4931 u79 79),Z1035,Z1035⟩,⟨(R u38 Z1945 38),Z6002,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u63 Z2805 63),(R Z6696 u59 59),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4194 u79 79),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u24 (R Z1226 u20 20) 24),Z5091,(R u24 (R Z1226 u20 20) 24),(R u24 (R Z1226 u20 20) 24)⟩,⟨Z2235,Z6158,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z485 u42 42),Z4407,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u29 Z1469 29),(R Z5264 u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6340 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3462,(R (R Z7400 u16 16) u80 80),Z3462,Z3462⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4758,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u106 Z1752 106),Z5510,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2574,Z6544,Z2574,Z2574⟩,⟨Z3725,(R (R Z7480 u16 16) u80 80),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4063,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1098 24),Z4962,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6036,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2852,(R (R Z6780 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R Z298 u102 102),(R Z4240 u79 79),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1327,Z5125,Z1327,Z1327⟩,⟨(R Z2264 u42 42),Z6206,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),(R (R Z7015 u64 64) u104 104),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u106 Z505 106),Z4463,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1497 93),(R Z5323 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2473,Z6382,Z2473,Z2473⟩,⟨Z3506,(R (R Z7419 u16 16) u80 80),Z3506,Z3506⟩⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R Z4788 u20 20),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1815,Z5598,Z1815,Z1815⟩,⟨(R u113 Z2616 113),Z6576,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3800,(R Z7607 u104 104),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3877,(R Z7741 u104 104),(R u65 Z30 65)⟩,⟨Z925,Z4833,Z925,Z925⟩,⟨Z1837,Z5748,Z1837,Z1837⟩,⟨(R u49 Z2682 49),(R Z6616 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z178,Z4115,Z178,Z178⟩,⟨(R u24 Z1149 24),Z5017,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u106 Z2164 106),Z6084,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u113 Z2939 113),(R Z6848 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z360,Z4314,Z360,Z360⟩,⟨Z1357,(R (R Z5202 u20 20) u79 79),Z1357,Z1357⟩,⟨(R u109 Z2315 109),Z6276,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3328,(R (R Z7189 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z569,Z4680,Z569,Z569⟩,⟨(R u93 Z1533 93),(R Z5408 u20 20),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2513 113),Z6430,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3613,(R (R Z7450 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3982 u79 79),(R (R Z7774 u59 59) u104 104),(R u65 Z63 65)⟩,⟨Z985,Z4908,Z985,Z985⟩,⟨(R Z1869 u104 104),Z5974,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2771,Z6658,Z2771,Z2771⟩⟩,⟨⟨Z194,Z4166,Z194,Z194⟩,⟨(R u24 Z1203 24),(R Z5069 u79 79),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u106 Z2187 106),Z6132,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R Z6902 u16 16) u80 80),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4362,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1426 60),(R Z5230 u79 79),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2333 45),(R (R (R Z6317 u16 16) u80 80) u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3413,(R (R Z7296 u16 16) u80 80),Z3413,Z3413⟩⟩,⟨⟨Z611,Z4740,Z611,Z611⟩,⟨Z1659,Z5458,Z1659,Z1659⟩,⟨(R u49 Z2531 49),Z6518,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3651,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4034,(R (R Z7813 u59 59) u104 104),(R u1 Z100 1)⟩,⟨(R Z1040 u88 88),(R Z4937 u20 20),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u38 Z1949 38),Z6010,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u103 Z2819 103),(R (R Z6712 u59 59) u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z268,(R Z4200 u79 79),Z268,Z268⟩,⟨(R u93 Z1286 93),Z5098,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2239,Z6172,Z2239,Z2239⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6963 u104 104),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z491,Z4426,Z491,Z491⟩,⟨(R u93 Z1485 93),(R Z5275 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3467,(R (R Z7404 u16 16) u80 80),Z3467,Z3467⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4768 u20 20) u79 79),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1786 u39 39),Z5519,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2579 49),Z6552,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3741,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z141,Z4070,Z141,Z141⟩,⟨(R u24 Z1111 24),Z4969,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u38 Z2043 38),Z6046,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R Z2861 u64 64),(R (R (R Z6785 u16 16) u80 80) u104 104),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z317,(R Z4254 u20 20),Z317,Z317⟩,⟨Z1331,Z5144,Z1331,Z1331⟩,⟨Z2273,Z6218,Z2273,Z2273⟩,⟨Z3304,(R (R Z7071 u16 16) u80 80),Z3304,Z3304⟩⟩,⟨⟨(R u27 Z518 27),Z4534,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u29 Z1501 29),(R Z5330 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6390,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3546,(R (R Z7434 u16 16) u80 80),Z3546,Z3546⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4795 u20 20),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1821,Z5613,Z1821,Z1821⟩,⟨(R u60 Z2633 60),Z6584,(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3823,(R Z7695 u59 59),Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40748 ok40748)
