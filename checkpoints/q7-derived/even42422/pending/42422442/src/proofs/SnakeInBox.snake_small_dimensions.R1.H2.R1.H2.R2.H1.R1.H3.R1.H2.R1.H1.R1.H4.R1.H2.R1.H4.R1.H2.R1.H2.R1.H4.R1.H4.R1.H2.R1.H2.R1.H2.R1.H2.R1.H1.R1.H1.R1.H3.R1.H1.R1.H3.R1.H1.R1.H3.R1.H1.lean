import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s33918 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440987) (lf 90169483231246) (lf 57349)) (node (lf 125905692598437) (lf 131954482479180) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197744825) (lf 756691603917439006) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047274567) (lf 738675560435449868) (lf 7047274567) (lf 7047274567))) (node (node (lf 79791760533807327459983364) (lf 864770297789153296) (lf 1153022669743390742) (lf 79791760533807327459983364)) (node (lf 15772000427) (lf 6641611572038928285712) (lf 15772000427) (lf 15772000427)) (node (lf 1925323) (lf 783718699776720936) (lf 1925323) (lf 1925323)) (node (lf 16175194287) (lf 16845832248) (lf 16175194287) (lf 16175194287))) (node (node (lf 96217938911371) (lf 900827138327379996) (lf 17181802604) (lf 96217938911371)) (node (lf 92487031301390908245950482) (lf 900812289282998296) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798002144061571222) (lf 1080958476085788716) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852597337) (lf 1130534361507938372) (lf 7852597337) (lf 7852597337))) (node (node (lf 117657878806662) (lf 864786796906020910) (lf 1153049061109858372) (lf 117657878806662)) (node (lf 106115288703145) (lf 7895918118056491204636) (lf 106115288703145) (lf 106115288703145)) (node (lf 794719) (lf 123151745384502) (lf 794719) (lf 794719)) (node (lf 3408159) (lf 129751499767816) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597579) (lf 3228009) (lf 9003074035555431710734) (lf 1597579)) (node (lf 127005338427527) (lf 864770297587499024) (lf 127005338427527) (lf 127005338427527)) (node (lf 46734412161093) (lf 7084333437505344225310) (lf 46734412161093) (lf 46734412161093)) (node (lf 7584161865) (lf 1071941932861472780) (lf 7584161865) (lf 7584161865))) (node (node (lf 900812294115631238) (lf 89620801110040) (lf 17181212708) (lf 900812294115631238)) (node (lf 1062952877763674276) (lf 79170474786832) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15973728398) (lf 864783493069537320) (lf 15973728398) (lf 15973728398)) (node (lf 141303419347177) (lf 16510050422) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 139277) (lf 878297595452440606) (lf 828752496087728164) (lf 139277)) (node (lf 101716973740197) (lf 864786790262095896) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287332377) (lf 900815588086579246) (lf 53332287332377) (lf 53332287332377)) (node (lf 210014640652382) (lf 138005219033158) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 237595) (lf 98966985932852) (lf 8781713156148537688168) (lf 237595)) (node (lf 1548443) (lf 7379472334386467536924) (lf 1548443) (lf 1548443)) (node (lf 123709958095064) (lf 1008911876090396736) (lf 123709958095064) (lf 123709958095064)) (node (lf 3211569) (lf 8560036922513145774088) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000343173) (lf 3539321) (lf 828743699994705940) (lf 10000343173)) (node (lf 57727112241161) (lf 702640712344371216) (lf 57727112241161) (lf 57727112241161)) (node (lf 12027736550504384708614) (lf 86867056181278) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449976939) (lf 1130538755930636302) (lf 7449976939) (lf 7449976939))) (node (node (lf 42333143932933) (lf 109955995164696) (lf 130854232637496) (lf 42333143932933)) (node (lf 131403384938639) (lf 1008885487811330064) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396716473472743178256) (lf 7084333445201925619756) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 7852679253) (lf 1130538757407031332) (lf 7852679253) (lf 7852679253))) (node (node (lf 15944596496403) (lf 1008893184392585246) (lf 8560262118987189125158) (lf 15944596496403)) (node (lf 31339772698647) (lf 5637586968) (lf 31339772698647) (lf 31339772698647)) (node (lf 680011) (lf 1080962874132054068) (lf 680011) (lf 680011)) (node (lf 3260675) (lf 1130534364192292972) (lf 3260675) (lf 3260675))) (node (node (lf 990895282651873428) (lf 900825489529700416) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362575901) (lf 8855247889082935050268) (lf 4362575901) (lf 4362575901)) (node (lf 1892515) (lf 1008923970718318676) (lf 1892515) (lf 1892515)) (node (lf 3506497) (lf 1044909887320539144) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617368583) (lf 79167186206736) (lf 10066903062) (lf 2617368583)) (node (lf 128104447402121) (lf 6641584550441164013584) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166948361) (lf 963857187447865374) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507057823917) (lf 10403102742) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1171471) (lf 131954482479128) (lf 16375513158) (lf 1171471)) (node (lf 4362444841) (lf 756691601501437976) (lf 4362444841) (lf 4362444841)) (node (lf 102762974726246480931749908) (lf 1080958476085542956) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974903) (lf 1130511270958104632) (lf 974903) (lf 974903))) (node (node (lf 98966516703364) (lf 810742501865848876) (lf 9002983986652628320312) (lf 98966516703364)) (node (lf 35737953558569) (lf 117653516156952) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956932425629850) (lf 1080962874132299828) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162383) (lf 8559955857719852957704) (lf 3162383) (lf 3162383))) (node (node (lf 319523) (lf 109962102145096) (lf 319523) (lf 319523)) (node (lf 4362592303) (lf 8265042150715703230492) (lf 4362592303) (lf 4362592303)) (node (lf 7852564517) (lf 137997836664840) (lf 7852564517) (lf 7852564517)) (node (lf 3244369) (lf 9395814412) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 9530032142) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 123151745450051) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151800) (lf 8855193846986918133790) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927719) (lf 828747552983023628) (lf 7449927719) (lf 7449927719))) (node (node (lf 79791760605869320014209028) (lf 107212048007184) (lf 9076897045045469675542) (lf 79791760605869320014209028)) (node (lf 1417261) (lf 783705505100316688) (lf 1417261) (lf 1417261)) (node (lf 59928551710733) (lf 7379508369780556333096) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584211053) (lf 1269830) (lf 7584211053) (lf 7584211053))) (node (node (lf 10671480967) (lf 85767544659996) (lf 135256305746036) (lf 10671480967)) (node (lf 1089970077883973778) (lf 1080956277062172696) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1777753) (lf 7896017207143898185774) (lf 1777753) (lf 1777753)) (node (lf 1693418338862825560) (lf 140750642962500) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 48929945346069) (lf 95668450983982) (lf 1098997064119550022) (lf 48929945346069)) (node (lf 12886417576) (lf 6420223628153316507676) (lf 12886417576) (lf 12886417576)) (node (lf 778271) (lf 131948912214070) (lf 778271) (lf 778271)) (node (lf 3178789) (lf 17180983304) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1089541) (lf 3244397) (lf 91269397528596) (lf 1089541)) (node (lf 1035920284480454790) (lf 963849490866044944) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 97926681115941660810297348) (lf 7895990176750040891422) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789404873) (lf 1107970729880502284) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9597722763) (lf 107213658325016) (lf 118758396592166) (lf 9597722763)) (node (lf 1062952877763625100) (lf 7379562399781945344016) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5167980561) (lf 8265042157312772997160) (lf 5167980561) (lf 5167980561)) (node (lf 140753663541480) (lf 1130494776941264932) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9731948684) (lf 864780749256523806) (lf 8560172045895129923620) (lf 9731948684)) (node (lf 103916265447573) (lf 1008901980485435416) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510288969) (lf 963865983540887598) (lf 6510288969) (lf 6510288969)) (node (lf 1720439936224313406) (lf 1130533263338471512) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 1302683) (lf 1080962877555081268) (lf 1153056760912593012) (lf 1302683)) (node (lf 1564827) (lf 8264916049926136627228) (lf 1564827) (lf 1564827)) (node (lf 843877) (lf 8855446067257749012544) (lf 843877) (lf 843877)) (node (lf 3424565) (lf 7231952413996934955016) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074117765) (lf 3391869) (lf 882786895523250196) (lf 11074117765)) (node (lf 31338833158153) (lf 6346391609265000529936) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259987013) (lf 7379562407478526738462) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943819) (lf 1130493676355878932) (lf 16040943819) (lf 16040943819))) (node (node (lf 95117487743115) (lf 13086851096) (lf 13153910852) (lf 95117487743115)) (node (lf 1071961176664260750) (lf 756690501989793816) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309215443) (lf 7084360466799689891884) (lf 16309215443) (lf 16309215443)) (node (lf 7852433461) (lf 91269867552806) (lf 7852433461) (lf 7852433461))) (node (node (lf 46732801155093) (lf 783718705078321192) (lf 9076897053841562697766) (lf 46732801155093)) (node (lf 65424633258007) (lf 900825483422728216) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810635) (lf 7896071253637961613364) (lf 1810635) (lf 1810635)) (node (lf 3449251) (lf 1130538762775740532) (lf 3449251) (lf 3449251))) (node (node (lf 10551816850382935736334) (lf 105558217089088) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 499765) (lf 85767544553500) (lf 499765) (lf 499765)) (node (lf 1990851) (lf 698134917183275016) (lf 1990851) (lf 1990851)) (node (lf 3195205) (lf 1153040260990173192) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4765048839) (lf 878287698908119056) (lf 135249997512726) (lf 4765048839)) (node (lf 128105521160329) (lf 756683907336044560) (lf 128105521160329) (lf 128105521160329)) (node (lf 7047028745) (lf 1008893184392724510) (lf 7047028745) (lf 7047028745)) (node (lf 131957302050988) (lf 85222218055702) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 9961448974183116652550) (lf 756694358065217564) (lf 129756868477016) (lf 9961448974183116652550)) (node (lf 7583834157) (lf 86865042718744) (lf 7583834157) (lf 7583834157)) (node (lf 48934106488855) (lf 7896071249239915102252) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805928259798) (lf 1130531062167699512) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 17044108140551) (lf 900814494413422636) (lf 9076843020541638803512) (lf 17044108140551)) (node (lf 3825655849) (lf 123151745450008) (lf 3825655849) (lf 3825655849)) (node (lf 794717) (lf 105558217064502) (lf 794717) (lf 794717)) (node (lf 3211543) (lf 6124994647185017716744) (lf 3211543) (lf 3211543))) (node (node (lf 1368227) (lf 109964249694280) (lf 1368227) (lf 1368227)) (node (lf 4228309023) (lf 1080949679992700956) (lf 4228309023) (lf 4228309023)) (node (lf 15638241477) (lf 1062934733338279944) (lf 15638241477) (lf 15638241477)) (node (lf 3375445) (lf 130851279847436) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 134149948997646) (lf 1335429)) (node (lf 8412526040113556504708) (lf 1080981571400237142) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565315) (lf 7379472335485979164702) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 85221546967052) (lf 16040927463) (lf 16040927463))) (node (node (lf 92918464454789) (lf 1008895936393117712) (lf 107763145932836) (lf 92918464454789)) (node (lf 90673421238057828838834188) (lf 7379508356586416799760) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928551661581) (lf 8264952085320225423400) (lf 59928551661581) (lf 59928551661581)) (node (lf 925807) (lf 15570526312) (lf 925807) (lf 925807))) (node (node (lf 1187857) (lf 1008892084880957468) (lf 7969741127546529169444) (lf 1187857)) (node (lf 31339638464533) (lf 864785690750451736) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106603545) (lf 95662612332590) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056435) (lf 138004279394374) (lf 2056435) (lf 2056435))) (node (node (lf 31337759285257) (lf 1008913530592428078) (lf 1099008059235991622) (lf 31337759285257)) (node (lf 499739) (lf 756690504942682140) (lf 499739) (lf 499739)) (node (lf 1827031) (lf 900825483691229248) (lf 1827031) (lf 1827031)) (node (lf 3326245) (lf 8560027915313891016712) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630585349) (lf 3309935) (lf 118757188632596) (lf 4630585349)) (node (lf 31338833174565) (lf 6198808649475800924176) (lf 31338833174565) (lf 31338833174565)) (node (lf 109964384813188) (lf 7084360459103108497438) (lf 109964384813188) (lf 109964384813188)) (node (lf 132506789388457) (lf 16845488142) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13624270987) (lf 95668450738200) (lf 134151559610406) (lf 13624270987)) (node (lf 3154436111) (lf 8855301925681393827856) (lf 3154436111) (lf 3154436111)) (node (lf 7584096329) (lf 1008898681950797864) (lf 7584096329) (lf 7584096329)) (node (lf 16443662547) (lf 90170355925028) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659219) (lf 900827138461597726) (lf 8707908128071660404772) (lf 10134659219)) (node (lf 134702591025301) (lf 900818886352863256) (lf 134702591025301) (lf 134702591025301)) (node (lf 15034163414) (lf 1080959575597416494) (lf 15034163414) (lf 15034163414)) (node (lf 17248813248) (lf 1062977065811017832) (lf 17248813248) (lf 17248813248))) (node (node (lf 10478164980977407000588) (lf 10939433014) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056371) (lf 7895990175650529263644) (lf 2056371) (lf 2056371)) (node (lf 1892581) (lf 963880277192114248) (lf 1892581) (lf 1892581)) (node (lf 3359035) (lf 1153022668803866632) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221798021) (lf 3506557) (lf 1107966880113016852) (lf 13221798021)) (node (lf 7046897705) (lf 7084261372214724771856) (lf 7046897705) (lf 7046897705)) (node (lf 4899528713) (lf 8265006123018195828766) (lf 4899528713) (lf 4899528713)) (node (lf 7584194667) (lf 1130511268542185492) (lf 7584194667) (lf 7584194667))) (node (node (lf 95118293082253) (lf 117653516083224) (lf 130855037943876) (lf 95118293082253)) (node (lf 3154485265) (lf 85765531074584) (lf 3154485265) (lf 3154485265)) (node (lf 64327135158293) (lf 7896017206044386557996) (lf 64327135158293) (lf 64327135158293)) (node (lf 134706416615604) (lf 1130531060959739942) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 83418980840614172431630340) (lf 900827139132686376) (lf 8707746009480191049784) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855638) (lf 1008911876090232856) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827019) (lf 8265042163909842763828) (lf 1827019) (lf 1827019)) (node (lf 3178761) (lf 76974940848136) (lf 3178761) (lf 3178761))) (node (node (lf 86441664369572064459407374) (lf 107215269298240) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559221) (lf 7379562406379015110684) (lf 12953559221) (lf 12953559221)) (node (lf 7315726437) (lf 16845438984) (lf 7315726437) (lf 7315726437)) (node (lf 3162439) (lf 78074720927756) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134610055) (lf 774708755769425936) (lf 738672806958759958) (lf 10134610055)) (node (lf 8560118005452542083208) (lf 6641602564839673528336) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595131529) (lf 6420241649148895789096) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584210991) (lf 1130534358420930582) (lf 7584210991) (lf 7584210991))) (node (node (lf 96216999387275) (lf 878297595318222876) (lf 17181638744) (lf 96216999387275)) (node (lf 7583637521) (lf 86867055984664) (lf 7583637521) (lf 7583637521)) (node (lf 103366625961301253300994070) (lf 900814489111822380) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577773782) (lf 1130538758749208632) (lf 16577773782) (lf 16577773782))) (node (node (lf 30238650327059) (lf 94568939421740) (lf 1153055657374416952) (lf 30238650327059)) (node (lf 4362543157) (lf 1080987063388209176) (lf 4362543157) (lf 4362543157)) (node (lf 6241820701) (lf 1080969471201902646) (lf 6241820701) (lf 6241820701)) (node (lf 3490073) (lf 1153003977105915912) (lf 3490073) (lf 3490073))) (node (node (lf 29140078370853) (lf 5637767203) (lf 29140078370853) (lf 29140078370853)) (node (lf 516127) (lf 8265105201110486532124) (lf 516127) (lf 516127)) (node (lf 15906676901) (lf 1130538755527983112) (lf 15906676901) (lf 15906676901)) (node (lf 3490133) (lf 9002749775282748817420) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335431) (lf 3228003) (lf 1153012773601722382) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 774698303697911824) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1614019) (lf 8264916051025648255006) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 1044920335097200652) (lf 16040911015) (lf 16040911015))) (node (node (lf 756683911430455428) (lf 1080943082922860560) (lf 129753378816036) (lf 756683911430455428)) (node (lf 130304812884133) (lf 8855247882485865283600) (lf 130304812884133) (lf 130304812884133)) (node (lf 15973728458) (lf 963862685005824040) (lf 15973728458) (lf 15973728458)) (node (lf 925801) (lf 15973179502) (lf 925801) (lf 925801))) (node (node (lf 1140973577) (lf 756694358199435294) (lf 9002758795676143108132) (lf 1140973577)) (node (lf 93091568025198314593337380) (lf 963864884028997656) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5973401673) (lf 7379562416274619760686) (lf 5973401673) (lf 5973401673)) (node (lf 208914994659388) (lf 138004682096710) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 10330428896601853558792) (lf 864790095440904244) (lf 9076843038133824847960) (lf 10330428896601853558792)) (node (lf 11584834534455200006170) (lf 6420241642551826022428) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1585320401457348696) (lf 963875879145537600) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326247) (lf 6789149491433807593480) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483200005) (lf 3375481) (lf 134150351650836) (lf 2483200005)) (node (lf 2751782921) (lf 702640710331105296) (lf 2751782921) (lf 2751782921)) (node (lf 12027736550504451858498) (lf 8855247890182446678046) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1080992019110461608) (lf 1130531059349127182) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 42333143932939) (lf 105557411520536) (lf 12348604472) (lf 42333143932939)) (node (lf 96218744414351) (lf 8855337954478412857360) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513271053890715720) (lf 1080956277062533160) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 9224480056519836713138) (lf 1062939682415673380) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161207443) (lf 89620801552414) (lf 8560118003799113007142) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 1080962874132037656) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778333) (lf 900818886352879668) (lf 778333) (lf 778333)) (node (lf 3187075) (lf 1130537662458789992) (lf 3187075) (lf 3187075))) (node (node (lf 103914386137229) (lf 123151745204259) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227824150015983770) (lf 7379508363183486566428) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876131) (lf 117653516222540) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 8707745983091911983112) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543577607) (lf 3408255) (lf 1153055654958497812) (lf 1543577607)) (node (lf 92919941079177) (lf 8264852992934283558928) (lf 92919941079177) (lf 92919941079177)) (node (lf 5973286981) (lf 7896107270340352737310) (lf 5973286981) (lf 5973286981)) (node (lf 62129722466349) (lf 1130533258775068692) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 774698310208405636) (lf 123151745310744) (lf 14496235590) (lf 774698310208405636)) (node (lf 7583686697) (lf 85767544340504) (lf 7583686697) (lf 7583686697)) (node (lf 102762974726248130400632900) (lf 900814488306368556) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 1098969578946330662) (lf 2023543) (lf 2023543))) (node (node (lf 85771907383428) (lf 107213658685480) (lf 1062950674377523256) (lf 85771907383428)) (node (lf 35737953558581) (lf 963880277192015896) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056403) (lf 1008905279020564532) (lf 2056403) (lf 2056403)) (node (lf 3326217) (lf 81372987424776) (lf 3326217) (lf 3326217))) (node (node (lf 999903581552459926) (lf 1008911876090257472) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12685058205) (lf 8265006121918684200988) (lf 12685058205) (lf 12685058205)) (node (lf 7852630117) (lf 1130494775062216712) (lf 7852630117) (lf 7852630117)) (node (lf 3342663) (lf 90169349013516) (lf 3342663) (lf 3342663)))) (node (node (node (lf 22541666230281) (lf 810737552788455440) (lf 9076536757075279380502) (lf 22541666230281)) (node (lf 3154485291) (lf 774698305845559312) (lf 3154485291) (lf 3154485291)) (node (lf 127556839309448) (lf 8264916056523206393896) (lf 127556839309448) (lf 127556839309448)) (node (lf 16175194347) (lf 16845668388) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956871) (lf 864780749122306076) (lf 17181769832) (lf 9731956871)) (node (lf 11216124835161132302352) (lf 774711497837576216) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 122610110881943) (lf 1008900880974053420) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986913337) (lf 1044942876092203076) (lf 7986913337) (lf 7986913337))) (node (node (lf 118208171532423) (lf 1080958479508570156) (lf 1098986069003124804) (lf 118208171532423)) (node (lf 35737953443865) (lf 7084261378811794538524) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101304989) (lf 1008916274136809526) (lf 15101304989) (lf 15101304989)) (node (lf 3473693) (lf 107761266884616) (lf 3473693) (lf 3473693))) (node (node (lf 88255274414891845003001860) (lf 117653516156995) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 105565935485086) (lf 6420223629252828135454) (lf 105565935485086) (lf 105565935485086)) (node (lf 9003074085041038983332) (lf 1130484879725854732) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424599) (lf 9002839847275296391180) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 90117) (lf 3490139) (lf 91268994875406) (lf 90117)) (node (lf 99517145063557) (lf 117653516222499) (lf 99517145063557) (lf 99517145063557)) (node (lf 141300197728441) (lf 756691604454309918) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274535) (lf 1130493675819008012) (lf 7047274535) (lf 7047274535))) (node (node (lf 79791760605864921497911300) (lf 900799095143686160) (lf 9076680872263355498518) (lf 79791760605864921497911300)) (node (lf 11745452171) (lf 783705503623921680) (lf 11745452171) (lf 11745452171)) (node (lf 1663115) (lf 7895990182247599030312) (lf 1663115) (lf 1663115)) (node (lf 16040911023) (lf 13154607172) (lf 16040911023) (lf 16040911023))) (node (node (lf 10671480971) (lf 85767007789084) (lf 134156391448686) (lf 10671480971)) (node (lf 12148170899) (lf 92364077334552) (lf 12148170899) (lf 12148170899)) (node (lf 1108004270019068054) (lf 8855401020266358947884) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 7852597305) (lf 1098986071620747332) (lf 7852597305) (lf 7852597305))) (node (node (lf 117658348609670) (lf 864786790463569966) (lf 9003074065242245660740) (lf 117658348609670)) (node (lf 105565532881064) (lf 8264852999531353325596) (lf 105565532881064) (lf 105565532881064)) (node (lf 6510338079) (lf 131948912148534) (lf 6510338079) (lf 6510338079)) (node (lf 3440927) (lf 130851011411976) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1335443) (lf 3309929) (lf 1153052356020912142) (lf 1335443)) (node (lf 783718705347707014) (lf 900799095143333904) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 97926681115943860034904130) (lf 7379481342685233922078) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7584161833) (lf 1130534357749841932) (lf 7584161833) (lf 7584161833))) (node (node (lf 900812294115631236) (lf 86865915133976) (lf 101166210285606) (lf 900812294115631236)) (node (lf 1062944631225090188) (lf 963849490866290704) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130856783528078) (lf 8265006128515753967656) (lf 130856783528078) (lf 130856783528078)) (node (lf 1153054011731837160) (lf 16846340214) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 139273) (lf 810737553727979550) (lf 8560118002699601379364) (lf 139273)) (node (lf 101716973740181) (lf 95662612267032) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973385289) (lf 900815588623450158) (lf 5973385289) (lf 5973385289)) (node (lf 210014640652350) (lf 17181139014) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 253979) (lf 98961684193332) (lf 9003074085033454960744) (lf 253979)) (node (lf 2056381) (lf 774704902915325980) (lf 2056381) (lf 2056381)) (node (lf 140752589668572) (lf 1080969471202066496) (lf 140752589668572) (lf 140752589668572)) (node (lf 3244337) (lf 8707610875103090622472) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 8707691946493453205524) (lf 11074084997)) (node (lf 3825541157) (lf 8264843985735028801552) (lf 3825541157) (lf 3825541157)) (node (lf 1646665) (lf 963857187447685150) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 140754333843470) (lf 16040960235) (lf 16040960235))) (node (node (lf 42334217805837) (lf 109964249595928) (lf 134152767569976) (lf 42334217805837)) (node (lf 855780147877691534) (lf 1080943082922999824) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1728595) (lf 7379481350381815316524) (lf 1728595) (lf 1728595)) (node (lf 7852679221) (lf 140754334023716) (lf 7852679221) (lf 7852679221))) (node (node (lf 46731190509587) (lf 1080950779504255006) (lf 8707908129171172032550) (lf 46731190509587)) (node (lf 65424767508519) (lf 117653515976728) (lf 65424767508519) (lf 65424767508519)) (node (lf 12765570287955020955674) (lf 7379562419573154644020) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3293443) (lf 1130537662727225452) (lf 3293443) (lf 3293443))) (node (node (lf 990895282651873420) (lf 900825483422752832) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 532541) (lf 864776894657511452) (lf 532541) (lf 532541)) (node (lf 1990891) (lf 1080981565829988436) (lf 1990891) (lf 1990891)) (node (lf 3522881) (lf 1062924286098456584) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764852231) (lf 89619861536784) (lf 118757322850326) (lf 4764852231)) (node (lf 101716168319113) (lf 756683905859649552) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259970569) (lf 1008893184392658974) (lf 57729259970569) (lf 57729259970569)) (node (lf 131957302051044) (lf 16845553686) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 25840603766799) (lf 734173611149213724) (lf 16509747270) (lf 25840603766799)) (node (lf 3020234769) (lf 774706000279355416) (lf 3020234769) (lf 3020234769)) (node (lf 102762974726248130400518164) (lf 7379562415175108132908) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986667575) (lf 138001057890360) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 94568939175980) (lf 9076770962947600744504) (lf 1237015)) (node (lf 35737953558553) (lf 123151745384472) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 8855401024664405458996) (lf 1810525) (lf 1810525)) (node (lf 3211535) (lf 9002677715489687502856) (lf 3211535) (lf 3211535))) (node (node (lf 352291) (lf 109956263641155) (lf 352291) (lf 352291)) (node (lf 4362592287) (lf 85767544733724) (lf 4362592287) (lf 4362592287)) (node (lf 6778560549) (lf 1130522262853320712) (lf 6778560549) (lf 6778560549)) (node (lf 3293521) (lf 118756651761676) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 127552879132686) (lf 1106053)) (node (lf 6641602578041397330052) (lf 123158389325908) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140750441922748) (lf 6420241643651337650206) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986798663) (lf 1130504670935449612) (lf 7986798663) (lf 7986798663))) (node (node (lf 92918464454791) (lf 89619862028304) (lf 1153056754604359702) (lf 92918464454791)) (node (lf 3020201997) (lf 783705505637187600) (lf 3020201997) (lf 3020201997)) (node (lf 7315497029) (lf 810740297004122152) (lf 7315497029) (lf 7315497029)) (node (lf 7584211053) (lf 2056262) (lf 7584211053) (lf 7584211053))) (node (node (lf 11745222791) (lf 107212853379100) (lf 17181868148) (lf 11745222791)) (node (lf 1482805) (lf 783720896249823256) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 8264952088618760306734) (lf 53332287348821) (lf 53332287348821)) (node (lf 1693418338862694456) (lf 140754334285892) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 31337759301641) (lf 107214061273134) (lf 1062977062656868422) (lf 31337759301641)) (node (lf 105565532881064) (lf 6641584557038233780252) (lf 105565532881064) (lf 105565532881064)) (node (lf 15101321431) (lf 1008923970718318646) (lf 15101321431) (lf 15101321431)) (node (lf 3195173) (lf 6125057697579801018376) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3162479) (lf 101165002326036) (lf 872488965)) (node (lf 1035923583015338118) (lf 1008885487810838544) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926681115943859833552900) (lf 8264925058224903012382) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 132506789404841) (lf 1130538755796418572) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476770955) (lf 94560953065496) (lf 127554489745446) (lf 11476770955)) (node (lf 1433647) (lf 864770298393133072) (lf 1433647) (lf 1433647)) (node (lf 7584096333) (lf 8855337967672552390696) (lf 7584096333) (lf 7584096333)) (node (lf 140753663525096) (lf 1130504672546062372) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 9731948680) (lf 864777994370547742) (lf 972867685371658276) (lf 9731948680)) (node (lf 134702859493557) (lf 1080959575597105176) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510288921) (lf 1008901980485681198) (lf 6510288921) (lf 6510288921)) (node (lf 141303419248833) (lf 1130534362850115672) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1269907) (lf 105564055535670) (lf 1269907) (lf 1269907)) (node (lf 2056383) (lf 8855211860285916020764) (lf 2056383) (lf 2056383)) (node (lf 876647) (lf 109956800544840) (lf 876647) (lf 876647)) (node (lf 3359031) (lf 828737102924939272) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 9002893894868871446548) (lf 13221601413)) (node (lf 57728185999397) (lf 6420178585559972954128) (lf 57728185999397) (lf 57728185999397)) (node (lf 40136939708425) (lf 864777994974527518) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 747682760227078164) (lf 16040943787) (lf 16040943787))) (node (node (lf 95118293049483) (lf 10939432984) (lf 118760409858116) (lf 95118293049483)) (node (lf 1071961176664227982) (lf 774704900767711256) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 7379508371979579588652) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 137999849930790) (lf 7852564533) (lf 7852564533))) (node (node (lf 29139004465157) (lf 810740302842593320) (lf 1153055656166457382) (lf 29139004465157)) (node (lf 65424633159703) (lf 105558217064472) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056413) (lf 8265006135112823734324) (lf 2056413) (lf 2056413)) (node (lf 3514795) (lf 140754334679156) (lf 3514795) (lf 3514795))) (node (node (lf 10551960965571011592206) (lf 107215269232704) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4094009373) (lf 963856087936057372) (lf 4094009373) (lf 4094009373)) (node (lf 1990819) (lf 1130480481410842632) (lf 1990819) (lf 1990819)) (node (lf 3227973) (lf 8707908112678497615880) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9597689991) (lf 711647910458277904) (lf 17181098006) (lf 9597689991)) (node (lf 828755251310133384) (lf 756683907872915472) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57730333745161) (lf 1080950779504394270) (lf 57730333745161) (lf 57730333745161)) (node (lf 130307833233580) (lf 137998776188950) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 9961448981879765196810) (lf 774708756574732316) (lf 130856380121176) (lf 9961448981879765196810)) (node (lf 7583670289) (lf 864777994168942616) (lf 7583670289) (lf 7583670289)) (node (lf 65426915254295) (lf 8265006130714777223212) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577872102) (lf 1130533261190987832) (lf 16577872102) (lf 16577872102))) (node (node (lf 30238650343447) (lf 900827139401121836) (lf 1153049060304551992) (lf 30238650343447)) (node (lf 3825655833) (lf 131948912214040) (lf 3825655833) (lf 3825655833)) (node (lf 6510321693) (lf 105558753935414) (lf 6510321693) (lf 6510321693)) (node (lf 3277079) (lf 675614715594063880) (lf 3277079) (lf 3277079))) (node (node (lf 1400995) (lf 963880277192015939) (lf 1400995) (lf 1400995)) (node (lf 516151) (lf 963856087936303132) (lf 516151) (lf 516151)) (node (lf 15638241445) (lf 1130533257969762312) (lf 15638241445) (lf 15638241445)) (node (lf 3391829) (lf 134149814779916) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 135249460641806) (lf 1597573)) (node (lf 1368103) (lf 702640708586242064) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 774706002426953758) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 137998105100300) (lf 16577798375) (lf 16577798375))) (node (node (lf 110510650499205) (lf 1008885487811190800) (lf 11006427172) (lf 110510650499205)) (node (lf 95119232770189) (lf 810727102864588816) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939107644646129676) (lf 864783491727278120) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194665) (lf 16846225512) (lf 7584194665) (lf 7584194665))) (node (node (lf 1140973581) (lf 1080953531236483100) (lf 8560036937906308562980) (lf 1140973581)) (node (lf 64325255864357) (lf 900814488306286616) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287348809) (lf 963865983540707374) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056427) (lf 129752774836294) (lf 2056427) (lf 2056427))) (node (node (lf 48929945329673) (lf 1080959579020197934) (lf 8707908156658962727000) (lf 48929945329673)) (node (lf 516147) (lf 7895963154052764991516) (lf 516147) (lf 516147)) (node (lf 14967038111) (lf 900825484228100160) (lf 14967038111) (lf 14967038111)) (node (lf 3162407) (lf 8707601867903835865096) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3342703) (lf 127553281785876) (lf 1409392645)) (node (lf 22542605918217) (lf 6346382602065745772560) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026930679425286276) (lf 7379508364282998194206) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108474212521) (lf 1130504671069667342) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7453250302387237781643) (lf 98966985670680) (lf 135251071254566) (lf 7453250302387237781643)) (node (lf 7449468967) (lf 900799095412162576) (lf 7449468967) (lf 7449468967)) (node (lf 6510157841) (lf 1080956277062467624) (lf 6510157841) (lf 6510157841)) (node (lf 16443662515) (lf 137999715713060) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 89620801486878) (lf 9076897052742051069988) (lf 12013707411)) (node (lf 134702322458773) (lf 98961147199512) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564376776) (lf 8265105211006091182126) (lf 14564376776) (lf 14564376776)) (node (lf 141303352131776) (lf 1130533264412213352) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 10478164998020038606868) (lf 5637693494) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1400987) (lf 8264925057125391384604) (lf 1400987) (lf 1400987)) (node (lf 1925349) (lf 1008916274136907848) (lf 1925349) (lf 1925349)) (node (lf 3391803) (lf 882780298453483528) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7231862348606289805445) (lf 3539325) (lf 9002983966861419020308) (lf 7231862348606289805445)) (node (lf 7046766601) (lf 7379409277394614468624) (lf 7046766601) (lf 7046766601)) (node (lf 57730333745223) (lf 8855301933377975222302) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315742797) (lf 85222083837972) (lf 7315742797) (lf 7315742797))) (node (node (lf 95118293049477) (lf 117660831105048) (lf 134153572876356) (lf 95118293049477)) (node (lf 7583686701) (lf 864776894657298456) (lf 7583686701) (lf 7583686701)) (node (lf 64327403610181) (lf 8264952087519248678956) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443654324) (lf 1062940781927301158) (lf 16443654324) (lf 16443654324))) (node (node (lf 99516339626131) (lf 92364077334563) (lf 9002893914660080746552) (lf 99516339626131)) (node (lf 93696104703966975552176150) (lf 1080969471201902616) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056415) (lf 8855337974269622157364) (lf 2056415) (lf 2056415)) (node (lf 3211529) (lf 6789032397843495747592) (lf 3211529) (lf 3211529))) (node (node (lf 105014031999119) (lf 963875884313002048) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953559213) (lf 864776895462899740) (lf 12953559213) (lf 12953559213)) (node (lf 7852597349) (lf 738675560167014408) (lf 7852597349) (lf 7852597349)) (node (lf 3211591) (lf 81373255860236) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208351879) (lf 878296495001272336) (lf 7969732112650693017622) (lf 11208351879)) (node (lf 1044936279962468488) (lf 774698304369164304) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128107668906121) (lf 7084324435803647606824) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449960495) (lf 1130537656955863062) (lf 7449960495) (lf 7449960495))) (node (node (lf 9731956875) (lf 810737553593761820) (lf 129757942218856) (lf 9731956875)) (node (lf 7583834129) (lf 963857187447488536) (lf 7583834129) (lf 7583834129)) (node (lf 103367511432038939215151126) (lf 8265042159511796252716) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805928259798) (lf 140754334187576) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 47832447049751) (lf 94563637682220) (lf 972885277557702724) (lf 47832447049751)) (node (lf 31339638497305) (lf 6346391615862070296604) (lf 31339638497305) (lf 31339638497305)) (node (lf 761933) (lf 109956263641142) (lf 761933) (lf 761933)) (node (lf 3375389) (lf 90169080578056) (lf 3375389) (lf 3375389))) (node (node (lf 88253503491431971867082756) (lf 10939433036) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575599) (lf 8855401011470265925660) (lf 12953575599) (lf 12953575599)) (node (lf 16443547845) (lf 140754333794312) (lf 16443547845) (lf 16443547845)) (node (lf 3539285) (lf 8560036924712169029644) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597575) (lf 3309923) (lf 8707691943194918322190) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 783705503086870544) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663171) (lf 8855211861385427648542) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 1130531059214909452) (lf 16577781927) (lf 16577781927))) (node (node (lf 900799099506311300) (lf 1080971122617221136) (lf 130852890460196) (lf 900799099506311300)) (node (lf 130303739076749) (lf 864770297587744784) (lf 130303739076749) (lf 130303739076749)) (node (lf 14899822734) (lf 1008898681950617640) (lf 14899822734) (lf 14899822734)) (node (lf 132507192107241) (lf 16846274670) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 139279) (lf 774708756708950046) (lf 9076545771971115532324) (lf 139279)) (node (lf 93091568025198314593337364) (lf 1008900880973791256) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973401625) (lf 864786791067549742) (lf 5973401625) (lf 5973401625)) (node (lf 208914457788476) (lf 134150821412934) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 10330573028832560988180) (lf 900818892459933748) (lf 8781713147352444665944) (lf 10330573028832560988180)) (node (lf 1564861) (lf 6641602571436743295004) (lf 1564861) (lf 1564861)) (node (lf 141302345490649) (lf 1008911876090331200) (lf 141302345490649) (lf 141302345490649)) (node (lf 3244331) (lf 7231871349203642138632) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630683653) (lf 3408249) (lf 135249863294996) (lf 4630683653)) (node (lf 7046766631) (lf 7084252365015470014480) (lf 7046766631) (lf 7046766631)) (node (lf 12027664485213765386246) (lf 864777994169139230) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1049465172316979368) (lf 1062934733740933134) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 24740957921293) (lf 105564055535640) (lf 118759604551736) (lf 24740957921293)) (node (lf 131403384971407) (lf 79170474967056) (lf 131403384971407) (lf 131403384971407)) (node (lf 1513262256455483408) (lf 8265105207707556298792) (lf 1513262256455483408) (lf 1513262256455483408)) (node (lf 2007157) (lf 1130533259848810532) (lf 2007157) (lf 2007157))) (node (node (lf 14161436819) (lf 86867056287774) (lf 8707691956389057855526) (lf 14161436819)) (node (lf 9002839869819446395028) (lf 105557411676184) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 761939) (lf 98961147215924) (lf 761939) (lf 761939)) (node (lf 3195139) (lf 1130538761970434152) (lf 3195139) (lf 3195139))) (node (node (lf 121506572181645) (lf 123151745310774) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548349) (lf 810733699934355484) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 123151745450060) (lf 1925351) (lf 1925351)) (node (lf 3375425) (lf 9002893888271801679880) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617319431) (lf 3441023) (lf 90170020102166) (lf 2617319431)) (node (lf 128104447402149) (lf 8855148803294062952464) (lf 128104447402149) (lf 128104447402149)) (node (lf 7047028805) (lf 8265042151815214858270) (lf 7047028805) (lf 7047028805)) (node (lf 7315497005) (lf 1130534358286712852) (lf 7315497005) (lf 7315497005))) (node (node (lf 774704907479523466) (lf 123158389325848) (lf 15570108486) (lf 774704907479523466)) (node (lf 4362461201) (lf 963856087935844376) (lf 4362461201) (lf 4362461201)) (node (lf 102762089264516544363790356) (lf 94563100704812) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 974963) (lf 1130537658029604902) (lf 974963) (lf 974963))) (node (node (lf 98966516703378) (lf 1008913530189774888) (lf 1098979471933358136) (lf 98966516703378)) (node (lf 31339772813353) (lf 1008916274136809496) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728667) (lf 1080962874132234292) (lf 1728667) (lf 1728667)) (node (lf 3457291) (lf 6789068426640514777096) (lf 3457291) (lf 3457291))) (node (node (lf 999903581552459918) (lf 1008913531800387648) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12684992669) (lf 8855301932278463594524) (lf 12684992669) (lf 12684992669)) (node (lf 7315693637) (lf 1130504670667014152) (lf 7315693637) (lf 7315693637)) (node (lf 3457357) (lf 91268860657676) (lf 3457357) (lf 3457357)))) (node (node (node (lf 40133852274697) (lf 89619861782544) (lf 747680006213517334) (lf 40133852274697)) (node (lf 90068884478223274941366282) (lf 774698306382430224) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127557845983368) (lf 8855211866882985787432) (lf 127557845983368) (lf 127557845983368)) (node (lf 132507192090799) (lf 11141341222) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 96217938927759) (lf 864776894858919964) (lf 130857722298476) (lf 96217938927759)) (node (lf 11216124835160998084624) (lf 810740295393411096) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 135804250415255) (lf 1080958476085723180) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986815065) (lf 1130531062973005892) (lf 7986815065) (lf 7986815065))) (node (node (lf 86871553228934) (lf 1080958476085649452) (lf 1107993268392083524) (lf 86871553228934)) (node (lf 4362543145) (lf 7379409283991684235292) (lf 4362543145) (lf 4362543145)) (node (lf 15034196124) (lf 1080973869248479286) (lf 15034196124) (lf 15034196124)) (node (lf 3490077) (lf 9127378952) (lf 3490077) (lf 3490077))) (node (node (lf 88255274414894044026257412) (lf 117660831105100) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 756691602441043998) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 698140415009931276) (lf 1892455) (lf 1892455)) (node (lf 3490135) (lf 1044912086343794700) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 286725) (lf 3539291) (lf 101164599672846) (lf 286725)) (node (lf 125905424130181) (lf 117653516222531) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115624304824) (lf 7895963155152276619294) (lf 106115624304824) (lf 106115624304824)) (node (lf 7986864231) (lf 747682759690207244) (lf 7986864231) (lf 7986864231))) (node (node (lf 79791760605869319544422404) (lf 900827137522073616) (lf 1153040261929697302) (lf 79791760605869319544422404)) (node (lf 15772016811) (lf 7084333429808762830864) (lf 15772016811) (lf 15772016811)) (node (lf 15772246155) (lf 8264925063722461151272) (lf 15772246155) (lf 15772246155)) (node (lf 1080995317913796782) (lf 16845930564) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11745222795) (lf 107212853313564) (lf 135255903092846) (lf 11745222795)) (node (lf 16308936883) (lf 92364614205464) (lf 16308936883) (lf 16308936883)) (node (lf 1108007568621101206) (lf 8855446056262632734764) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 7852466233) (lf 1130537660042870852) (lf 7852466233) (lf 7852466233))) (node (node (lf 13745439023113) (lf 900815593925050414) (lf 1153056757691367492) (lf 13745439023113)) (node (lf 12886417588) (lf 8855148809891132719132) (lf 12886417588) (lf 12886417588)) (node (lf 778327) (lf 117653516222518) (lf 778327) (lf 778327)) (node (lf 3490079) (lf 134149546344456) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597587) (lf 3342697) (lf 82473304375316) (lf 1597587)) (node (lf 1035923583082487970) (lf 79169937670160) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 97926090784102505085681668) (lf 783713201681711134) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047028777) (lf 1098963530625744908) (lf 7047028777) (lf 7047028777))) (node (node (lf 1006739467) (lf 107212987154456) (lf 107763280150566) (lf 1006739467)) (node (lf 1062952877763674252) (lf 1008885487811084304) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6510190665) (lf 900812289551695912) (lf 6510190665) (lf 6510190665)) (node (lf 132507124990184) (lf 2097403) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 79724190736521) (lf 89620801306654) (lf 9002839860469435924516) (lf 79724190736521)) (node (lf 134702591025331) (lf 95663149137944) (lf 134702591025331) (lf 134702591025331)) (node (lf 48933972287513) (lf 8265042160611307880494) (lf 48933972287513) (lf 48933972287513)) (node (lf 210014640521278) (lf 17181925446) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 221195) (lf 1008905283517022260) (lf 9076897090125446414440) (lf 221195)) (node (lf 1564851) (lf 774704903452196892) (lf 1564851) (lf 1564851)) (node (lf 140752589668568) (lf 8265105220901695832128) (lf 140752589668568) (lf 140752589668568)) (node (lf 3326259) (lf 9002758780282980319240) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 9002839851673342902292) (lf 13221568645)) (node (lf 2751766537) (lf 8855139796094808195088) (lf 2751766537) (lf 2751766537)) (node (lf 4899528773) (lf 1008893184392478750) (lf 4899528773) (lf 4899528773)) (node (lf 15906726091) (lf 10403086356) (lf 15906726091) (lf 15906726091))) (node (node (lf 81000834017446539126980612) (lf 5100560408) (lf 135252279214136) (lf 81000834017446539126980612)) (node (lf 1071961176664260774) (lf 8855446040869469945872) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5839167571) (lf 7895990184446622285868) (lf 5839167571) (lf 5839167571)) (node (lf 958549) (lf 1130504672680280102) (lf 958549) (lf 958549))) (node (node (lf 29139004497941) (lf 774711505823563816) (lf 1153049059096592422) (lf 29139004497941)) (node (lf 65424767508503) (lf 123151745204248) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827037) (lf 864790089602433076) (lf 1827037) (lf 1827037)) (node (lf 3350935) (lf 1130537662861443182) (lf 3350935) (lf 3350935))) (node (node (lf 8117414155484147122316) (lf 900827140743299136) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074925) (lf 900805692213346332) (lf 4094074925) (lf 4094074925)) (node (lf 1925315) (lf 1080987063388209236) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 1098953083654291464) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617434119) (lf 79169333690384) (lf 129752439291926) (lf 2617434119)) (node (lf 128105521160357) (lf 7084306408210998558736) (lf 128105521160357) (lf 128105521160357)) (node (lf 7047159881) (lf 1080950779504328734) (lf 7047159881) (lf 7047159881)) (node (lf 1080994218402152620) (lf 747682760361295894) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 25840603750411) (lf 711654507528044572) (lf 2097222) (lf 25840603750411)) (node (lf 7583670313) (lf 783713199668314136) (lf 7583670313) (lf 7583670313)) (node (lf 1761367) (lf 864785691555921964) (lf 1761367) (lf 1761367)) (node (lf 7986896951) (lf 1130522266074546232) (lf 7986896951) (lf 7986896951))) (node (node (lf 17044108140563) (lf 864785697394393132) (lf 1153040264211398712) (lf 17044108140563)) (node (lf 4362543159) (lf 131948912148504) (lf 4362543159) (lf 4362543159)) (node (lf 6510321749) (lf 8855446060660679245876) (lf 6510321749) (lf 6510321749)) (node (lf 3244303) (lf 1153002877594271752) (lf 3244303) (lf 3244303))) (node (node (lf 417827) (lf 109964249628744) (lf 417827) (lf 417827)) (node (lf 532543) (lf 963856087936237596) (lf 532543) (lf 532543)) (node (lf 15906709733) (lf 1044920334828765192) (lf 15906709733) (lf 15906709733)) (node (lf 3227987) (lf 127552744914956) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 129751902421006) (lf 1138821)) (node (lf 8412490009117514285188) (lf 131948912214083) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140750441922744) (lf 774706000950558750) (lf 140750441922744) (lf 140750441922744)) (node (lf 7986798631) (lf 882790748511567884) (lf 7986798631) (lf 7986798631))) (node (node (lf 110510650499207) (lf 79170474893328) (lf 91270471270436) (lf 110510650499207)) (node (lf 7315234853) (lf 810727101388193808) (lf 7315234853) (lf 7315234853)) (node (lf 5167947789) (lf 810740297540993064) (lf 5167947789) (lf 5167947789)) (node (lf 7584211049) (lf 14496784472) (lf 7584211049) (lf 7584211049))) (node (node (lf 11745353871) (lf 963856087936163868) (lf 17181884534) (lf 11745353871)) (node (lf 31339638579221) (lf 810742494416699416) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106603593) (lf 864786790262161454) (lf 48934106603593) (lf 48934106603593)) (node (lf 1693418338057388088) (lf 138003205521478) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 48929945346057) (lf 95668451049518) (lf 1099005860212703302) (lf 48929945346057)) (node (lf 516157) (lf 7084306414808068325404) (lf 516157) (lf 516157)) (node (lf 1843423) (lf 1080981565829988406) (lf 1843423) (lf 1843423)) (node (lf 3227941) (lf 6789140484234552836104) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409359877) (lf 3244399) (lf 107762072190996) (lf 1409359877)) (node (lf 1384489) (lf 1080943082922508304) (lf 1384489) (lf 1384489)) (node (lf 125907571875973) (lf 8855220868584682405918) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108608430249) (lf 140747891376140) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13624254603) (lf 94568939094040) (lf 129753513033766) (lf 13624254603)) (node (lf 3154468903) (lf 864770298930003984) (lf 3154468903) (lf 3154468903)) (node (lf 6510190609) (lf 92364614500392) (lf 6510190609) (lf 6510190609)) (node (lf 7986913395) (lf 882795697320525860) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731932296) (lf 878307491057238046) (lf 1044925280483328036) (lf 9731932296)) (node (lf 101716973625493) (lf 98959670804504) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973286937) (lf 963865983540953134) (lf 5973286937) (lf 5973286937)) (node (lf 17248944352) (lf 1130537661385048152) (lf 17248944352) (lf 17248944352))) (node (node (lf 1269899) (lf 105557613084726) (lf 1269899) (lf 1269899)) (node (lf 1466539) (lf 783712100693688348) (lf 1466539) (lf 1466539)) (node (lf 843811) (lf 1008916274136842312) (lf 843811) (lf 843811)) (node (lf 3408183) (lf 8560117987306438590472) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074183301) (lf 3441021) (lf 1044916484390305812) (lf 11074183301)) (node (lf 57727112224777) (lf 6641539514444890226704) (lf 57727112224777) (lf 57727112224777)) (node (lf 5973286983) (lf 864777995511398430) (lf 5973286983) (lf 5973286983)) (node (lf 9224444023324234301610) (lf 1130504671472320532) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 86321394720901) (lf 5637693464) (lf 127556503011396) (lf 86321394720901)) (node (lf 3154485289) (lf 783712100156669976) (lf 3154485289) (lf 3154485289)) (node (lf 16309182611) (lf 810742496027377708) (lf 16309182611) (lf 16309182611)) (node (lf 7852433461) (lf 1130522264866586662) (lf 7852433461) (lf 7852433461))) (node (node (lf 46731190509573) (lf 92369915920424) (lf 1153056755678101542) (lf 46731190509573)) (node (lf 93694038668630720082395158) (lf 105558753935384) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810587) (lf 900818886621462580) (lf 1810587) (lf 1810587)) (node (lf 3547567) (lf 140753998102555) (lf 3547567) (lf 3547567))) (node (node (lf 10551960982613777399830) (lf 105564055699520) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 499757) (lf 1008892084880850972) (lf 499757) (lf 499757)) (node (lf 8929278100447367282850) (lf 1130484879457419272) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293509) (lf 9003056017858387312648) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10134560903) (lf 878288798419763216) (lf 6789140491931134230550) (lf 10134560903)) (node (lf 1044936279962468516) (lf 8855193839290336739344) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128107668906181) (lf 8855401012569777553438) (lf 128107668906181) (lf 128107668906181)) (node (lf 131957302001836) (lf 1044920335768289302) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 9961448981879765196806) (lf 783715955829489692) (lf 134154915053656) (lf 9961448981879765196806)) (node (lf 4362412049) (lf 900806791724777496) (lf 4362412049) (lf 4362412049)) (node (lf 65426780905495) (lf 8855301941074556616748) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577872086) (lf 1130534360702631992) (lf 16577872086) (lf 16577872086))) (node (node (lf 47830836387863) (lf 94568939356204) (lf 9003074058645175894072) (lf 47830836387863)) (node (lf 35737953542185) (lf 1008923970718318616) (lf 35737953542185) (lf 35737953542185)) (node (lf 6241820749) (lf 963875879145439286) (lf 6241820749) (lf 6241820749)) (node (lf 3408153) (lf 9002686722688942260232) (lf 3408153) (lf 3408153))) (node (node (lf 1466531) (lf 963880284506996808) (lf 1466531) (lf 1466531)) (node (lf 4228243487) (lf 1008892084881096732) (lf 4228243487) (lf 4228243487)) (node (lf 16443613413) (lf 1130534357481406472) (lf 16443613413) (lf 16443613413)) (node (lf 3424597) (lf 135249326424076) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138823) (lf 3162467) (lf 17181032462) (lf 1138823)) (node (lf 30239724216359) (lf 711647907975200784) (lf 30239724216359) (lf 30239724216359)) (node (lf 614467) (lf 774706002963824670) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 972862741059141644) (lf 15638257831) (lf 15638257831))) (node (node (lf 110512261111941) (lf 1080943082922598416) (lf 118758262374436) (lf 110512261111941)) (node (lf 130303739125925) (lf 810727103401459728) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040681615) (lf 900812289283113000) (lf 16040681615) (lf 16040681615)) (node (lf 7584194665) (lf 15838961772) (lf 7584194665) (lf 7584194665))) (node (node (lf 1140973581) (lf 1080949679992627228) (lf 8707610890496253411364) (lf 1140973581)) (node (lf 64325255864341) (lf 94563100622872) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510288983) (lf 1008901980485500974) (lf 6510288983) (lf 6510288983)) (node (lf 208914994790492) (lf 138004547862598) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 48932092846101) (lf 1080971124630487086) (lf 8781695132953935151192) (lf 48932092846101)) (node (lf 516123) (lf 8264898035527627112476) (lf 516123) (lf 516123)) (node (lf 1826975) (lf 8265042170506912530496) (lf 1826975) (lf 1826975)) (node (lf 3227943) (lf 9002749773083725561864) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 129752305074196) (lf 2483134469)) (node (lf 57727112241189) (lf 6420169578360718196752) (lf 57727112241189) (lf 57727112241189)) (node (lf 1026930679425286276) (lf 810734799982854174) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789159081) (lf 85221681184782) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1155085) (lf 10939187224) (lf 17181229094) (lf 1155085)) (node (lf 7449468943) (lf 900799095949033488) (lf 7449468943) (lf 7449468943)) (node (lf 7583899665) (lf 963862685006069800) (lf 7583899665) (lf 7583899665)) (node (lf 16577880243) (lf 1044925283906158628) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161191059) (lf 86866519416862) (lf 1153055656032239652) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 98961684070424) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159866687688) (lf 8855446057362144362542) (lf 123159866687688) (lf 123159866687688)) (node (lf 141303352131776) (lf 1071984265065775208) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 10478164998020038606860) (lf 117653516083254) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056363) (lf 810733698457960476) (lf 2056363) (lf 2056363)) (node (lf 1990885) (lf 1080973869248577608) (lf 1990885) (lf 1990885)) (node (lf 3506491) (lf 7969876220142187741192) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 3359103) (lf 1153040261795479572) (lf 1105927)) (node (lf 57728185999369) (lf 711647911062257680) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933166964745) (lf 900806791993557022) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584194637) (lf 1044920335634071572) (lf 7584194637) (lf 7584194637))) (node (node (lf 6346382602072256233604) (lf 123151745048600) (lf 135253084520516) (lf 6346382602072256233604)) (node (lf 4362461225) (lf 900805692213133336) (lf 4362461225) (lf 4362461225)) (node (lf 48933972254741) (lf 8855247897879028072492) (lf 48933972254741) (lf 48933972254741)) (node (lf 134706416615604) (lf 1130533259983028262) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 99516339626117) (lf 107213658619944) (lf 1153029269094957112) (lf 99516339626117)) (node (lf 93696104730989123407757334) (lf 109956263641112) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826971) (lf 98961684267060) (lf 1826971) (lf 1826971)) (node (lf 3227913) (lf 1152998479547695112) (lf 3227913) (lf 3227913))) (node (node (lf 855771350710796430) (lf 963875879145463872) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559197) (lf 864776895999770652) (lf 12953559197) (lf 12953559197)) (node (lf 7047258181) (lf 1130493675550572552) (lf 7047258181) (lf 7047258181)) (node (lf 3227975) (lf 82472767504396) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208417415) (lf 783715955024183312) (lf 8560027923010472411158) (lf 11208417415)) (node (lf 1044936279962452104) (lf 7084324422609508073488) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 127557845983428) (lf 7379472340983537303592) (lf 127557845983428) (lf 127557845983428)) (node (lf 7449927727) (lf 1130538756467507222) (lf 7449927727) (lf 7449927727))) (node (node (lf 87420906365063) (lf 89620667088924) (lf 134155988795496) (lf 87420906365063)) (node (lf 11216124835161132335144) (lf 1008893184392282136) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 103367511432038389123694614) (lf 94563637755948) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986913385) (lf 107762541969476) (lf 7986913385) (lf 7986913385))) (node (node (lf 84023517546404981246148614) (lf 1008900885470511148) (lf 1044942872669372484) (lf 84023517546404981246148614)) (node (lf 3825639465) (lf 6641539521041959993372) (lf 3825639465) (lf 3825639465)) (node (lf 6241755165) (lf 109956800512054) (lf 6241755165) (lf 6241755165)) (node (lf 3391773) (lf 91268592222216) (lf 3391773) (lf 3391773))) (node (node (lf 88255274414894044227608610) (lf 5637767235) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953575583) (lf 8855446047466539712540) (lf 12953575583) (lf 12953575583)) (node (lf 16443547813) (lf 1130481581190922252) (lf 16443547813) (lf 16443547813)) (node (lf 3359063) (lf 7231952416195958210572) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204363) (lf 3178857) (lf 9002839848374808018958) (lf 1204363)) (node (lf 96218610196615) (lf 810727101253746704) (lf 96218610196615) (lf 96218610196615)) (node (lf 1728707) (lf 6641611579735509680158) (lf 1728707) (lf 1728707)) (node (lf 1108016365787996326) (lf 1062934733606715404) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 7379454313395251101828) (lf 89620666875928) (lf 134151425392676) (lf 7379454313395251101828)) (node (lf 130304812884109) (lf 900799095143579664) (lf 130304812884109) (lf 130304812884109)) (node (lf 15973564558) (lf 7379562412976084877352) (lf 15973564558) (lf 15973564558)) (node (lf 141303419363565) (lf 16375832692) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1140957193) (lf 774706001822973982) (lf 1153012775078117412) (lf 1140957193)) (node (lf 93091568025196665124454420) (lf 1080958476085461016) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287332425) (lf 864786791604420654) (lf 53332287332425) (lf 53332287332425)) (node (lf 1711431637323710524) (lf 138005084799046) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10330573028832560988168) (lf 98966985867316) (lf 9076897081329353392216) (lf 10330573028832560988168)) (node (lf 1548467) (lf 774704901438930972) (lf 1548467) (lf 1548467)) (node (lf 141302345474265) (lf 1080969471202000960) (lf 141302345474265) (lf 141302345474265)) (node (lf 3457325) (lf 747672309632122888) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630814725) (lf 3424633) (lf 17181081620) (lf 4630814725)) (node (lf 31338833174537) (lf 7379400270195359711248) (lf 31338833174537) (lf 31338833174537)) (node (lf 12027736542807803314182) (lf 900806791724974110) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1080992019110232232) (lf 1130534357884059662) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 42333143965709) (lf 105557613084696) (lf 127555697705016) (lf 42333143965709)) (node (lf 105015105872015) (lf 1008885487811264528) (lf 105015105872015) (lf 105015105872015)) (node (lf 1513271052548505616) (lf 8855401018067335692328) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 958579) (lf 1130534359360454692) (lf 958579) (lf 958579))) (node (node (lf 7748434236364146507923) (lf 963857187447791646) (lf 8560172046994641551398) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 109955995058200) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778323) (lf 98961684086836) (lf 778323) (lf 778323)) (node (lf 3219847) (lf 140754334580840) (lf 3219847) (lf 3219847))) (node (node (lf 846763051944411276) (lf 123158389325878) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362575925) (lf 810733700471226396) (lf 4362575925) (lf 4362575925)) (node (lf 1990887) (lf 131948912214092) (lf 1990887) (lf 1990887)) (node (lf 3408193) (lf 1153029265873731592) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4764803079) (lf 3506559) (lf 91269531746326) (lf 4764803079)) (node (lf 101716168335497) (lf 6346436645261274316816) (lf 101716168335497) (lf 101716168335497)) (node (lf 4899512329) (lf 8855337962174994251806) (lf 4899512329) (lf 4899512329)) (node (lf 110016382146554406048989228) (lf 1130537656821645332) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 774704907278172292) (lf 131952334995480) (lf 15838576710) (lf 774704907278172292)) (node (lf 7583834159) (lf 1008892084880637976) (lf 7583834159) (lf 7583834159)) (node (lf 102762974726248130400632852) (lf 963864884029079596) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974951) (lf 1130538757541249062) (lf 974951) (lf 974951))) (node (node (lf 98966046916740) (lf 783720904101576748) (lf 140749836959800) (lf 98966046916740)) (node (lf 31339772813337) (lf 1080973869248479256) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056395) (lf 963869282075836468) (lf 2056395) (lf 2056395)) (node (lf 3490059) (lf 7231790284410349322248) (lf 3490059) (lf 3490059))) (node (node (lf 8191210140077751713934) (lf 1080969474624847936) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564735) (lf 900805692481929244) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 882790748243132424) (lf 7315693605) (lf 7315693605)) (node (lf 3178833) (lf 101164465455116) (lf 3178833) (lf 3178833)))) (node (node (node (lf 40134926016521) (lf 79169333936144) (lf 9076545764274534137878) (lf 40134926016521)) (node (lf 11745468587) (lf 8264916043329066860560) (lf 11745468587) (lf 11745468587)) (node (lf 1044953874296242312) (lf 7084333443002902364200) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16175194343) (lf 16845684774) (lf 16175194343) (lf 16175194343))) (node (node (lf 10671497359) (lf 900809546141335580) (lf 134156257230956) (lf 10671497359)) (node (lf 1466419) (lf 92362600939544) (lf 1466419) (lf 1466419)) (node (lf 1108007568621101266) (lf 963864884029325356) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 7986815033) (lf 1062957274601717828) (lf 7986815033) (lf 7986815033))) (node (node (lf 963857191810515078) (lf 810743601377476654) (lf 8560262135479863541828) (lf 963857191810515078)) (node (lf 4362543129) (lf 711654508132024348) (lf 4362543129) (lf 4362543129)) (node (lf 1826911) (lf 5637767222) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 118756383326216) (lf 3522845) (lf 3522845))) (node (node (lf 99517413531813) (lf 123151745384515) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362575929) (lf 7084306415907579953182) (lf 4362575929) (lf 4362575929)) (node (lf 7449944167) (lf 10403020812) (lf 7449944167) (lf 7449944167)) (node (lf 3359067) (lf 9003074034455920082956) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 107761669537806) (lf 90119)) (node (lf 99517413499013) (lf 117660831105108) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151800) (lf 8264898036627138740254) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927751) (lf 1130494775330652172) (lf 7449927751) (lf 7449927751))) (node (node (lf 79791760605869320014209030) (lf 89619861962768) (lf 8781713111068560949270) (lf 79791760605869320014209030)) (node (lf 8633859947400709554314) (lf 7379481334988652527632) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5167996997) (lf 7084360464600666636328) (lf 5167996997) (lf 5167996997)) (node (lf 1974385) (lf 573467) (lf 1974385) (lf 1974385))) (node (node (lf 96217938911367) (lf 89620667334684) (lf 17181818990) (lf 96217938911367)) (node (lf 16308920467) (lf 1008898681950502936) (lf 16308920467) (lf 16308920467)) (node (lf 1108007568553951382) (lf 810743596075876398) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7047159865) (lf 1130538759554515012) (lf 7047159865) (lf 7047159865))) (node (node (lf 31337759301653) (lf 900827139535339566) (lf 1044953867785797702) (lf 31337759301653)) (node (lf 12416614568) (lf 6346436651858344083484) (lf 12416614568) (lf 12416614568)) (node (lf 6376054815) (lf 123151745450038) (lf 6376054815) (lf 6376054815)) (node (lf 3522847) (lf 135249057988616) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7158066364012550996100) (lf 3195245) (lf 90169885884436) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 79170474541072) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681079912863791333380) (lf 783713202218582046) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807456308923179341512744) (lf 1130537656284774412) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 80396297311661228071944203) (lf 92369915805720) (lf 11140644902) (lf 80396297311661228071944203)) (node (lf 8707709974640019669132) (lf 1080943082922754064) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7583932489) (lf 900812290088566824) (lf 7583932489) (lf 7583932489)) (node (lf 140753663541484) (lf 747687708499165220) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 79724123619464) (lf 86865915330590) (lf 882795691616272420) (lf 79724123619464)) (node (lf 103916265447589) (lf 963865983540641816) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973385241) (lf 95663149383726) (lf 5973385241) (lf 5973385241)) (node (lf 210014103650366) (lf 1130531064315183192) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1286299) (lf 1008905279020490804) (lf 9076897093423981297774) (lf 1286299)) (node (lf 1564843) (lf 7895981168451274506268) (lf 1564843) (lf 1564843)) (node (lf 140752589652184) (lf 8855401031261475225664) (lf 140752589652184) (lf 140752589652184)) (node (lf 3391797) (lf 1153012773199069192) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000375941) (lf 3375485) (lf 1153022669609173012) (lf 10000375941)) (node (lf 7046766629) (lf 6198817656675055681552) (lf 7046766629) (lf 7046766629)) (node (lf 48933166964805) (lf 1080950779504148510) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726059) (lf 738675560972320788) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321394720907) (lf 5100822552) (lf 17181376568) (lf 86321394720907)) (node (lf 1071952929991475342) (lf 711654505045000216) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102158438002440724053245970) (lf 8264925065921484406828) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 958517) (lf 1130511269750145062) (lf 958517) (lf 958517))) (node (node (lf 46731190542357) (lf 878296496611885096) (lf 1153052357631524902) (lf 46731190542357)) (node (lf 65424633258023) (lf 131948911968280) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810643) (lf 864790090139303988) (lf 1810643) (lf 1810643)) (node (lf 3416479) (lf 1130538762373087342) (lf 3416479) (lf 3416479))) (node (node (lf 1302559) (lf 105564055633984) (lf 1302559) (lf 1302559)) (node (lf 4094074909) (lf 85767007682588) (lf 4094074909) (lf 4094074909)) (node (lf 1925283) (lf 8855446079352376918102) (lf 1925283) (lf 1925283)) (node (lf 3178821) (lf 8560262102494514708488) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764917767) (lf 702640711203520528) (lf 130851950936086) (lf 4764917767)) (node (lf 128104447385737) (lf 7379454313390888255504) (lf 128104447385737) (lf 128104447385737)) (node (lf 5973286921) (lf 963857187447930910) (lf 5973286921) (lf 5973286921)) (node (lf 1080994218402152620) (lf 1130511268676403222) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 25840603750407) (lf 878288799225069596) (lf 127557845188696) (lf 25840603750407)) (node (lf 4362444817) (lf 810734797835190296) (lf 4362444817) (lf 4362444817)) (node (lf 65426915254343) (lf 864785692092792876) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986667575) (lf 1044936279022436408) (lf 7986667575) (lf 7986667575))) (node (node (lf 30238247673875) (lf 864785690951942188) (lf 9003056044246666379320) (lf 30238247673875)) (node (lf 31339772715033) (lf 117653516222488) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510321741) (lf 900825483422728246) (lf 6510321741) (lf 6510321741)) (node (lf 3277077) (lf 82472499068936) (lf 3277077) (lf 3277077))) (node (node (lf 1351843) (lf 109956800512067) (lf 1351843) (lf 1351843)) (node (lf 4228309039) (lf 1008892084881031196) (lf 4228309039) (lf 4228309039)) (node (lf 16443580645) (lf 1130531058946473992) (lf 16443580645) (lf 16443580645)) (node (lf 3342675) (lf 129751768203276) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 130851414065166) (lf 1204357)) (node (lf 8412526037914533249156) (lf 1008923970718318659) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 140750441906360) (lf 7084324430306089467934) (lf 140750441906360) (lf 140750441906360)) (node (lf 6912794663) (lf 1130511268005314572) (lf 6912794663) (lf 6912794663))) (node (node (lf 110512261111943) (lf 1008885487810928656) (lf 101166076067876) (lf 110512261111943)) (node (lf 7315234829) (lf 7084360451406527102992) (lf 7315234829) (lf 7315234829)) (node (lf 7315496973) (lf 7896017203845363302440) (lf 7315496973) (lf 7315496973)) (node (lf 7584211049) (lf 16846094424) (lf 7584211049) (lf 7584211049))) (node (node (lf 6420178585566483398790) (lf 1008895937198424092) (lf 6789149506826970382372) (lf 6420178585566483398790)) (node (lf 64324987412517) (lf 94561624227864) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973401685) (lf 900815587817996334) (lf 5973401685) (lf 5973401685)) (node (lf 1693417238545760312) (lf 127553751547974) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 48932092846103) (lf 1008901984982138926) (lf 1108013059601662022) (lf 48932092846103)) (node (lf 499763) (lf 756690504405811228) (lf 499763) (lf 499763)) (node (lf 15101321375) (lf 1080987063388209206) (lf 15101321375) (lf 15101321375)) (node (lf 3309861) (lf 7969732104954111623176) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 9932685332) (lf 2483101701)) (node (lf 2751782949) (lf 5829873768000938803216) (lf 2751782949) (lf 2751782949)) (node (lf 125357748953282) (lf 810734797969588254) (lf 125357748953282) (lf 125357748953282)) (node (lf 132506789388489) (lf 10403037198) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476787339) (lf 95660598911000) (lf 130853024677926) (lf 11476787339)) (node (lf 7449468971) (lf 8265006115321614434320) (lf 7449468971) (lf 7449468971)) (node (lf 7583932433) (lf 963862685006004264) (lf 7583932433) (lf 7583932433)) (node (lf 16577896691) (lf 1130511269615927332) (lf 16577896691) (lf 16577896691))) (node (node (lf 1543675923) (lf 900806791725080606) (lf 8560262117887677497380) (lf 1543675923)) (node (lf 134702591025317) (lf 864790088797028376) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709622509769) (lf 1008901980485746734) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248944320) (lf 1130538760896692312) (lf 17248944320) (lf 17248944320))) (node (node (lf 1286173) (lf 109964249595958) (lf 1286173) (lf 1286173)) (node (lf 1466523) (lf 783712102706954268) (lf 1466523) (lf 1466523)) (node (lf 106994141370981130044981282) (lf 1080973869248512072) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424567) (lf 9076626821371245559816) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221666949) (lf 3473789) (lf 1098959680724058132) (lf 13221666949)) (node (lf 3825541129) (lf 711647909585862672) (lf 3825541129) (lf 3825541129)) (node (lf 7047028807) (lf 7896071241543333707806) (lf 7047028807) (lf 7047028807)) (node (lf 1941613) (lf 882790749048438804) (lf 1941613) (lf 1941613))) (node (node (lf 95117487743109) (lf 13086916632) (lf 129755526299716) (lf 95117487743109)) (node (lf 4362461229) (lf 810733698323546136) (lf 4362461229) (lf 4362461229)) (node (lf 1089988771729391762) (lf 810742496564248620) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443654372) (lf 1044926383417786406) (lf 16443654372) (lf 16443654372))) (node (node (lf 46732801187861) (lf 864783498371137576) (lf 8560172056890246201400) (lf 46732801187861)) (node (lf 93696104730989123407855654) (lf 963875879145439256) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827027) (lf 900818887158333492) (lf 1827027) (lf 1827027)) (node (lf 3383707) (lf 140754334695542) (lf 3383707) (lf 3383707))) (node (node (lf 10551960982613777399822) (lf 105558753960000) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 499741) (lf 1080949679992520732) (lf 499741) (lf 499741)) (node (lf 1876069) (lf 10402988040) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 1153049057083326472) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208302727) (lf 756694357259911184) (lf 7231862349700968775702) (lf 11208302727)) (node (lf 1044928033423917192) (lf 6420241635954756255760) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 119310502109321) (lf 8855446048566051340318) (lf 119310502109321) (lf 119310502109321)) (node (lf 1957999) (lf 1130533258909286422) (lf 1957999) (lf 1957999))) (node (node (lf 87420906365067) (lf 783712101566103580) (lf 135254426697816) (lf 87420906365067)) (node (lf 7583834153) (lf 86866519113752) (lf 7583834153) (lf 7583834153)) (node (lf 103367511432038939215151174) (lf 900814488574951468) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135805928259798) (lf 1130537659237564472) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 47832447000599) (lf 107213927055404) (lf 9076897063737167347768) (lf 47832447000599)) (node (lf 35737953542169) (lf 1080981565829988376) (lf 35737953542169) (lf 35737953542169)) (node (lf 761941) (lf 1008911876090232886) (lf 761941) (lf 761941)) (node (lf 3424537) (lf 9076473698983914684424) (lf 3424537) (lf 3424537))) (node (node (lf 1351717) (lf 1080973869248479299) (lf 1351717) (lf 1351717)) (node (lf 516143) (lf 1080949679992766492) (lf 516143) (lf 516143)) (node (lf 15906676933) (lf 1130537656016338952) (lf 15906676933) (lf 15906676933)) (node (lf 3473749) (lf 17181016076) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204359) (lf 3195235) (lf 6789140487533087719438) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 756683904919994384) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 680003) (lf 7895981169550786134046) (lf 680003) (lf 680003)) (node (lf 16577847527) (lf 1130522263121756172) (lf 16577847527) (lf 16577847527))) (node (node (lf 110512261177481) (lf 1080953530431176720) (lf 127554355527716) (lf 110512261177481)) (node (lf 130303739125901) (lf 8264952072126085890064) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040845455) (lf 92364077449256) (lf 16040845455) (lf 16040845455)) (node (lf 925805) (lf 16846258284) (lf 925805) (lf 925805))) (node (node (lf 1140973577) (lf 1080971123422527516) (lf 8781397866791225835556) (lf 1140973577)) (node (lf 64324987297813) (lf 94563637493784) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287348761) (lf 1080959575597170734) (lf 53332287348761) (lf 53332287348761)) (node (lf 208914994790460) (lf 130852286480454) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 48932092846089) (lf 98966985687092) (lf 9003056061838852423768) (lf 48932092846089)) (node (lf 417835) (lf 8855193845887406506012) (lf 417835) (lf 417835)) (node (lf 1843297) (lf 105558754033728) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 1153011673687425032) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 130851816718356) (lf 4630618117)) (node (lf 3825541159) (lf 6641530507245635469328) (lf 3825541159) (lf 3825541159)) (node (lf 125357547602052) (lf 8264952079822667284510) (lf 125357547602052) (lf 125357547602052)) (node (lf 1080992019110461640) (lf 1044920335231418382) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 24740957888523) (lf 4496736280) (lf 107764488110136) (lf 24740957888523)) (node (lf 61026049810471) (lf 8265042144118633463824) (lf 61026049810471) (lf 61026049810471)) (node (lf 7584096273) (lf 1008898681950863400) (lf 7584096273) (lf 7584096273)) (node (lf 16309182643) (lf 1130531060825522212) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013723795) (lf 107212987531294) (lf 1153056755543883812) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 1008905279020367896) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15034163400) (lf 864790088797044788) (lf 15034163400) (lf 15034163400)) (node (lf 3162371) (lf 1130534363923857512) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663780156267462668) (lf 117660831105078) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056347) (lf 7084360458003596869660) (lf 2056347) (lf 2056347)) (node (lf 1876163) (lf 8855446071655795523656) (lf 1876163) (lf 1876163)) (node (lf 3522875) (lf 8560172030501967134728) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1006706695) (lf 3383707) (lf 9003074038853966594068) (lf 1006706695)) (node (lf 101716168335525) (lf 711647911599128592) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259986953) (lf 900806792530427934) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584194605) (lf 1130531059751780372) (lf 7584194605) (lf 7584194605))) (node (node (lf 702640716170477700) (lf 123156241842200) (lf 17181474884) (lf 702640716170477700)) (node (lf 3154452497) (lf 85767007469592) (lf 3154452497) (lf 3154452497)) (node (lf 64327135043605) (lf 864785690750533676) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443539636) (lf 1071947981182058534) (lf 16443539636) (lf 16443539636))) (node (node (lf 810733704834072708) (lf 92369916166184) (lf 1044936275599605816) (lf 810733704834072708)) (node (lf 1515577) (lf 109956800512024) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 963869282075770932) (lf 1728715) (lf 1728715)) (node (lf 3293449) (lf 78074452492296) (lf 3293449) (lf 3293449))) (node (node (lf 999886538786652302) (lf 1008911880586788928) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12685058221) (lf 7896071240443822080028) (lf 12685058221) (lf 12685058221)) (node (lf 7047258149) (lf 747682759421771784) (lf 7047258149) (lf 7047258149)) (node (lf 3293511) (lf 6051207673089068548108) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122313) (lf 878297594512916496) (lf 9002749780780306956310) (lf 1122313)) (node (lf 1400875) (lf 7379472327789397770256) (lf 1400875) (lf 1400875)) (node (lf 118760746287240) (lf 774711499985092648) (lf 118760746287240) (lf 118760746287240)) (node (lf 13503521126143666995246) (lf 11007123492) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 96216999387271) (lf 85766403702812) (lf 135255500439656) (lf 96216999387271)) (node (lf 11216124825265393434640) (lf 1080950779503951896) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 119311441748119) (lf 963864884029259820) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986913369) (lf 138001863196740) (lf 7986913369) (lf 7986913369))) (node (node (lf 118208171532435) (lf 1008900880973979692) (lf 1062957271447289924) (lf 118208171532435)) (node (lf 3825639449) (lf 711654506655629340) (lf 3825639449) (lf 3825639449)) (node (lf 761885) (lf 963880277192015926) (lf 761885) (lf 761885)) (node (lf 3440925) (lf 101164197019656) (lf 3440925) (lf 3440925))) (node (node (lf 88255274378863047984037892) (lf 13086916684) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 6346436652957855711262) (lf 12819226783) (lf 12819226783)) (node (lf 15369543845) (lf 698139315498287116) (lf 15369543845) (lf 15369543845)) (node (lf 3408215) (lf 8707691942095406694412) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335435) (lf 3211625) (lf 8707908115977032499214) (lf 1335435)) (node (lf 127005338443943) (lf 79168461275152) (lf 127005338443943) (lf 127005338443943)) (node (lf 1613893) (lf 783713200205316126) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 1130533258238197772) (lf 1908841) (lf 1908841))) (node (node (lf 900812293645844612) (lf 85766403489816) (lf 135250937036836) (lf 900812293645844612)) (node (lf 846771849111306380) (lf 79169937915920) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130856783528078) (lf 864783492532666408) (lf 130856783528078) (lf 130856783528078)) (node (lf 141303419363561) (lf 16846323828) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1140957193) (lf 783715955963707422) (lf 7231952429390097743908) (lf 1140957193)) (node (lf 93091568025198314593222676) (lf 95661135872024) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510288981) (lf 8265006131814288850990) (lf 6510288981) (lf 6510288981)) (node (lf 7986864191) (lf 135250333057094) (lf 7986864191) (lf 7986864191))) (node (node (lf 10330573028832560971784) (lf 107214463926324) (lf 1153056759033544792) (lf 10330573028832560971784)) (node (lf 1548459) (lf 7084324429206577840156) (lf 1548459) (lf 1548459)) (node (lf 1153045214564942040) (lf 963875879145603136) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178801) (lf 7969741112153366380552) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 7231952420594004721684) (lf 9463472261)) (node (lf 57728185999399) (lf 702640711807500304) (lf 57728185999399) (lf 57728185999399)) (node (lf 98531217821732469624815622) (lf 86866519310366) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080992018976014504) (lf 1098963530759962638) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 42334217707533) (lf 107215269134360) (lf 129754720993336) (lf 42334217707533)) (node (lf 131404458746023) (lf 1080943082922934288) (lf 131404458746023) (lf 131404458746023)) (node (lf 1513271053890682896) (lf 8855446054063609479208) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 7852679253) (lf 1130537657895387172) (lf 7852679253) (lf 7852679253))) (node (node (lf 1220629) (lf 963877533244899358) (lf 1071947978161831974) (lf 1220629)) (node (lf 9002857885867424645268) (lf 5100716056) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778267) (lf 1008905279020384308) (lf 778267) (lf 778267)) (node (lf 3227907) (lf 1071986464089030764) (lf 3227907) (lf 3227907))) (node (node (lf 990878240020267148) (lf 131952334995510) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575917) (lf 8264952078723155656732) (lf 4362575917) (lf 4362575917)) (node (lf 1892547) (lf 1080987063388209228) (lf 1892547) (lf 1892547)) (node (lf 3440961) (lf 972852292208869384) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1543626759) (lf 3539327) (lf 101165136543766) (lf 1543626759)) (node (lf 128105521160359) (lf 6420223621556246741008) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333745221) (lf 86867056361502) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507057873069) (lf 1130538756333289492) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 774704907479523460) (lf 131948912074776) (lf 15972810822) (lf 774704907479523460)) (node (lf 7583686673) (lf 1080949679992307736) (lf 7583686673) (lf 7583686673)) (node (lf 102762974708232082422267924) (lf 1008900880973873196) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974935) (lf 140754334040102) (lf 974935) (lf 974935))) (node (node (lf 810733704834072708) (lf 878297596391964716) (lf 8560262128882793775160) (lf 810733704834072708)) (node (lf 3825655861) (lf 5637767192) (lf 3825655861) (lf 3825655861)) (node (lf 1663131) (lf 1008905279020630068) (lf 1663131) (lf 1663131)) (node (lf 3195149) (lf 666607516339306504) (lf 3195149) (lf 3195149))) (node (node (lf 303139) (lf 109956263641123) (lf 303139) (lf 303139)) (node (lf 4362592311) (lf 900805693018800156) (lf 4362592311) (lf 4362592311)) (node (lf 7852564549) (lf 1130511267736879112) (lf 7852564549) (lf 7852564549)) (node (lf 3211601) (lf 107761535320076) (lf 3211601) (lf 3211601)))) (node (node (node (lf 79790579942186610048679940) (lf 864780748316999696) (lf 9076626829067826954262) (lf 79790579942186610048679940)) (node (lf 11611234443) (lf 8855211853688846254096) (lf 11611234443) (lf 11611234443)) (node (lf 7181279307) (lf 7379481348182792060968) (lf 7181279307) (lf 7181279307)) (node (lf 132507192058031) (lf 12349300792) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11745239183) (lf 900805692213452828) (lf 135255768875116) (lf 11745239183)) (node (lf 3691421747) (lf 864783491727163416) (lf 3691421747) (lf 3691421747)) (node (lf 999917878962176150) (lf 1008900880974118956) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 7986683961) (lf 1130533261996294212) (lf 7986683961) (lf 7986683961))) (node (node (lf 117658348609682) (lf 95668450803758) (lf 9076843027138708570180) (lf 117658348609682)) (node (lf 3825541145) (lf 711654508668895260) (lf 3825541145) (lf 3825541145)) (node (lf 6510338135) (lf 117653516156982) (lf 6510338135) (lf 6510338135)) (node (lf 3359007) (lf 127552476479496) (lf 3359007) (lf 3359007))) (node (node (lf 95119098552453) (lf 131948912148547) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441187619047702584) (lf 7379454321087469649950) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986815079) (lf 16845471756) (lf 7986815079) (lf 7986815079)) (node (lf 3391835) (lf 82472901722126) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p33918 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21a993c759264b1ee43ec919ca647489c3e945058a0a1e62990c8070f2d1ce639c87c689f3185c8fd85c30d0913de27c84f70ac14c7e93f881ca63b0acc10b531b8cca4c662e186cea62f10442ef84d3085114163dc87d90879140e281854f0a094c562f99288a39310648e4482f869620ba989c60b09da10fa988c823261f02143abc8070ead4c36036809ea61700fc09286f0a613179c31d526b83be49aa417c1e1105d1e563ca8765906e1d92983c00f001605ea982c00b02f94c0e0f0823d042e4ac4042482f8c06019410c476b905e1daa980c269067f11cc050433b867e0e7419d52ff834616041f887252376073297ec59109f94bee2c585a0999316342d1418387860f34664417f8306005c0bf52f9a5f24bec84b824921794bee1268255211d4be67bf8f7704963dca97bd10b21420c5c81e46d79eb23e1418b8f728da7079c024820a86b70dcc1ad836d167519b61bf837b165d19a636b85b50da516ce33685b30cd11e7641a879ca5eb128424c80b1021d4bce2fb8210a5e302a406a41db87420e6c2c781daa5df040c01352ed867a0e12115c3f704554bae5758ae706b22ba2974c13102f94b9e2d892e58b661a12412c7b910494b8e39c881ca5c31abc8fd52df8262057296ec0a9021d1bc605480d88ddb1bb42de86f0a3bb06a48ee8560a48f106492352db83d2186c11552d987e648ba2d3c5450b4d4b5e2c685a10b4f152424c4437883210da0ecc59503b116962d385450b494b562bc926c8f6f217c1cc87c50f6d4b4e1a892d190b61ebe41f87aea59f10642f98436a59b0a84154827f01ad48b61fb922c8387069c0e152cb8b1e1682964c0a901ad4b1e0d681a701ad4b160f5827f004d4a7602e929ca58746d40ab52c18686086295fc3f308094af607c812a8fa31d4439cc7390fa210f295dc0190b994676307843d882610f2217c419085d458e8ce87030e02458a8ced16f0e0e46720fbc02f03ed4ae62098069087d457e37c86f722bd4ade0278158a56b07a430c85cca5670864958c7c30ea14abe2c6849aa55b01ac93452ab8d8e1b1454a41f783be1144119805b03ee4aa6041878b8f164a9e42287528f4720dc3d152a58c4e085c951c7c310391f8e40387e28f3f210c3cf52a182423faa94fd27f0fb94a76209843d01064a6e3e888430ea1215642a88570fd14a66234844f1bc14a5e13e82c2a52b3bbc1888e5ca527053c948c6c51cb94a3e36386c519194a3626c928b909a1fb641f87eca5131064237804508694a1e2f6869d0cc54a1630886388d671acc367528386d60df46b3484983be486c0fd474790921d1c4058598907b213438587498e9220f2940c5690e29109e20884268873104c21c527f90861f4293ed27d215608bc84b527d848e08ec846527b8686325293cc1df03ed49de036809aa4eb01ac24d52738a0e14ca938c3c90e2d49be20885d508b6109a936c58d0b4149ae18885d7007207e2934c27d015e043a933c12102363f4206fc13102b1036e06d800d01bd49960d183e902d60732931c6df0e4149861e6865b0e35497e40788110f8149760d481d8881f161c0d1816d03960586279921f0f05056e0ad800f02c110360f380430bea0cbc131820e8147103c1cd840c8143028c00580a08e7b013c218473b80121cf439d525b8e4e49668dc88088edf20fc3b752578bd210ba92ac1e904be08a2929c5d703ed494630a8228a49f179c31c524d809e0572925c1310301492620c81e700a2009a923c5ef086d491613e829e9057210c41552438bee014421947cd900e1f32920c8450f151bbe35786eea47f0d6457d522182660ee23c8c131009a0ccc0ae47458e8a1e42059c1ad01651dfe910877ea47b07fc0135231a4621dfa91dc66f059148e630d8228a46f07a41154137826e05ea91ac13102f546be2bc91aea4670434164523190ae2022917c27d059148b62ca81a9021a076a915c3d5081548760d3921c8ecf20bc3b34829906e20a2914c6af0d9d489e42287c8a44b1dd44055223a382202a3fac7f52443215c42347fb90221fea90fc7490ff148761ea81c2a4371f34403878ea4330f4c8f652178f5220fc3bb521584fa478a909c7c9108a207a908c3e507de3462907c6c707921c62906c27d0589482e3098636a4131b8488452078bce1b442de8636a40b16c4375463f8c7e1c0438190ba8c7f42f438290e68c7b18f42d8863ea407430c876870721e9480617e8318a3ff1d2c42851fd816a193c8f651fb8c2e1baa8fcc3f1187947561e591d4a3ef46e442351f590b247ce8e091e8a3e30f4c20251e9878e47a28f7c1eb03da0ee28f6c27d054947ae37b86f521cd1d3e3a787ab06a147a62bb86c70e31479e8e783fea3cb1ef43bac84b0ee9478e0fe91e187ae0a7a8efc10703b5477609c81d88f4f212c3d351db883610742b051d98a1e131426e51d7898a13ca8eac5770cae1c6a8e9c27d07ae0ee28e8c1a10aee06ca8e7d1c10f7947360e181bf07b205728e5c5770e3147262f984348f87210c3c9474d8e9a1f0a40ac739102a16ba8e3c3f30e5d47160988026a38706a40ed51c1909621228dfc7bb237b215c3bf51bb90ba1e164088784a373215c42a51b7816a0a928dac38107a210128d9c3d7054146c642a88570f7546be1ed81c28e971d2c3bd41c1834e07028d6c64d076615828d5c4810931) (ReplayFast.packedGroup 6 0x4f129e3c69f0c6d44a6894803f0861457e8af91230476443a894cfd9277a4f14848848d225204a455953c5a1261114848473f8eca1cfa837d323087d3f5e2a885a08e733f5c83a907120de180403180370e724c0a9e1c7e10f954f062c781d6a77f029439d53bd808a10c29ddd0970e0e423a9dcc04527694ede7588eb30ac14d962ca81d6a54712342135287a6ca109a929c06d030120de0368837225b003c0c05129a00204547ec5127a4264eba890d2a3275d447e894912d08b6449a80bd3af0baa00ec40f9227085120de036809f106e4a1c116826104d2443c80b912100c2494c222911f276b17a421a53b38a2a14ac5ac53b180c20ac43018216a75f175431348378a664a1c0368837013d4eb63008699087a4a7c25f4837906e08b4847825d27594c0e246926ea253113c2229128a50f01b404f822d250e4c0c13093ada002424c84693ab80c6494a8d6d1ad23394c0e943806d2606026c0888844a6c317bc21a4845a002425c84980630c021a6442253139af62d741ae8d52a2631a6434b9130a60742543839096a50f14cc94352b38a9e155c24d52a5a12e113c8495287a12a11348495263818e009a929d19d0c1e0ac48d652038e56028a8efc58f238547362bc83d9038544ae2bc81be8f2b03a43ca8216906f20dc895844f225d46b63ec8799042d457e12882372225215e936858d2741212e30c8226908b10f43ea87e10a6b12fc2cb85349087071c0bf47678ece002241fc595238520de232844d22591ed6936858d0f6920d630d86ea904f016c981481b847a4aca40cc1a72399204630192a4901f174441348078c864a1a402c713235918fe31f9202900701a4989480180d24d823ffc6f522bd1ff60ef92528fe3161493141b3834206ca0e4c1a30391073e0d181ce83eb077c0fa41fb83be07ea0f9c1df03e507e60ef81f8836b06840da41b7834206da0d8c1a10361108e2088422884b1044212442b882210aa0e8c1a303a107360d181cc8397068c0e5421b83c2086a21fc413087d085e0f082168f8b0fdc8ef4441882611023c3c7c50f0d1df63e2877c8f3720443cd40a79022029a3f3c811101d1ee640887f08ee320443b843018f720c023acc7b90eb11d0e40387428faf201c3eb4741906a1d023edc8350fb51ea641f87a88ebb212c3ae439990960e623d2c8570f491eae42b87aa84f720dc13d47e1906e1f823afc8450ebd1cde42187368b5f206c2d747e5903216ba2a1c8050a851ece40085428f4b1ff42a1479b9006150a3aec7ff0a85131e3f384c68eb71f9426343998f660e62180c7a5060109ee3cd827a814f1d7405347418eb6029a004c74100111cfe39f80088e6f1cdc00447438e86002298dc5ed26354d1e0319346a75315e4965532b80d24caa115c1e904554bce0f392f2a33b01a48ce526b849649aa39ec4190e794e9e1f991f0a4af106492b51af834e46ba09ec1ab02791ae638886b8850f07ac143422783d2089a112c1e9044906f60d381bc837f069c0df41c5834e0712108c1e70421083e0f3820e841b079c106422383d2088a218c41908611936389864c861307b418444cf883a133a105c1e70415075e0d481d683bb06a40ee41d5835207528e5c3cf23954e9603a9238a4ab01d492a52438832490a9d1c38707a20e22154c0ef004d0a8e151839f05514e862a4849ea73f1a04352539d8d021aa2952c23b25494e6e07f8128a5db0e941cd92eca73315143dac549093510ce2f784328ef71dec1cc88110f694e5e12e822980de07a430c8228a72b0c2c0ae539380de097491c47998f721e62413c251104d4e4630b86e8a54b0784159868f25494e3e022846f26194e3632191aa8a0b1804282538b8c024b8a9c4d31f0c4d4e1e2ab8506a70b07a430d8224a47307a491c47eb90961faa9c1c61b0ddd4e0609a856088531044214421983c208623e8c6010fa14dfe03a92daa6fb17b4914537b8c0210f29bcc02d0326021298ec1e126394dde27787f98a861fe441f8800a6eb17542fe868f0c4d4dce08e8082a67f1abc2f9933e904b1d644128626a6e320943ac48278d2a189a250c845104d127624e855109411d864218760905b20dc41642f983c20be29b7c041013d20ce33b87990f7220ca994c5e926514db627d8532a6d703fc05047b190ae1ec41cc536987ae0cf22cfc58d0b3d4d9e2f286430d36199a9b2c5a908794d8e3ac87b90fb210ee209843aa6c30d04995535f8082026a992c069264a4caa928c1e924a14d760208098a6b701a40449325a64a1e629acc6130ddd10d620c8434a6af10f499ec0e90eca1f523e4c5570aa213f23cfc7c9108a01a499e42f9842e0be43c9c79f0f254d5630780690a094d4e30a826108e24d02219c419009610ca9a8c4fb02fd4d3e194934d86460ee2993d327010902260f08088a697190432e534989ca1bb20ecc1d925b94c4e209834b26264cac990d3210fad4d1e303843ca68b16a494e4817908a205c2d7534383d208a29a0c5e90c754cfe19886d4a67b1f4c8ce533b803a0372960c1e100b6022630692c0810f021c0008088a67310440188428a66f02d4096532988324ca299ac60f25394cce98c8662a66303fc095532f8eea1e02996c28507714a9e95387c882bf06e40af5329809e4ca2995c1e10c1e086292ac61524a94ca62368434a56707840c583412566)) (q (ReplayFast.packedGroup 6 0x1c92a43c58707e21b7ca43949ca9ef033ca7b54f98ce21c9aa7bc0c9004d53d607980b2a9e707f413554f18e5e1692243c48709b11e6e3cd8850a9df0bfca76c6cd29a553ae2c4830ea90715bc38594830e3153a6311870ca9cf0bfca6954e584260d3aa69c3c929a5089630c8224a9c715e40e054db87b6536aa70c6810589537e3be87f290831d3442054dd8dbe1c92a6dc57928f5536628f8bdea9af211c90754d58be2083aa69c31b0f5253464268718a99f0f3c2bb864f0e3553360fe8336a9970f4ca4852d1a5a20d3aa64c6c90e15531e35d8338a98b03440de4d778dc235daa61c54724d9530603980269f3b16d47ce54bf8d8a1b1c6a754bda3961b145ab54bb8af252c2a5cc30f0d8a21648e09280a96f0dac370830f0d8a149ca4c548184c65202a5ac56f241d52ce1988668a9631cac664548987ee5222a57c3f10e4a46ec0e754ad828a06caa55c16d1b1952a642c91c1241d529e19e94a5875a0a82a51c40529430e9c150549f8ade1b1438c549d8d8a472aa4dd1f70e31526638594978e92216aa4ad1f7061d524e3f684d8a9230fcc205548f8af24f2aa46c6e70e490c3e1f586e10e490a461878290a917053c0db548981f6477aa43d1f70e49521630a8224a9071d244264199a8f20662a40c043013d1fee3fd885ca8ff2134a3ec7490e1d51ee06881c2a8f31dd43b65477853e41ee14086629f3b170c331420b809a082a7b5c57924393da62bc81c280cb41ec032806900ce3da2032d07b1f3a01947b5507b80b2016c02e907aa537016c22a860f010a4a6c21f541b8bc6506aa3ac5eb28e7010c106407f80ae045c03f5471832250643c58086a38b01c48e2546f8246021aa36c60f042d13863d287e909c151aea0d811d255151a60988500a8cf01cc99e5465805e0474954944ca8c7164c92e5461823e021aa2fc6030bae517634c86268f3f12bc3cf545b809204b29eec4d727b9449e0399126a7fb00b423093fca8b3012410641f3862207ca3cfc79f084d515e3c581f8a8730134a1c53958bc64e52a2ac5932385057e023815ea8a701d49a15451809a17d4199820ea89f012c218544d8bae506aa25c5f700a210daa24c60108ae00bc2eb8824a88f0a1c1dc464b8c960a1aa22c0310109510e2eb85fd0d1e500ca0d544182620cb40ae4825904a020aa1fc293077131662fe8c58a87b178c93c82890de1472602791c8a8771784a0d525184b6494298ec609263950e613285eb286f0cb41075431862650c2a1ac5e70c6d50ce2f18426a86317840fc52a38bc64a8aa17c6070056047c94e542d8bd211b431d542b86823252a14c0832562085aa13c6150c75509634c844f0c4d508e2468ca4a843109c9098626a83f01aca0ec1250135506e01a828b24f1506601d9417862207e2a0ac4730086099c986541389ca1102a08c06506820862a07c5f5041d50369f6881ea8170f5c8f6540980de4942a03c5eb041950161f991b4a807490440f8626a8031f3c3a281f8a7ff01a4307931ca7fb135421453fb906e1e229e3c611278d4fe602182a2a7ef17dc10753f587a610149f9c3a705494fc62fb820ca7df01b404c53eda48207e29f5c59524b94fa6022847101394f9e1a08c98a7cb00f42eb8627103e490493c93d985124c2a9cac03d272a07e2838c60320e14e4e3018241042d4e0e3078069056646b2890c03b224141ce300844f087a49fc40e9072a67b0b0430c9236855304c415492e8a24f0b044255001a24e41b210dc21b20010a5e14b864727b14c0e01b848d212d4a1e2cc875d1015425e25e87df0fba489c93f92868e73018c9a382b52679153e14285cc81db153c2ab849e81d703b400380ea8a6b04f4013421b843601bc29a90930e72097492880630886425c9c9909502364c0c9d64739843614d4847938308e6425438286ff0e714e0e84790970dfa1c0c84f938321394f8e2aa855f09354c8e9919346a7c316ec33153df8c964f660558286a7274e4c84b53bba0da12348945393a7761bec9c9909ea6b321149d7531787ea102a421c52b0a2a2dba10dd001211a046c849853508864f64239847121224254031919d0fb21e6430782b104361f543b2884301d2000c3e99227262e416c1a59358a7b314d42219093275608ec84b4843908603b241fc3f5107d4e2630885e50d3618e29acd09f26b24272981c5970a6149be245926ea2534f0c25e47398e721272890c4d5084941d62f286388b3f4e642cf4739a13e1ce484e440987e61022514c52b0a2a28a2838d3b10d32448262cc43d0d1a4e22422c81d106f49fc8ce4535a0023164037853504c220da29acc5900de14d441bc0a1013e00fc0944535906e44a462c853504ba424c08d9071108a423c0c79094a0e3046c5ac84e9108a4252836c03726051ce635793908a6b01bc29a809f008a00fc39c4535a0ea41c43008063087a1f543f0825d20da046c34c853498b340048469093106e44a482d919d0fb21e64307806327b24d9462c53dd8bbe10a29eccb5927b205cc158821a98b34f7462c816b1aed4f760b7816d18794f6e0b7843ea0e741cc31353d9a6ca2bb29ebc2b1042d1cfe39f80e8a7ab1a0424e53d38aa2168a3cac2b10f294f462d89288a79f184c31d53cd8d02089a9e5c3d5038141ce2e78434a0db41cc836870720e902b605680d6a7930c0c09e5129a252) (q (ReplayFast.packedGroup 6 0x1cdaab4c5c30cd5559e1978668930f06ac0d68e112ace180402e92491c1a00c44c393ae932b00ac4ca55679c023844a24c05d28915136041805d1d11204603488108e7302940898738a6af018c9ab53cd848e513279fc699275d3cc602e843e9d7306ac0d381589c8f081c14f4e3b888610d270ac05d0492065c0424dc98b7619aa67dca77174202f4677499584a655da102ce9507420ecc152820512de3ae46e78995008a3a0c0208043051e176c2488dc91c8e1a5c0908cfb14f2024463b822f1c9618649e64dc99c7637240498e149c77024470ac12114f137266e48cef0086069c5d1802918ee2c540a2814708561f3c3a2862503f63ad26e4c043008238543088dc9261138560d38ba307420ebc19e8e3b199937260d38ba30082010c1d083af04d22c5419a81451999265601483a1075e3724022804300823834ab38e011e62386430889952ade3854239930904d22c54704833506ee333270acdf71c1a385426a8cf4932b37dc7008e0d07420ebc4ca4f31848e1ff43c787cd24dd3c4e89484269d733ae46fe4efd80ba1a542e8825308ae18044124ed388d23c3a75cc11d051e01dc1d083b3054a123c0968a789c77053c67a4e1d884e37a69538082932b389419e84d7062e333a3d0d2410f41261e9b8808292df157c2aa849892d7160caaa48f18c2a089a439c81f244e49ba419c833042d08161d083b3054a06ac1d481ad040a21cc0f381ef249255c4013896b11e20a3cab58e211c1a38447029569058a1a2c1598e19132a099c31a8dc90896261a478c3b3034e0ea470e8f3f1dfa3c4c4b782c51da60acc4c580c311e125be3038037045a096412d8de91e620474225805d01061a3c9b893ae92d73a541d083b3054a06b40d5887312de079c01381ef040a0ea4ab582c52afe55ea439c20507420ecc15281ab075206b4ab3896f10e60b140f48027083255bc20c8e1d091a3bf2439d56712de06ac0d681a912be55ecabf8f3f1d720acc15a80351da638ec0f4810f004e04442df8873044e3cc4116896aaaf7257c0d581ad1c3a38841598e0503d2009c20c956eaacf55ecab38e1caaf70a2c1478eb8840b08149f15571835606b4abd556d845a560a102d56d07420ecc1529571040a08b4ac095839c0a08bc11d8e01280e3862102c2052b030a3cabfc48f12dd08160d581ad03521a5cabf8e01051a25bcab78419004e172c2dc85c10b8e25144bc84350d02081404b810eaaff38440d581ad0352079c92480271c1a55bc2228955140227943408635021e025c23c557d8c6a11e2abdc20d03ce16dc0134dd787c60ffa4b7c1ab035a25b44b780269ba7374c11782451bad374e75382391ba555e6abc824704763a9aabcceb5045e3b3aab6c3a107660a94ab881ab035a3b4cab6802703ce3ae411795791dfa3c4c3078e1d03ce3ae41458945034e23ac01a85b912da10d405e844310e24a7404b8de8aaf30e841d982a503ce3ae470e828b091a25b2abac09704dd55b61d083b3054a55c470e84191dfa55d4ab68eb8aaeb3b4c789860f08323bf401b85b7041a08b4aba8f3104ce37a408e844b253955d61168ed31e2601a430784191dfa11242ea95750fae10f2abac60f10465092ab8c1ab035a07a401384190b6e55c470e8efd1e2600dcaba8eb9041a08b412c825b1bd23cc408e84632aef180494e557588323bf4ab6c28b091a25ba4b5c4191dfa178c14580371e26251c1308de9089655b2439c8731e26106477e8449048e1ff44b589470f1e025c3ab8de900ba020aab8d5712ad555ce12394030ff955c620c828d12de55be247848b1c1955b602e946aaad716dc20c956b051e123c4b7556b8356069c7068e111c02176c106822d04ae096412d8e091b923864018846300ba1a54300862710461d5c042819102b237daab4ce211c3a17441d083b3054a06ac1d481ad1c0a0b14159895f051a38049248e0d1c2201a4224881092bf06ac0d6895f12ba009aab3c28d1c01559606181b4840b18d413781e7004e08142e65563821a4f52324c7130c921582ab0c17702f2009aaafc581034215ac3ae555d8a6e140aaadc283059155662c094fb24b21662aabc56b2a9e48942cc45518aae15442805555839e48c69188598aaa746e48de83f12a62073c33780e1094555462c8938709454bfe36c816325fd553e1e580bb0369553607c849caa9716c42dd95498cd61a92aa3c0b501c204a2165c08b02550b1e16583a7058d551607f95438d020b22aa0c5eb04215326392949706e25322a9fc6df09e554f63708d66aa771cac2d255398cde084c1f982c4aa6f132c09e553580e6088aa85d50b109954ce338953187e21624393552f890602caa96c5f10419531e09f94c6aa5715cc38d47b78dc20bfc3db8724aa5308741c355278a3e2d5aa92c3d12921548e41e91caaa431c2ca4b872483a31ca48dd81d0a477038491d551f8af23322a8ed51523fe06daa8dc85b109a0c3c29c871aaa3319c4391431985fe0d7c18c52718d8e49c2a8bc5270e15545632d85730e3949862b99260aa270e4c18d55118d0203fc24f44f3898a143c279550f8a6654362c585a2aa171fb426e54f5890653d2a84c7430b5d541e330865f0b9953762c294dcaa0b0f94392550390a65272a80c6c729cd53fe3fd84f2a9fb07f41818334a9f716041874855898a143c36f84dd10aa) (ReplayFast.packedGroup 6 0xebc74a855f034e15542a6855b035a490406e828905361ff439b93b68ccf3a5432186670092002c1d78289019e1b5492087fd1ced1b5636a87d326f63a2236ac1ad0352017402d80571d9238d4160810e8ccf0124023804b075e069c0d480db0222199c3a9808300ba01649838e688ccf0ebc74a92410daa393cab78ead0d0e175c0fc8667062e17b478146d5a482489c1d78e950baa10a439b8e531d624f740fc8f1b061605242f680870daa199c3ab86af0d0e208c78f85ff275d1cde1d7957680ab0ebc05b93e300e61cdc76980551c0a3b24a178ed680ab0ebc05b93e300e61cdc769875500e201543af86030eca55ac015802d1c2237ec4018e211bee204440d85d31c124cfc7124765816e01543af83af01061d443e1939305660ebc301875f253a3c5a3aac0b700aa1d7c70c8ecf1e6a00acac04737816e4f8c039875f1da61cdc7878e191d9e00ac21247379da602dc02a800b0ebe0ebc39b87970eae020c015802d1d7237da39bc3af0eca3b4c74a86430ebe1cdc300929d2ad617bc3314737875e4f8c3b28ed30e6e3a5405b807100e63b24734882f1e3e185c2d68f228e6f02dc038807300aa0aac07b87371e1e3b246fe93928e6f02dc02a875f08261cdc70c8ecf0056183ca144737816e01543af8077034e37f49c98e051cca519434c802b1d4e29b444a8a45010609cc3a887552af61e8c72582f7025e1cda6fec0b700aa1d7c3cb87571bfa020a401ce191bf63814714845710051d963b28dfd805637f23b2c75f016e4f8c0398e950d3a3c8c3b28451084a3b3a3b2c60108ae1d7c1d7929c8ec7175421345ad8c861a7434243af9d2a08b49d6927526ce4d8405b8e0100e649d42af85550946190c9d6822d075e156c70086191dce514c12982451e1e38dc7368eb50826017408b85f126c202dc70c801b001600ac05292b5041e0cb41978e550d7206140979385055603a43b187650e761f543aa85ad2436020477c844324853b9e1298ee6a75b08b42af8555271212629b0c04926c113562f284d4a4eb49d46e753679cee093474853618be20a6c1065359824a02da93ad275268b002c01f80b6875306ac0d683a8a4eb49d41168099016e4cd609293e2a4eb157c2aa9274a553157c2aa9275016d2a4e953937894e329c40618a92a5370ecc1d081a7035a035c06d80490541486e225843ca2534aa493c4f0981c2126a77ac589039d3b4e2288ed29d1b174412086269cff15dc1e7871a9cf746fc1ff4e2f889e4eb2716ce91047639ea700c23904a63b3a4efc58929d646ec9324969a79a1e863d082f68f9f4dc4407476788a250ba0a8c76702a11e560c684e925351d7e05b8dfd02260474717806b1b9d1d1601e85e30f9e506a1d4c5b70b72009a102c0610f2902de05b820503d20ea46fe875f045a098412c87451df23ad4787848d006e0a2c2f19279088a1f3e90d84268e8b157c2aa854d0ab61a644b489df20da40043e786010e8a4f349db49df9dea3ab430093cd0bae500a4b4c44f08b63bd24a3d12920d91d7e102896f224e4f8a003c48d000d13563508638875306ac0d68419008a009a102ce8907520e841d984d5053e02dc102894712de277c4b4875f089e111477c475faaf204840d3875f1c02383404894231d0538365598a3d018629da700c095012637965188a69018629723afd579024206ac0d6875f004d25a6abc8121035606b402280271bca1d7e4b48e7705161d7c04b887092d325a41458e769bcb110c9b049df840a0e841d984d5053e4d9a4a3ce051c0208bc4a34987908a517a4a3c1ab035a251c70685ef008a10d401384430b8e4e0c3338e210d3a38b24a3c60f088a4e0c71093671c321a649ac43a987420ecc26a829f040a106400985b70b8a199c34383a91c1a3814ab684450c1e4e0c710936726b238621d4d3e30b8a0e841d984d5053e08142db8667016e0ea4a7085c50b6e199c20c855f0aaa06b40d4810f09324d9c34e95791e12123422289e5012e255226ac0b71d1237f40d681ab03ce010c01392491d06048424684451112279404b89551cf608ec11b8e911cfe11cca1c8e8d1c8a13544fb475f835606b44a28947004d109611c9334816f08144c380b70bca25bc0a1c643018b1a6c3314007888a00dc25e93030fbe001c3af80c4816f06ac0d381ad035238646f28f0f0056048c228841300ba51ac9a2828b1d6a079c92484791df22f744ef89e5016e009c0268e5502861d4c04081852ae1050e913873b028610929a2ce191bca3c3c091946b00ba114401581ab034e06b49a28eb503ce492423c8ef917ba33bc4f28027009a081c72a8d4d028a053c04092a708494d1602e845100564d12a35c05d08a200ac0d581ad091a3be49248eb5268b09149a2946aab070a7c2d954af8b1252baac0c08325624c72abfc30b0cd155ee0d581a7009a0cb40ab4ee7849e3b9aab8d3071cd955ae01580311c194cf6303929c930f08144c38443132a37762f7842e932b11a422d8ddc930f373c1298123132a1a644c349959b9e265434c956a932b373c091899504a6157c2aa854d0ab64edca32944300b6015c78b8ec9267a38d2ab7cef528923ab2ab5c02b0246094c30f81ab035a492423c956b2aee3bd2ab5c1e70356069c0d6906d091a40043e789e5194a2f743008759004e080ca30804d1a9a05147294737816e)))) (q (q (ReplayFast.packedGroup 6 0x1c943708d80a4670fdc91955f581a60a7a8ebc51123ad57ce0b58350abe3058c92e55a5a3c60eb419a547bab2651ec1e183ff0f7a470416d95a4ab230e24ac855e5844a5792af7c58924c957b62b9848f0e3557ae9c28225044654d403a9550abd3002c11155e7a56613faaf2d5350939578e1ef836307fd570e05a864f2b8557863708722aa9f47448e5813f2a9d577e1818131066957761d6833cabb70f0c38c55d98a7e1c92aebcc1928da331a919c6812465575697791c2a65f4cbca3655d38e6a431aa8cc6e12a310ade15b8722854f0f5c1538334aba307f41514285850a1932ae7d52b09fd57361e08e18ab9732140718c06ab93306463788171705217e9f1885eab7756ec66f55c7a3760732ae2c1ed2add32c665f93b7196156e61f295b8a47754c491d8ef4ab871c6cae0d1ff1c5156fe8e087750aee38a438d80b50c9e502aadec8510e963862addd4eb183151b62c4946cab73211c429834527c556463989591218d5626ac48d34ab6f331c9d98bb2ab4f569c66f52ef82124bba1cbc5770e350ade1cb82b7069d56d61f681ceab67470438d55b180921bc2ad7c1ab0606474aac2c577079e56ac0d94107820e5612a41c6c50a4e520aad6d0052a6a428aad5d1ff239556a68f785ccab4f4ecc5e6559186f65642ad2ce351a5d568e5e68e191b01568610392c8ab3f4b7400586f0ab3b034c013559b8d9e0cdaaccc6cf0671565e0a98155004d5656367833aab270df41b28b44ab230d9464d558f8bea1b3aac6d56124b9562e32182a0ab13038c6375587875a0e7c19b55858202009aac0d25d23ba0602abdc3050d7155e619b8339009a0832abbc7710f8155c666f8363163533e632b8cf897cf15cc2bb8be68c9b1204326556f8606009aab6c3d723a647bc18285ccaad74ecc3be8853293a3682ab2c3cd0aee4ecc8ff871aaa2f1b14a8b554f8d760cf2a95c5570931545616294c7059153060e094c10385153e8f7854f077153e616d82e7198d53360249406a8f70f84a3d523980e648e2a63c0732685530602380d8a9730f64a56c1c30382011c378548da4d24b748f1547b87be3452a3ac0a923c551c618283b8a8db038c0e7546b854e0cf2a32c8290f19517e1dc91ef05021732a26c41b0931506e1eb941aa89332c470c8b94a887082415154339cf64992a17c6cf221550a60378222a8471ef48e09422a84b02bc14354238786527c6e2541b8542506619083b8a8070bb41798cbea8030df486353f187be479a9f1c74d07fd4f761f181ce839305ac0e453d787ae07f4727833ca76f1954a9553b38aee553a40bd1d50aee47fcaa742a7875a0a9a360c6c1102d4ec633c867d0b994eb61ec81c0a72b07f413a53938b22127a9b3c3d7041219fe13e82a08cf719ec33f85cc8f3f12d43cf5359888a4e2a981c44526050d4e22483529c5f046c7174e8d8c063a3270ac4551c294d162c094b898b3113c62c533f8c025092800c45b200141c622d9070a6770fbca7c4dfd8bc237f299ac0f705954cce1e394aca6370f5ca6641f3807207ca987c24728854bce1269448a54700d495152c78a524eca3adc06127ad131e20b875a834b105c26340a7834a029a3a0c1a50e810c060f2830084f7078c13d4f1f87963c7a77cc5891df13b4e1f58ed29c530f3c71452bb807a50ca2d6c6170b594aa6034946ca4eb00ec9ee5259879a545290dc3db28f547e611d93b0a35b0fd48ef51638d16181c15a86410ced45868b186f50dfa1bec8b047c583521f12767c5951d9d08462f882109c0b17cc702506f80a24fc279ac26728e93c8e02892f29e3f15d4ab24f1b8aea0ffc8f295649e2f490c219829e9e1f162442391bd2372073c781c2b52a613be61f887249dcf0f3c2bb8775238206cca6391ca9daf15bc0a383cf03653b4e2c2948c868b16248de91b9039a0d143924e198aea3862767c3f7021a0772764c5810b313ae675a85cd0e220c148e94eb5843e19fc9064eb18afe15ac2cc416182c207321a3d1b90e4e1c8c29f83470f613ab61d3839b05410546052803302a13a9e2c3816d03993a461f591f89cdb163c734c72b0b4539962ca8e5581fa470a729c59924b21c92727c3ad073a07f41504e4b858a0b2405494c09c6f0f5ca5283369c6b0f0ca4f4e298aee06d2712c77d10a6527a710c07325b5386605e81b486ab193c353421180920a6c1084353806217543008353010a1d4c3a8922724fe10a42878f3086a7180401885d50a4e146c837842884570d541c98352837308ac92e415f808e06e499d815e9c23016c9c94e09a4824e52702c04f086d1cde036924a835b06ac0d687369c0317b49994dfd862e07e26fdd2270ec537de0359358948b178c01e8a4494db05ac730405580aa4d149549335258d20be034882e948b4f7418b940080ab01546e7496f807a178c93c405580aa25ba4cac25b26c1015674a8055028717940a1489580364aea3aac75503224c3c3c7482f8c1e46b240dc1230105204634d868490071a8498d47658bc651c23aac5e328310ebe1d78a1d028e28da1d7c14f0292284a02ac0771d2a01541d7844308662654748473783ce012401343af875e3a4236ac5ef0ccf012c21b455b822e020a2a6c6990c06189a1d7c0551d2a25bc1d78029006200bc0d381ad01ba0a6c9238eac875f199c1d781230a9a1d4ca26454d8246) (ReplayFast.packedGroup 6 0x66411083f328f635bc1fb8c5113be2d42acec0cb016538861e78e18960f1a0416349db849e0fe61298239227108860cc947b04422c1c4ed8d6f07f2568c12e87310dc23e2488681171c4240524edd5c307ae06641d295af03fa0cd41d391e3008e0a8498d86bb160e51ec11089d713b656f45ec81530196009c039959cab87066411083f8ab5f2c1c110819907f2568ea9a82232b3b01d49b2554fa5de4d9282dc3cf23a12c1ea3d82211a3e1cc46b786e1221a42d41598da1220e1b148fd86af221508860cc83f504420e0418182d7044b345461589df16510886110819907ea0e9c1eb8111044a07f415080a30d421a7413a8b07093908960cc905b07ea089282dc199074e0f5c110905b03fa0a8413686a10145416e82d8d1505ae326aa8acbcd079e568a82dc19907ea416a96dd50723a719342e6505b823658b4aef9624960f01aca4642218e5a028a0ccc22128f656740cc866f18a22c1c6b74199844251ec6288d6f07d6066413e82c901c257dc77a4161898a0582583c34702d62d421a3c3f10b12571ca98422187ae102c110834725b607a40cc827d07ae58e458385bf0c3256bc725829f065a06f2583c34720b60662110d59d068e0e0496d819904fa0444a8a86190442185496c8b0701c20c0caa780791b9e474aaa7d54f15e954561eb8199068e102c82dc38104fa416ca8a55af82a656bcadfc54b275956769168198a3a737447bf91d3048e0c847b94b0787ae588c5834d8b8dbe362aaa7c3f11dea1e043c2885d180e53ac5e652db87ae102c0cc920d20b71a043964fff87e2584a699cfa704763f3a603c3cf2b7d2c1e7238098868f4e9c0ccd47b1ffe0664583905b28f63ffc0cc8b071ade1b84398910d068e4b6a583c3812852088c03a960b1a650c0e6038b0713be326a0ccd47b03320c0c82dcc5116a2277c6b74cbb8ede0672181d47b0332347c16b819919760c0c1a3d47b1ade256c2c986e10dda4432181d47b0332328c65d819928f635bc0d48d1f13ae276c1eb86e1068e3a948868bd90dda58e418185930772497413f9560868f0f3c1f381fd07ae42d4ae182ad05660d1c3b988472a9d32ee0cc873086070eb418196069963214c38e4991852a0ee20cccfff070206646588cbb1322572c6428d15165230ac0b5905d045e416a4c8c06d2b9632144c88b28997732c41eb8381064232ecae58c851a2a2ca4615807902d639847318f67077201ac1499266997701b4ae58c85165258ec03c8dce99630f5c1c08111196232ecace829f24d2499aacec1112c4634ceae58c851a2a2ca4615807902d63d9a65dc3d7070232c4088820706420264ae58d15165230ac536963a9963044409b930702f602640d595cb190a2ca4b1d899180f23dd41178f72833306642ca895ba4ba01c48e1419983523ffc1c0895b07ae04444c88199172a58e4ace91ef07724b140a981bd196209fcb1c811107ae2e544ad8cbb2ac232145948d330a6201e428d8f7cac730f5c0aa80d3037932ee13f95610a620b5c5838c9b19761b8c28d86ed21dd2e5604c9623008206f20ccd3eb1ffe0e041ab8163172a32145948bb300f206640a38d2e972b3ffc1c0835705ae2c1c64d8b95079e1b84b1c563b990a2ca403c8dd107720a4c0908f50ab3b048c6e849919ffe0e044ad83d7081607b41d6830506060c84150829f2b3a2642658c1a903b207524c8ccb112b7264416b895a99630d5c65885b10b76198c350869d24fa18745838b950db20f3cb1cd483196d32c626a950724fa32c45ca5623807e02629c2cddb04a2379a112c225270a088ca9a80752b96588ab1bc2df05ae32faae1c577079e0eb472795c323c558d6036817aac6718ac2e6562fa4d24b7415255cb85ae326cae5962d980e577e37094aeab4b164424c4fffa8f658b40fe962f07ae101468f8fff04ea185491b807300ea075462880e328eb048c7ab4fff87ae10146b7962d03fa58bc68f89d713b604440378b5128ea3144a4680e302d63ffcaef817aa8eb4facad281fd07ae577c929859328ea470aad2c1fd07ae010401f95a4a8eb55849629474ac5b0f5c202962d1a3d58be1eb84051ade0f5c2028d1f2c5e07f4136826b02222d441b590a305be0ac41598da9200a430434d863500d65744b18c03f013558be1eb84052c5b0b5c651562b8cde46e439155cf8b22573ab11d5512c4558a603596270131540e1e791d10efa540ab13c00d021d5896b048c2aac43588468a56239a2a34cc61581738b0e0fc476981732b8d58866c795ff1889587eb0f8249047a4232b0fcf7504623dcab0ed61d047e08f47bf561da15609547ba561b87de5372a24c5b50c7106661e7819923a132c61e781af289247fc6585609842a5822adec577079e193c38e95bd1b3542168b2908503163f22affc3ed2bfd58661b58b50ac2f00fc14f56158db21ca2b09c27d05864834070866f23763bd2aa1c0e12a8538de1048e36ac231fac3b6560f87ea1012114c2c904520b0ab06c06f2685582e111953500ea0752b04c3692145581e8f1959d81965672b02c3f52369580e33787af10b61c8ab00c041067551ee1fd947aabff19c4afed46d237746eca9855fb8db257e63378722abef1e1442e94eaab2309f491953678cc24d9aa3dd47b04fa0f5cac881fd0542193c1e1959307ca0ffc3dd87bd2372470438d85390ae6)) (q (ReplayFast.packedGroup 6 0x52d2b65c36f23ca4ccab62c1e703d209b2b59c1992d662efc59b963f1abd5aceb598bb315ba0f241f783770d8e2f34b2482ff2d521c9429c853f2d8a483ab64c03f01ad5b1e2d88684ad675a94b59966d078e06845a282ff23d25b16b4e8846a5a705bc96951d1828a4742b51c3f52d430f4c205569d8dc20adab4acb452cdb15dcb4a464b87ca192ab1ec34b1df157263dd95a7a3725372a72c6e129c9550e31a86aaaa2b0dc462854e587d60d7c17f81a30b123be4a5787b710b6038413b87af29ca0b0a9d9c6af0dd54cbe27481cca42f0d9469f4cff87de0fac68a477ba42e1dec67f932f17520b9c5ec532f97524cbc1f98bcd17060fc42c48199177e0f240d196490f6e59b413b9542a65f2e0c5d983ed04f206645df83c9034651b43c0839905fe2f3267fd2170ef62e0c5e68199177e0f2467f8bd92b725a8267fcb8319fe2f340cc8bbf07e65a8a67fd5c917651dee3bd819919a647a4428874b2d5e33fa3bdc2e7242e06643bd969d1a951dee9d9877d10a606643bd96bb07e61dcc1e7966f2a291dee99795a705fe1decb1e560fac1e1ddab4ec3cf2d3a0f948f9d1f30f7a192e1b883fe85770aec3255217a42e0664b628bbf27661df44298bbf293a357ab62d22d05a258f21a6c7ab0f6209dc767810d02c60b0c109834ca42f06646698cdf06be485a969c3eb0dce4b4c76956a586ee0d7c5a2521783322ea466f8cd316360f1cb52814505fe1b1c90b56bd8be25af2b61c66f0fe15b0615080492d7f17ac10756bd8086083ab5dd1e9186d5ae613e91fd10b21e0491d56b78efa214c90756b58bd60a8a3bfc77f241d58f6363963cad6715dc5949695ad2a47a2b52c5772d495ac630a94c6ad5f0f1c2b8814f036553b62bb814f29d95a76b4e8ceaad5b1ef4b55c3df07fd47f61e785770eea47048fe523b87e248eaa8acbcd033234fc8f488510e965452b54c2ff10b2216c3d396a78f5e1d2418d835103121c2ab52d33327662c6ab51c3c92cde211cb50d4b517d95a7e71091ff276d5a7636395aaa3fb38a48fe871aad3715dca5494eaad3301449fb477b84f20f343bd93b2a65f06645df8d0b186e334c1f7932eab4f569c68a56978bce1b4290bd21706355a56428874b26655a4e0078017013132c62bb83cf196238a2b1bc049281d0886b1b822119095a46024804706695a3e06d8fee9b171b846c5564bac961eeab46c527033544b6b3a912d01b15a1e31a8274ad031b84a4c5675802a002c06c434587d60d143b955bb8b120fc40e6559387e20d1277ac3f11de953e63148478833353e49168198aae3564cb46430388864aea0ccc303033256ec18181992ae15866b0c852d0a4e36cab0ccb690a462d6aae3d5c7108d55c6b3a968105ce277c6284303aae206641c08302ab27564cb0c5685a60e49daab8d6852ae231146288af506c65a1ab46d5931add55c6b4281992ae256ee66f82e71add55c6b4281992b7655c2b45d235038156ee1e682e72b7555c61f48ceb2ae22c6c1e1968987fe46fcaf756878e62431ab42d4f907a24afab41c5b3220136fe32d8dbeabcf1644af34b07821a2c1ab40cb5105ce2c6ab3fc66f01c20b1a181c30305c659d2b3ed66f108d56ee6b78b512b763682b3dc85f0e4d59e60f581e9058959de265817aaceb2c6c60c89df19bd59ce3738728a65b1c4c996566fa37259bcb38c66f2a6159be1f481a3237a46e477a834901c21ec413b82c886930fac2c48ef906920732b36d4af170551c63889470acd7011c024833aacd359a463c82eb197d59a617182f11a09572eae582c8ac5b3dfc7ba82351ee555ae2a48483298153e60cc94f92ad5192e057864aa9f358b41c094f8accf149c6e056658c6a1aa2b31c6af240a1b3ab30c6e12189595e3fd84eeaae355c467555d58b2a476caea564f8f06583e3b7819aa9ff16143738ed30a2213140b794feab771b84b2b5459acb6516419a556baad6593cadd873107b2583aaddd64f2b761cc2b2fc847293d59763709482ab7755ac1ec8199080a0f74add82d10449596e19a85f50671596636c8506ac9f066405194f9a9f2593c68f41618b0e14440b0565786d6520ab2ac3370be255e2b29c26d04ea01bc91b5651968a57dc57a564f85b60b44675564d90ba1e14753564ba3723be2ab5d56b176606641688ba8aad755ac0cc94f8abaf01c40bd42b787ce46e43d582b70f6156de0358098aad70664adb956b19d556de1e895b72c1e575aadbc1992b6e1df4429949d1a5d59263708bccac8f0df47bb5645a39e472ab21c48b257559061fa91c2ac7f051ca8155c9ac7e0fbcae4932f2bfe2fd2b1fcc192bfe3412ad5d5ab2765575e0cc83ef05a256eeaeb878510ba56ea658c77d196158f65d995ab2b6d4cbe99793b2a88f15740588481288d58767cc8f8b04963e823bdc3e703421deaad6d61d217a56b41208f76ab4f569c622963b8ee60fbc8de946c87f358741fc8f76ac5b58b416882d718f158b664282e3198d589629e87eb09b947968f283fea8f351e40cf56078ae2581ab09d2dd00164b22a01d40319460bc46d4560b8ae20f04b03c147036557de07195deab971a0c9a182c2ab8f46e4a7555c38dc21c2aa8cc3e72a3126461eb8321132156f621b944b00960a7aad7c3d7040e585aad1c6190d0951ee00a8222a893184ca2486ea84430b5c1788d348333) (q (ReplayFast.packedGroup 6 0x5d2e32d9344ae930fc44b557478786375a9bfd37f09f95d16ba28a488373186c9bf81b8ae67079cb995745945e3c7c52a57438406014aba0d74110ea0b3c438574185ce0b6c4ae573fad220372b9ecc0f1e3e2de2b9dc5b90b8e19aaa39c5f128e537262d88dc8ae7305fc09e400d801a002c0875737ae6e5ce417682d71a315ce655482d5150d5cde5338c7f05b63272a2fc3d728bd587eb0f8f77048a423aa6cc52929b15cd604b812aae6707a4135571d9c0a0cdaa53c3d7294d5c461209000ae030e941cd833cac3b010419e541986ae0ffa333c12d0cce11da918d0eb2152425486c822f27053f46b88837b06ca2fea5fbcbf72e393d5e7e88f56a24714ac8914fd1822a04647a84f579fa2047c7ab512f8b0648c40e651238a2a5c02889c3272831444657e836515fd08c61189113222208d4126961ca22708c412a823f2c3944467c68241221d08c6888911304620924b0e5113a27208cc7d65111a246444c11e8f909f3f12cc2528a689f1f44bc7c78235049a3e7a7c7cf8f04824442897d12f1f8e08cc8a057318a5614a4580572f8be61b3ab96c3d70096013ca35572b8242048c7a857298b9a59e4b6f55dda59a0a8c15080472bb95c9e3629522ae1b3f8c87590a902420acc54384a5151131ce2b495da98e331c463956fb87b2069cab7d1ef2ade0ee2b7cc2b5056242ba660c51f0a522ad263ec51f1576498453d4c7398fa5be4b868c7298fb330463e82e3150959aeb48966b0d6617b42f386a498e331c4b7d57258b7a16c4367572383ce5c860f6959aae3f14ac28f8af097f35c84b8f82db05da2fe2b90ca4b14a20b54523571f98420b5c5fe559b8b9616e4acd571d97fa30841668c0eae3738d41e191e6ae334704930571784764aa2b8ac02b023a3bf22e1c3d9034e170ca129470ae0f14acb83571387da25aab88cbfd06d230eab87c4ad19495c3616682d114c95c2e28f8a7aae13034409657078a3e2d325fbd70717f20b3c5fb570785aa0b8460557058b060f8caaa570386f20d8c53157018a3e2d9ab7dd6fb14de0b8452f4c7185ce0b6c1768c70adff0d9450f5599acb65662b7ec36b15355bee16782d514b95be616b82cd14e944b61ec8181225a054c0de56f58a8e1ae2b4fc5892de95356152804d29a94b961c380a28f5b4a1430892e4872f0f3c3ba91c11c520e5c05a969e873357cc17f83990f595bde0b6964f1d4d5bd61e496f3a67647dc9db4e558b2a0fd472a56f1a3ee1c6ab77c6d3041606f2b76c5f50da1545636395148eab00c43aa56eb810a1e2c93c56e987020c22b6fd6b92dbe1732b13c06b2c4e026ab73d0a30696417ab72d6e12bad57d60ff95f4adc7010c04c56e1803a005c08756df912a008408756db86be45c2b53c10b058d522e1e38571291559ce3708c9aabfb57f4a6b55d9ab8e4982ac6d5192807525c38642218b265632089c2210226500a110d5d90226532c11053eb87ea4faab34c3eb2ce551b61f7946c8e3b123c38e55d9822659a2a11cfdd0da6423a402c6572dbd044e08982f3033235941de94230c951926240864910090ade8dc95d9056d5a761e1871aaca3012c37855fd879234168dc969d0a7e0c3a089cd05022606646a58cff8d8e19a48854225abde1e0c3d796e28227044c1ea949104491a8e1e494e4844b044c6df819919fe028c1ab82252ca25b6c351864f2bfa51b43c091c124e10e6613c83c5073157f662283c90d8e0bfca8d86e10f525a9a351c1991b7e028c11296512db60d5c67f86a30c6a097c13495fd28da1e043c191c10f5e5b84b71c6e12be55b866c096dd8ae6483aafed6dd18b601ec1598fa68d470664b6d86a30cde57f4b6e56df8d8e1c5ab6ecc4507921b1c37096a90e455b6e61b89df1a7d57ce17f835d2be559361e4871cac430fc4b2694dcab130d7418d4d0582260664b6d8d05292b352c62885891ade5254a5a8da09a0b3414a65958905be0892ac4d6212b12577c63756db9b7e36a42578d9a9b7f0f5498b4d058b66440467ccd050caa33e2682cdbf1a0947768ee95d4a3e70f1c8f956338c6258cab6cc29f0c865aee2f88662ad73007c00c810ead3f193c15155158d8a357a968c3cf2d3d485e1ac96aa869b0fcc1e996b882270d3496881992a2a0fc490b8113177e352c69f83cf07fe5ace8d894ea8227066490b951507e25acc1de83ff0f761ef48de91b90eea3be43708112ad672f64b4d8d6ea42f5acc90b8d4aad670dc41af8d6eaa2b2e0c61b8c512a2a0f1c1f283ff239e5aea089cc452d66044c77a568987e25a229d0c545274159ee1f2967aadaf133435c56d582423f72b59ce2917993d5609081231ea95a9608d9014ac93048c7c45603a02a045c7c452d1a45a5aca91dc711060e0ee2631c01d001e035a3bdc01d01ad0d36b59877b03320fcc1a68c63177e2e0c1f88fff179a592410982ff06be4b4477c4ecfa37a46e491d4c6387a60fcc0cc96b91d9e02f46314ecfad725704b5d434d8ef65acc0cc834d177e2b741bb8bcd2c920bfc1f58ecf021a058c96c960306a15a5608692d8a3a31b342b7814929a50d36b59877b04fa06641a68d59079e38843be8853276e48cc6b2434d83420fcc1e391d10ee65a94b4a83eb05fe0d328e8c3c71c3247445b156d3877a192ab39c5852ce55a7617f969cada3052481e56cf87924edab66d6af23fe) (ReplayFast.packedGroup 6 0x4240d485971c2e15ec63e83b52b020cbc27b847b24fa299a0ddc3d701c215a40dd9395224e10141d383f50542512c1fc84792e624df20ddc569034e0f5c24b84950616165c2008381050a58e4a3382a105460ed48ee90eb294e04fc0dd856109860c8c39e85370bf25b7c26485d0864711ec23c8509083e0c8a9a6d5310e4e4d1652583e7149d0c8e93e85810b322024191880aa3bb0c2c2cb8331259e598c9d684790a8e14dc27e85d1a58e1742896c1e72e1931f60d48e1718fa15ec1d383b503d6081c8ee50ebac72069c1eb828505420a8ca5383b503d6054c0dd95d49c2f0f5c15095a1054931f61eb95dc85770aec05886810d3e5d441e8840528ce0fd413983f92b3e5cacba54323aaa61fac26d8c0285770c8c05882bb0d025d441e8840118f91ac629b86b098fb0384acf972b1c2e31f2854d44b08f1385e0d394b9037a152c9a643238212040c0d480b10576125c34f869d2ea20f44200838124ba51c4a3391fb06451ac687590a88647165c19180db2e561ac4a25911308f214dc6608e168647530489685470a9613f41dc8537064611e4b2881bc97f755645fd52698aa6157424c523981ae081ca529690a283556460650eba58e5cc491c927ca1d3556454e4f8faab229ca78dc3cb1e3517467c785d0910b222425288849bc74e1412782531dd10a161eb8321065a4eb40de854b287d02c6142940d016201c46f185092b9e4b1a6f1d40d01620a1403997510d0e0fec2cb853721d502c6874975107ae0a142cb80b1020a4e9c1f9920d2cf20e04a6385370b4e16fc91c92c7090228a6acb81c0816343a4934975107ae0a142cb962f291a4b74087864f0d4254d4b9580b7053e02c4514934507f210044c885372282378aa06d75107f60a1408683f5236a54d4b3585970a6e1a1c875537da81a5524252937c85f30acc17c570f883a17242df86eb0a0d45f61e081b4a2e745cc8be844b230d5c360f582a0ae171dd43de967787ca0ffab35cb55198159562248fbea2e7115c2319172aaf3159c2b28d268ba33df487384690ba142a61858f7d21ce3a3c8548469222609042e8556d84e61a946e49236a8fb193c02a492d87ca24b263ec56918fa51f4aa4956b2e922922ab5cf1f0efa214c9305549ae922952a3ed749145d503625984ad2e923152514d5a5145131f663e970b0a3e21445208abb0e963c7a7cfd52b0a0d299e7cf970f14cd48c69308a489e4f490c217873d0be60cea70bcf0d1c2e378c79497151e4d43a6918828521d2165c39883d1236a50341f9947d00e648dc315954aa8fb165c29b972b19825c322dec73107a21cc420283a50b7a1a94b2a93198bda4c64335540dacd61bc22ded40d0c7655e42de86cea81b179c2f58336a6fb2a7455a8ab30ada5562918c597246243a25aac4ad096636ac2908b54a473164403992392bd613f4281810d2ced450611c8253228143a687485912ea20fec2cb82850a6e1a1c9be84990aae13f406d92392e563304875537da1d21644ba883d12ad612629a2ca6b268a298a875cf7d21d642a4091805b056608e417cc60905f1491ebaa8430a1d30a1496390e9090315a42cb85371efa4364091845109022ad4b1f8a22a1d35d441e885a729594256027833a8f83488c38c45d1a1ce3df487490a9212a1744746802f28191ee63dc87c0850b0a1431a84792ea20e04a258274a4630e0439842b980a25cb2142c285057211e492386a485735d4415c83d7050a1a84314862f26fa48c41d392c9054948c62cb9231298e0f5c202920d1ca70f5cb17801b01c2165c9648437259a0a9423b8321065e0ecc1da85090a62517c264957b0db215a472952318352165408183f524ba513424c855d246210dc0bb853108ed514e3708bcaa88f55645bb4f5382423d4a9bec62f0c525d4415c82850b4e03842cb81a7086e15a423b85090a621644ad2944d2356155c2ae8483275a054c918944707e65b949be8506a88f15a41eb80e1080a55b4b9483312af64df636c8e52a5e31d24386523187ae04241fa92c52add394e2c08e53295e0fbc1f58c1e8abf159c2b289f685730a1415c8479248e1a9415cc28505724bc4317843708ee5cacba883d10a1203842cb85310b225694a26855f090648c4086810907ea5714a2352318b0215a4ba242b987b20a142d386f103850a162cb800b2eb20a141eb8207057211e423d804b085a013c14f83ad24d20cf42ca84990aae14c4352937d0d9e141c2de94532e561ac693e974e85730a1410383d70c3e1a8415182a1008e012c1d694a708ee0cd435d850906ae0ae2240d55914710ae62b485810b3251f440642858b2e0a1423c847b085a552424095a50a610a162cb80110016004c22186a10c5218bcbad82850b9a0c1439883d107e65d7c236804b009e014405b833d28e21ac491482b925fa448c918575f8b2e1a84314862f2eb60a14bac8569002600442e6810d01c211dc28493070a621644264850701b61b64b9585811ca652bc1f58a4eaebb0f3ca4157458b32202440591bd0eea3bd4ba2575b8022004c00681a90b2a12648d585cd060a1cc41e883f5288d5d662d3815527595d5e2c08e52ae9729a452e8a6b2e96298abaac3d902aa012c0de57538ad6159452055698b6a55a2ba8c5970e613c4e24585db1e255d3e5188a172c7e29aaba6c3d92b8a0ce419b81e72b2d))))) (q (q (q (ReplayFast.packedGroup 6 0x184430c826ea87b111424585db087a0004213540d828e583cb034f0f87ca15a478753f58a3e1594764531186ca5aaa82ac58f07ea4972424c5e3109107ee01c85e103f53f2614682452dd53d96197963684ab00c412a860126224eba3c9c06d26dd06563c98fc9032a3d923c9c1970322415217ac79305e94ece035809aa72b00ac11c9372a69b016c11c8082a573183c95c52d384ce4d82963c60710294af693f8440a47700f40fd4b0986c20d8c58452399a02196c6de44a5a4722ae42528abea47312cc2568dae9093212421544b1896212dc559514180de089a110c3f50441425e0b583e9225d42562bc81c4a0e30f5c0fe946a9f3f0bfc9694f0f87863b24bab880b102647043a68ee7abb61be41ff4e4b907a576a717c62b0d4938b61f894dc9c2b15fc28a85989bfb52d4366950a998301cc4784bfb87de5d5a058c0b12ea10d4e02e835297cf018c717490b805e385242ac23b20e11ede2b48be6876700e46fe4307860e5b5a1d0c3b300aa193c1d082a48d6300f4a1e4667acf2392a2e1c5892aa516f62c28854892f0fac3db42a9888a425a143c071055106b61f294c8816306b424b80b10d0e39541c08401025a04acb8480c7019a03fc07c953512160a1c34f93df0b7a170c23c8419259e10dc2dc864c8b8716f40d385970d6116f60d3832d2b7e444a143c12d2e12031c066812b01f2242c07f85c307b2069c2cb86a5050e16f431786668b7b16f42dc85c10c7516f62d383d9275a28a42de85b70c750a1e29885370b220a1c93491ab0c5e5134ad4490ba6c25cec98c8f9f0c9b0f64acb95c5067916ee1f58d0c8aab0f049a641ad8b2e1cc424b80b107a239541c08401025a04ac07c890b0aaa1934284849701621a7c350912d0b7618a431781ad05420eb41d983b52a921424a7b945f099a448c97e90eb276648d4a5345bba25a142478792c70b7616d42db85b10bce164437594f7294e132ca34464d8a1202c409580ff2a6a04b424b8cc121290a4e0d5923a835b0a4c0d6864d0aa61c44a2685cc8b7749a40d645558162125c096890b0ad20e0409580ff2a6a03e407084011caa0f445fd85bb19821a7c93481ad072e0c864058ec8835b0c8414983b90aaa51340d64cc1a4fa38b414991131ba2094c749490b92161424058812d025603cc07080b51caa037402584772e3e3bd43c087751c525362485c0b1025604b407080b51caa242a2ddd4472e2648e2143c591289a16ec660828724d24c1cab7490b921615a440597490eea4504a5294469c6f11e429b4497892e5d42289c0fd0255125e24b80b10a261a7c33e8681257a39549ca822707f24fd49ca822707f215a409580e117f5144e05884972e12165c39880b1092e503407f80f91c6e144c315923729e5144e058849707ae38dc350912d0a26503407c948d080a0e9c77383d729723c3aaa4c41908ed52e628495bd08ed3c3e284863b258e16fc30985912b9e53dc09c84fc9dcf125c71b86a1016250342b480e11caa5d24a2385810b323b9c4054e378162503407f80e11caa125c1eb86a5272a15a4a46829b080a0824a9a83a507f20cd47028bfb0a1211f4b9845138bce38da24bc5130d3e125c139946728192fde1f08f0e892f144c340869f016252e409580fd092a125c89383f90ad24fd45fb525b8b02496c2cc54b98a261a0434f80b11caa04ac07091272b5a15a45fd93f58a12425623d9730803b007406e45138a265d427cfc5b70b8a19aa2dec5bf0b82565a289c5130d4202c4a0680f901fe42542cb847b2ada16f2289c6a507a2425428986350c5218bc23b841920de31f49fa45138162169ca0680f301f203fc0708e5507a24254a468405074a0f74b48973f275a054c91a97230ad2009cae785131f3d51661e68718803b00740ac5095a8b21a842cb909497f716045fd83f12aa9425629b909508f151662cb87310d4a165ca2c86350a6d51661e880b1281a03cc07c80fd0b2e169ca468405074a5164b488531246a1644b91970f14520372a52c3cb03692fde2c085991012554c5fb548d825a02c2a43d5b924c151d69308b9ea87f3b4c61d540d825602c2289c51313da142c4f44a07878656ca28ec01500160372289c5130a3a281a66bcf1f19ad4d368f281b49f3f16042cc9555101224fc49091b92c3533062c886131f3d242e2c084f78ad216620ddc6c5121502c627b8681198206ec058866f0a1215a42e8934ca7eb5c7419a534d8b02166440491b926994e962c18599101246e4a9853858e3621443f38ec8a6fb0f8c7534ee78eea38a405a83d7054a0eb477351b79dce38a41d691b6a5b7038cada5239aab22eb28eec5530aba127a8e9c69f093943ae2c884fea1d33814ac350e7946229aca438a46a12b17bca258437263242527dac5830ee646f4729c11b039d31f60f68c7c998302c47298fb50ba233027dace5309ee1a7c05885690ba23df4873846921d1394e27b869f08f531f61d6830523a5299e9d284fc8ba3046ca3a44f78162127215cc2b90861130e2e6828125b512068b98fb52caa3f1a191c5812a090aee241849a84130e941cd833683771654058859723860fd439840b185760f5c05886790cfa1a0434f869d0d0e5d440dd820927ea02a491c4285826a0562104c1bb092e12542009467050a00341eb9613259a5cac1048e5319821202142c38124ba) (ReplayFast.packedGroup 6 0x489c93f943c86873bbc04489550e261c440f385eb0b9a18543098edb1e920d0c64b4827811237344138cad135e4a426e6c0890916123472c93611bf1209e41387110d9e095404487130e220e8c1d881e71cba0ce43c8820f0026010c02485cd1b9a11e46fc87670c22396a413c08907460ec42f885f52cb6396472e848b195a1b34645480f80ba00b40c880848c37186c77d47d18e2220d230dd2750f8e49fca64861b233a3b423c8cca70d9a32223b8c043065a1d8eb49815c8e770134a1b46bf9e7a1bd47a5454d84723b7a12ac44304aa490c2a685ad88a211146ef454d84aa110c9218de108ba3bda12ac2550a0b01ac199c5530aba126a12ac0430886022404f42119e22111477d40899d1608442d6808904b6379c12b8ddb0e22095438186cf1bdd0956044825b0b5a08446f382571bb617d4a4642118422022412d8e92842302241088ee50c36095438186fd294a3d2212ac08904223b9430d825726e63bc2108c4570c0201740448257045a15341088ee11dde0ccc10181fd04aa14149d742558062208c3ab80830222047408b8e0b0de238ca108c54d0112095c116821106a6174c7968255031639cc37e8f49087f13ec21f425588ae017412a86871e1a3d2a2e9c7112b1d0cce38896ec8423153478282110322062c72887911ccd08462a68f0508ae180402e822d087a1f643eb875910460214a30880f005a383c77f8e51066608422a6c08904ae15343818ee08a9b08b4044825708ae180402e92e30a9910fe388843e8a9b18049d787030a0b1a1c779443f8c361ba20b3c04d288102260448e7c814f112493a408982ce20743e185ad0112029c21f822d135e37bc37a8df10e2247ec6f093ff1bd9059e2d68089014e10fc301822d0d3226bc6f785d32532189a053c43f014e059c22b805b0a0911fe3eb937a82cf029c3e1881d087e180c044822d135e059c2e98f1c82cf11a4a2e40a7887e11a40448711104e3a7c044843f0fa2016c2a688230eae4e5440f9227103a51ac70882ad045a4c748fc860304320f9c0f083570dea1c04720841100621d8c99c92751e5e1afc40a847f014e217439140a78ee2029c0cd81670e751536a35822d0a9939063888f0723f63c024d7c711104d1f4602d843f0c060224116931d0fa21a6409189af065e0cb47a28e5b0ba600b471ec62726e24d324d7c05b263a47e471e8603043239047a38f191cbe4e540438e2304223d04746881d24fe4ae40b78e7100e226ba72fc75124fe4d2495c4e4180b64c7438886f51d8d26be02d821101523d049248e8d0262208c72d8757005a020a3e8c43f23f23b94116860300b6086404487110c2e3b2c3e893951c82397c4d786f51cea3c2c10896ed1c4d3c2e38896ed1e8539d62fb8713065e07f43358f429cbf10fc044805b27163b2a720c05b272a390471586990246020c043802d1cbe0cb410890ff1d1a207493f92b909ca05bc73a807124953b2e77286170e223c8437a88271e393b1eb768f44935f1a547464827865e5bb221fc08904ca3a4a044d4b91d263a042d683a307560224315862d087e3c34203881ba5062cf41b28b48887f490c7868f0b1e4902260f385eb01123a0438987111dca173421f8ef70062117411687110dd63b2c02d8f2125821e5c3ab881a887f10fc018844b2992209c116935b1d8e18d437089ae9d8f3c3476f4827845a3b7430788270c6a51149c18f46904f18dc4d7836b104e3d3c159869f1e8d10fe388843f0dd63c1a21fcec70c1e08b496087970fae017436f8451087d0226a5c8e810b5a379c6f080891dca4c946ef40899bb2183c034822d076a0eac30986111be20b146f6808906860acc3cb8f2b0fae504a992d3251be2532638886eaa64b37846ec822d06864c942228de0a97316b430f8272a94b17dc38886cea91b1c0c6f753738dea5c947774ef39e1a3bca015c02b26e551163898685055620baa08c491084d3cbe23194449e571b7c6894f0b9e16112c6f949b78dbe26da786c3a3075610143974e6b9cd63bc43818f489cd71bf479745ad8b5a39ac22192431dc7113c22d8ef69cd7099c74945ad84ce39ac7888e6b04ce16b412c88371da139ae2d6927f0f86098c1168f0d1e563b8c8ce8e6a9dc7180ca08919d1dc53cae12c8e7c9e1b096479582630b5a5234a5294b924fe08b43e1931d29921c4478686f30c2e467478c4f0d89ca13ec21f87071e1953263888eed0c2e1bcc272843f1dc552e62d68263297220dc77154b9845a16b43e1927f0112467479054a5a91a09642d6927f087a3b2aa46c2591d1601a473e4f3f8d76193c38a45ad903a098c12c8267045a16b47494ee58e261c440f384190bee1732766c7031e8516b67668ee51e5616b41558f3f1d9652347634f3f905e3cfc77b45ad9e5616b4771948d1dc13cae30086031d9516b6389880f1e56185c3428687275e3bfc2d68f0a9e571bf4783948d1e413b96389871103ce10642fb85cd0c2e3b9438386fb1de13b967958ee51de24c54797c6f51ddd3cae3818f2b0dfa3cba795d3150dfa3d22766cecd1dc63c649ba87030e0e3bdc78e93151e193b367668eed0e063d14a468f01262a1c1c795548d8baa4cfa766c6010d1e4dd431385d31d9a4e0c7634ecda7063b1476d8707262a3b32a35c5d50ba63c12a34c28d24f12afe32b865b157d517e1ea81bca88f)) (q (ReplayFast.packedGroup 6 0x254e2c685609067069c2db85c903761b3c74e454d8a9a254c41984451d11254e2228e8a906726bc2a6841b083a20cc461c59b0b3a15822a6c4191d0a435c8648e83089a256486540218042110c2df85b713a2153431d483388b2111486c454d804227444d7841912a61a1c34f86a1106611744aa844521ba3dec86f85db04d2099c85c93c5007a0a34461854c906708b44e884192192434486784510c0e19047bc8261214a01a4159883293a310644e890c9089e43324e8c44508b6436a4a9c953004126be20c90d7088a43924a9c4430b7e16dc31b48c3a8ca4d2a45fc95320b5134626887a4915304fc82d43218b7e17243744021918622a41908021083222fc5058e8521ae3a0c4acc59d0b36476a467c41b0b2a233a45fc5b70b921b3c45f48db8eee1fb426d48bf88321b148694321804214242bb88bf13d20c82467c0fd093522fe0108577119e202c45f48cfa3822842464c3d1081522fe2848ec880430084454c955119258fc4fb402191b6169420c84750042236c2e485b70d9e18d45c587bd079e1a8439588a9119e2564b3b89d0915315dc20c86c52c7e460c46488a9117e123c1f2837b0aa9236e4d78a0b2c7e236a010c41908ea11dc2df85b70c7209a404b8267035e17142db80250026172401081590d9e0cec33180d7172227dcb66899e9723255420c8b91191b123c8674b9188323f7a4d7c581135e202c5c5d1c113d228468e586c513ed25661bf895891c312ac508851711c126be4d785770b32234e28a852b11a527a61e78775238257b471449af8836172420e92fd23f65692436c86d095a24da4aac48d0916135a4a9d1ff1cfd254635d813f2b09230e461963f13d1251e05a84d7ab8239fa215c4d7085522562ee8fc88c8f190c32382c890e705240a28b90904f32345c5814715f51afe02c86be84331f0c93f93db04311dc602e802f22511d162eb86268d7f00bc0c5824901091976b99894e89d70f54a4844e9891a1d12273c4e720c213ac87144e789d2139c83446518bba153230dc2471d2517d62eb8247267d16ae32196c70cc510a601e84288a9b0a34121927889a70f3c8f38e7e897b165c39642a988da490a12ace2b0dfa382a120d44b011108362958f0e81d3090430181230d3238f2044c0891d15031611d8e7c81133a14106825501121c4c38881e724d20aa42f58611112a17340099407018a4a141da83a30d0e1a7c15284bd091603a472191270a9a12846f944bd8666449c76a82391bd612860929622818b1c4c06242a99d0a0224154848b091a128479993611c3512869348e850552123441342a9a4d23a1412a8089055217d42508f330666038434b8daf08f201acb7181250c36386a250c2a90bea49a4742825501120ccc89386bf20da1f1c3e5927f0fc204848ce84bd0d263b52154d2690112134c15493611c36194435f8df48553134c34392691d0a083412a808910e63ccc70d80e91c72449c76882390ee2379a074c5db00c6046c25e82a90fbe1f7400184a1244e49fc3b0943d01d216ac166865c90e749a426988278aba154c24d86bf841a022489386bf104e094c3b88dd8904f08ec106477180d60494b7146bf8476381a328c55d0aa63c22269c4d31d0a1a1c328926904aa022409089470c371c447998e390bb61dc489387c71da249fc95c84e50dbe4e4479d44d3a4d21a742f89269041a02242698edf04723b7c106823b1bce083412a8089047608dc774840d0e763ce435f8e570c363cea328c063022a4c0a269c55d0aa6134a2fac7132d7508361068e848ba7018c9bd44d3a24e126a1a1c69f24d10836209825501121c4c38881e7068600ec26985db041a17ac2458ca512aa254c21385cd0f8e17ec30886130c5232cc34486511e8e1b6c40a420d89a60d0c01d8255011208342fa85d30dcb49bc90989ae8ba73ce424584d71959083626985db068600ec209825501121c4c38881e7041a174c245895512a6109c65986510b9a1f1c34485fb0f863cdc40a92b50c2e3b4479d86e52655174e10684d30112122c3498cb2841b134c2ed834300760954343820d0c0221cc313420d8d0e134c2ed834300760954044871103ce122c6528955084e11e43e5804310520834144934b27623cda269c34304aa02242e98c971b9a25442ef84d7194e25646ed8f3309a6209a6edc0890e261c440f393610be2386c2e686290cc53736044848d195a135c7a1926927123ce264bc601192e1a648004c978686174c300825512a2135c34c9016935f180434993ae92a302247a193611c4d209e12a8089135e4d846f5805d00624ce40918de88ee300dca0843438112209ca2887130686122c24687710bd6325c26986630d3649a2269c5eb04aa0224389871103ce3d0c26985cd0c2a184476a93831e81134e4a8895908e6134c7944c978112514412a89af26c23d0c6f585df00ba00c409180830ea6489c3628428935f17ac12a87131b96387c01886630d36048c99e8e228ee31234245808928a21dc44d7808928a24d847758ecd1e6526be7058e270e06386a3b8c08928a2095439d832d0be2082c7a18e1f0f2211e43b880d102b50d0e41382550112152c6528cad068650e419684790416056c90d877086871b14413808904aa514438983431e7218044d78f4326c217c43318e270d0e40024d7c5d50c021a4c313881f103a) (q (ReplayFast.packedGroup 6 0x173430b86f51d81396612083b507460a8472c4e5f802609041da83a305421c4c38885fb0b9a397c75b828d091625b272fc45b0916278272bc5ad1bbe09041da83a30542397c72b85ff0c06116c2458cef051a3b043e88ea89cbf09041da83a3054216b472cceb7051a122c67784451e21395e12083b507460a8422d86950bb60904707848b19de0a3c7018e57045a094c11d8dd51d5201bc01f809e9caf0904a10803b29663922707c6950bb600f414695729bbf090475d8f330d3200f42f1824708b6377c70793af103e4904abf81f89c1f17fc30190ff0fa23b526efc0131e66090438987110bf23d0c6ef85fb0c0617340f48ed49bbf090475d85e3007a4ebc40f8a5da44e490421486c903f116b60098ea504821c4c1da8711074616b40f4861504be173431e84d5261217a41508e57198229747428e97048239e4146848b19dd297603982411cbe3abc77f828d14ba4c2c72c848f1c1d29761208eaf0aba154c6ef82450246544452e4e5f88ba397c9b58dea9cbf01cc2458dd11cb309041d1854b26de4c2c0e28e59051a396e1478e029cb309041d883a3067a2e8c67a92931999395e75285ad04be18f434f91dc905f091499e45ad9d4a395c1a18269045a3a2c389855d0aa612649e386110bd21a142d682ab105e39f272bc3430c79394695e87889c9f010493b4e438cd252fc74f4e4187c60f042b58fb5036938f600982a5054202a491e4e39879e030ca8e4e33875a0e7c19a4e2b80a241bca0593f692d3091c14589689c23004c06692629c0f417c7bb8185205537d64398aff06e22bea439c37706fa321a413c873104d28069ab8003253927ee007930493ef27dc7bf8239215527de129823b1ee9279628a97569397077c2f1803d2a1126de3a6899f87824c422dec6c50ade16f24c5c56b1d92497c4694937877a0dbc1ff492d8b260222469c3c12ced1d5612487548e431b142de45c98b024cea2dfc3f3241916de8d382b32291107628f95588837034414f40258b0221da009c0250b7e172437580130b6e107428492fd11a5004e0128013083656942df85c90dd614c4390492186ee1c3a48bc72d1b7d24161f88ea6919f245c85047218e4243ba452d15f1113090c123822f2271221605d8fee90ef14ac2cc486d81ba5caa2e2c3b50b8915f68fb92608abf091411782471f41106688782391f1900861f2801b86fa1552009c013004a16da009c013119e15f43378681003624dc490856707de496c29588a480371604337841b2a620fc442e8785039e038424d859111a6157c92d40138cde1604010857d11121a0443b83ef0e4e21743f385671d92221400d80130832142423a84770c6a0262010c57d095a1a044c5802105b6272a010c4ad0afa1a044c5866f0b020fbc393885d0f0a51b4436859510b247044428013083200841ea855f07ea49746f9840b0d3e11e49f7920f0702267a010c4ad00422412442c885095a12cc4f248e7a9425a82044c0fb01112386b789530913712342458fe68afb00942be47218dc226da2e2c241054115f62db855f0b7e171434288e10e421424337841b113603fc24d857d0e5a24b41f9922b274a239a496c5b70abe166440491b924b654c4496493f90664e5c9d349318e5a52421e5c3cb051e06d2480c241076a0e8c15048e188361654086849a8e4319bc2e285bf0d0a48b401285b708361604390885d0f0a1f9c48085670b32226c07f88e10b22126a480c0250b6e160420e893707e207340b190eb13f627dc2b289008e4300942db841d0b021c84a9886d925fa1fc449f489b9262226c2568a009be70f542024931895624c26f8c3c3276d12c69be91bf1bad129625284ab096137a6b03814728f1376e92f83fe9bb314c487848e78042239a6e6c6e121fd32ce0688128994f099c31d4b8b8ae21b248ec4a0bae1606ca4dec3710d8e0f0c90794d310a60e4c9f145b7937a282c2df85b70b921b3c5c54c97a3ee54c25c8c3810145192e1f2864a97171bac3629208942342e47bb8457217927b62258f7e93a33ddc85b844b2171192e1de95c90c95271636f91f51df126be88c82391f292566727931a92a70f0caf14931896e222248bcf89046642d2480c50b0b3121a61fa945490930e9c14f483387e64a5a372c5dd28d115361458cb088d708248da445fa2e61154235846122e9114e22384531f6d0d2e01e88488643117c7e041bbad020c3a044c3f72385009601085c50b6e106441983210dca1534012859d0af2198c4828477122e1954867848d095e3f9c434812527310096010883306421b942a685bf0b6e009400d80130b92106493689590a5e0ec41d180890d9e1ba43978e9f1d4606ec0e0815d066e0e049a1924b136e39f41a58e628a9b1534480857912623a2c4ac926c926315342e285bf0836106420e858d0ac2022473c926909361a141608e7d045e5112372cea5106616dc20d85c9083a1b3c88581bb0af2254a190c0210b6e172419086e50af206eca1746e599920c86372802110661cac49889d1064124c601088330dca256420c84750d3e26ba190c9590a9a106c20e8901138a15e49d483e50ac224c42be858b2a6227b4190885d0dbe1e14877932f21c5274633789af8b1a5132372c54d083610642a980891d0a3a947458e790dca12624aac6c51d3d1b9601e869f0d3a3a4c30d86e51d2d) (ReplayFast.packedGroup 6 0x245c62383d52922345c1f68d830ace160c0e78ea7039a03846c681632bce4e64284921b0b323384724d7191015245e4df89171c870f542bc8f691c460702718c6c909b9389e28b8eb09c47415463e91ac9c3f160c96d47478b0215943a394b49c3709f406581052a5d282e1e08a0a9c17067cabb83fe9c07163c3e2461b884235ea2e2c2410b8a39e4701861a9bff163c8ef801324b937f61f18df9ac9e0732258c37d078612c26f1c3c106fa356e8f2960682c305b40b0429988ba00aa14ac29505320ee264ec2392639322622784b9253e4dea63ec0a9008e004a63ad1c318b30e6c0e1455b80ae156a5ffd01302323e1a580c5650b31054682d81511c512ae61e1949f239e254a549c45128dd004e00991c48443004c1104a29802628a24b4c0132e991936009864c8987004c26147c1802631f23cfc0132b8919ee00996fa8ccf004cacb45f98026553a2e6c0132761154e00992ee820f004c083454f8026153a282c0130ccd10fe0098eb88853004ca8343b7802619ea1dac0132ac10eae00994f6850f004c143434380264b1218ac0130b99009e009802684e31174b21425588264b1a11fca9327f9084630780690f3e4d643a241d988520d0c6ad81d92532187c10893150e2239ac9e886ea846b15a42c097570b320e343e041d983b20d0c30f8429048209b411f84290686076411a8553075639f474091c304aa2ffc42e83f10b121e14a1581cc84ab10a41a181d9046a08fc2a983ab1cfa3a048e1927b1df22ffa11fc4290686076411a861f048208fc13880e11ab6154c1d58e7d1d0249eca578ea317fe4db492e424b8ad24e1211fc4290686076411a861f04820ed438883a3076201ac136936f066a322418a86d10bda0a8463a930b0a09076664e8b0100de32744b48ea508520d0c6ad824b044608b40ec82411d1639e474d8e630bae019c62c41d98756154c03789690aba0edc24d823f024a076211fc01304820ed41d18ea50e2625a4ad1869d05421c4495a8c9d08521414677823f1bfd092e00982410e260ed42ae87110746154c21f824b256a568c34e82a10936387c2828cef04aa08fe12083a307621234247823f1dd63aec19b8f430626332a125c43f0bf208b46fe824b1c361a3c6f1881f1572490470f83a30a964c3c705926b1bf201040e180de9c3f00fca0f4e1b9e8e1bf47764dfd84963a6c3478de31bfa3a2a6f1c2410e8a378a6fec81d24fe4d1c71845f98c3e4c3401f85f89bc73aac37e8ec0993b37f41a14969868625a494c896916030d0c30f8429048209d46f183a30756101464e8b0106fa3a024b4cea508520d0c786868704820e8c1d583b100de37f4202873112d24d7c19a8e4292d3165c155824102223a2c73c896917ce37fc0928e309bfb113c745453580264e3c02285348bff15bc6fe424b8bfe17f47a34085805e0164042423f8be617b477f4235848208fc11a8eaa847f0904125823f1d51356e1a184291d1e1c1c7404235849608d47624cd59ab6333432a8cd49ab7196c32b8d5a9c27004cb99963286870d0c7494e038e2637b62f2866286873a9421483ab074610141a1872e9bcf0d8cb444de180824b7a18ac2411bc23aac75f83151c91378694a8313062e39326efc5e51bab1a84332402ba5464a9c0154d07a45a341a0e2c09b008207126e5d27f087136be72883b298ff0e0433447d1ae321ef2108cee304211d9e2bb85548bf3090473c8e9b1d264c3c6ff449f848e08bc768442988524ef424f45ad9232247c166891a893f10a424f85ad1d4a09042fc87670fa244c475b8ebb1baa3acc091825300ba3bf401490728fa3090463f9299048e31d413787d1103e2074920927f0ffa0004017937b1bc11f4612386990bea1d1436e87d11e4131fe7998de71e22048c2ee82450ee311443b84767893e1c4c2f786650d3a49a22fcc49f04821c4c2fc85ef08661994343869d18fe3adc6ea8eb31c063af4129876698ff0a2c70d8dcb1c26297609192f28bf309042fc812314ba3aec7998f150d324bca52ec5f90a0a012c120828d0d2e3adc759825300ba41ca2fcc2411baa0a346f545058482141472d8eba8a0b0a341458e1e893f09041da83a3053e10cc2e244298b5a3a4c2fc8ea504820ed41d18e850852127c34e95830a0a0ccc01f941c893f3a6c55c85fd08b61a64389824709d21d1440f924112de0a2433585ed093e4f948ee449f8baa00f452e44299d4a17e4742845b0baa1a641208713076a0e8c24f829f0cd616cc2f6869d085200c41298c7f0bfa4dd4800881f1c06297652e8e2698ff090475e84e91c4510a62148dec893f3a942d685f91d0a116c389855d0aa631fc24f84291bda1a74ad182c1093510a61208dd5048e00f42ea871326ea207c9139241085225bc0fc82890cd617b43648dee893f17e4742849f1573090473c449f82463a942d68c7f08b61a64389849f157249a4ad182c10255127e09182530062116c2ea87130d3a3a6c9ba881f1046489c9208757085225bc0fc808701060a240a480590cd617b400981e90aba154c24f80a91b5e39747398047238936be91386c9085131fe120826f1cfa116c2ea869904820ed41d5823b19561a741628c7f05663af46f6803d01d1278612e82c28bf33a142d682411bbe395c2fc8e5f0026396434a82410e261c44245845b1b5e383c4f086a51d7e)))) (q (q (ReplayFast.packedGroup 6 0x8c0f681b507a222b44b183b90352246c0bd8a6c836b14142dc81e9002207ac00c85cb03da06d41dc80b71d5e1b4409282c312be39d476c82b11c7d06d62dc85cb07aa1b4473a8abf02af0044011815681ab0a2c20280d5036a25e432a896c836b0f444b083d511d6480c4ba91e9108e46e4a7d896281ab10141e881e903d6172c0f380d5114a028cb4b81b50d3e0b1443682cd12f921b60f881e706ea1b1c89241b583ce07a4452822d0b8216e431c40d58a0a0a2c2dc85cb03ce0eec1e883d501460354474894b0aee1b4473591e9036a21b206ac6570b965b14b4b88d70b8216e400881e7003e26a431b886d012e035246bc5cb2d8a5a5c30f81e903d618d4901869f058a235c479890f11fa1b1c294856928b221343a489211139235e2bb88d7134a266c2948581051e16649128e2891af004401181571ba63a9c46b8377028a41126e9c1e71cba16040d088b104f2125c45a486d851e0a347f84505851621b46ef83d507a2374c73885049d3f008c008815703ce23a44a588a71cbb051472e45058b7207a42e581e70da214144a28e73851a44d2738c1e903ce39d4735828d1f2e08e488e4dd38b72004401185cb03ce4b0c3688dd31cea0a348504dd383ce44d46e990589cbb0a348134ddf90da102a6e9c28d1ce521b614581eb03da21b41dc81e703d2374c0d385b90022008c2e58e77051a25148da92c31cea1b4455fce73207121b61ea886d08060f440f485cb03ce2afc452969703ce07a472f8504957f100cb9983d507a20eec474894b10de15dc09691e9036b02d4428874b036926be11d8f908a0b3a7c4d742f981f60b0a145c05523de2afc1e882f9045a17042dc81e903d6079c93e86391bbe258414590990d360b34162897c851725840f381e924fa00440f58023045e0a2c16690ad1fb625f434d85049bbf16e42e586d10d8e15360f481e7216208bc84e42f987aa0f442dc85cb03ce0be46ef88e91296251436886c70a99377e1ea83d10b72004401185cb1bbe100c9618e710da23ac26efc5c703d200440f585cb03ce007cb6280a31cba5a5c6ef80d5024a42fc84c90ad21fa0b0c8068313056225f2738c3d507a20044011840304d24b0c738887912c2025c4cd84d703ce0a2c952454d8a9a4272738c5b90b961b440f392f685f30f541e883fb0b7207a400880230b96079c738826b04de100c96186d11d62135c99b887905f2218a758c1e725ee23ca17cc5c70b7207a40f386d7028a40a481a805b0cca1a6c34382f9206d39c61ea83d1077621bc474894b0aee39c43be88530d8e5932738c577266e06d255fc05523de2afc1ea886d8022007c4364abf9d662afa72ec5c71d612afe1ea83d11cba004400f811101aa2afc7384eb387aa004400f811101aa3accb62840302423fba759c3d50022007c08880d507a2171c1348eb18146377c2e581e71fce42fc84c8e672d2e258418990fc9d5f004400c801f034e035405b4eab83d607b41e9912d28fa0ee24d4c6c713513a9e36389a49d3f09141178fa4916722cc0a7889c9d3b05144834e8d86b23a3274bc66322593a4e17382f312f13a3e32b88ea9d1b0e5cb564e8b87ca52d48e789369d13051c0a488f29bfb161c0b68dfc9d0b3a14228845d20913a167af84451eb93a0e1e396ca9d033a041ae835911753a06459836313311ca615987289cf7046c8014e798cae26a272fc6c71cbd39d636389609ce72584456814511d539c64a585b90b961b443638fea9cd71b1c4a548dd8cae2372733c28f05164262731c6352d8926764ce86cd13e5397e36289a09cbb0b8c0f481eb05da0b5c178896512ba25e41f994e0957f251405d88e894ff1b845524a79957e29e432a8a7e9cb7066455b4e5988a63eca083c2c92cf2041a06bc0150016035a6ffd60f20b5345e73d81cc99c315d405e85548e6715bc3ae439387ee477a0cfc19f1ae20e4c6c78b471b1214843998c470b062c0440491b91bfe345c1f085651e0625aa399c3931b1e33845538b471b1214842b2819f1ae237fc68b83e101fa1ccc92d82b5202937fe1c98d8f19c22a9c9168dff188d395e0b68517225d394607e93649c9b0fdc07d81d49bff360c2b3858301fe37fc2cc8509068e36342858d889bff03fc1c98d8f0b06067c6b883e3101246e43938d418cde1272670c3931ca1245e1fb8dfe8f8b148c210856d09c50d1eaf3849d02c619bc1a343939b122d1c0cf8d711c6a214c3a683c3122e2a9c2bc89bf06fa5c6c6eb82db07ba0e4c62382e71a2e477c8e8858f19c21f140808d4107b628a248bc19f1ae20f9496a94db19c2360c93088472372393448b8d7a9c9b14bca6e8d8c922f4b542bc819f08861cbca87480d87ca569a30dc5e72451121e24387a487db147c580419f833e15e43968e4c833f2d1c48b8c4707aa070409f861b1b1e395c6c18567033e345c1f6852b12d644bc07081632eae496c36c866f2aa252aa0cfd2bf06ae14ac2b38aa70b061664404880d237a1dbc0cf80771dea03840954e578c3639467288d8e8c372d1c48b8c470c362a9cb108d8d0b1616842978d7b0952360a30dc917188e0fc41ea81c1027e536c6c18ce10ae64984423884d23721fb4a6e8d8d1b1249b436285270a5e186c2714e4d968e3934a8f8d8e9c9b39345538e51895a360a726c917188e160c6c185671c9a46f440488769c9b) (ReplayFast.packedGroup 6 0x273409f872113a50cde0f48e7b05620acc80a869d201d07de33d81eb03ce0a7c33d83db11f20f5c4cc96cd139905ce19b867b03d207ac0f3817307fa16fc47483d31066240414f89130d3a07da1fec1e703d6106c17c88f9125207a40f3839710b21e043864173866e19ec0f581e702e606bc1fe88bb08321df44298e7f0c9e46ccb368998883315dc0f581e71c524ccc05a91e113310ff60f4801103d6079c1e9883325920a7a0b9c67b03d205cc2df88e91202171c2dc86810cc505ce19b867b0b8e16e40f481eb117621fc47c83db225a271c33183fd0832253c2a78269273a1a7416382c501c20fdc4d5892902e652bc4e986d90b22243a2a7c1e903ce09bc31a84a9138110662e081e900220064116807901321064117855f09aa3e9a20cc1e903ce3e5c7c586a1135d0ff62a7801100320ff411680990831153e0f480110032079c1ab83fd045a08dc121824f01323e2a1fec011003219744a78e6301350cde33d85c70b7207a42a7835707fa246c28283db225a193c3318337108e46f48dc837d0e1a1c5c450491b8a9e0d5c19a88a68a9f153c0d783988a9f171c2e085b903d207ac2e581ed0a0a069c1ed912d0cc6246c162854f0d3a3a9248dc50507b644b432783f712460f0c48d4923914224cc49289530ae62462459c1eb03ce106c28288b30782079c1f283ff072e1ef2490c3c11d19246e0f488709233281c3de471783d648ca19bc1ed03ce1c5cb4e86bb0ae60cdc4ce441b87b6106a438c8711bad19ee48c891b0cf6258a368cf031de919ee06283850cf603144b2974112ba17040f485cb0da21bac37090b3056203f4809467b818a25942e0801103d600642e5801f0da21bac37083f71d4619ec1cc491b8b82172c375966112c52466062896506ca258a0fbc1e9216a079c8508111024a3e2448c90f90d3644042ee81f721c9246601785d708d203a2489c5c70b723a5a487c019004656942ab817b0a0d238eb7c88e2920f26ac4ef88ba91fb049414f48f38aea155220cc1e903ce106411782451f3123ae75580c491d30fcc75548e3a0060acc80748dd85e60b7c4c048d781620662465c52f24d922d637089aa913b26641ccc89d115a0e62459c37d06ca22d2456c5b90022008c2e581e702b256521ccc3990a09227628283e506ae0f041ff88410f7a1aec3ba91c120b604fc1cc889d293a25c4ab589f2914f0dc41b28996914b07ac0f68e991d360ee219ac3d706690e6672f83992b0922760f681e726d121ee07e8856866b07b40f3833712a20cd2438c7bb237a46e4386450591ea0d941ef850490db14bc2d2428f9cce3f9c147828d1fb1218e17f91d0908359141ff47298782356a386cef52cfe54c2368c8ad12c6277c48d4665913a238c4ef88f48c7325d4167898e8b6f2ae449c45ad8b0614ac27b454dae3626c2282d71b120d127e28d8dfc85f307a40f583f705f1125e2908b0087330e6445988ca87333a2474e89a0844b0ffc420870c83e307c4749887105d2225a0f8c87f13ba0bac4b241d19d02265c4d5836f1169035606a895d13020ba44c940d581aa259416e897881ab0b3c16989dc818b172c06285c10dd607c406a83f307ea0f740f48019004608941c0817b0b5a16241cc8949114e1b840b5907d05620acc0e8439983d2079c3708399116205ac83c822f20f90e660f482cd042a22b40b5907c844b079c062839b2e4203520f8c0d5018a0e6c0f681e712c607c44a683812b3507c61f982cd12fd035606283f3044a03544b1897f059a253206ac5b90b961b4406285c10dd6089472f83f307ea079c06a895d12fa25240f886e1226503562dc85cb0da20e6448c89451296068c2c483cd01a90e660f482150dc24522112c0c507e6125c4bf899712c60e6472f85c10b72172c368849f08025b14b9985050c6e025c1124505ad8a127c0f386a10a0a0ddc45a4505a24a0a348b6449f879a07a40f3914b1ce60acc64b8716892f397c06283f30b8216e42e586eb0da2125c4be835f0dc245bc20091a8892f16e42e584970da2397c06285cb0b821bac0f486e1235216dc200869f2d89125e72f80c507e6171c2e085b90b961a1437586d10b8e16e4332849712ba264c32b8dcc892f07a437085b6874715a4a2c43999cbe03141f983f507ba246c4918925123e0bfc13c83cd11420d741d186e107310e8e423925912650e668dc87ab0f620d3c29f8728844b03141ee822512c60b4443d422587320b4411289608733068c43c887110c61b841cc4225844a22b2145c28d0e3506d615a82b32031055e370899681ab09e424b40c58b72172c06a80c50da2055c72f81e71d7e0a34b9d8f4282af03142dc85cb01aa1b442e38e751e96055c395866512f21a5c7a14157818a25844ba85690b02483c42391b9061e258a062d1b5018a03540ab80d50b96170437585b90c7207a40f381b51dbe08bc76141b58b8e16e40f481eb03ce1a7c6ea82c5036a3af47548ec105661b844bf41b583d208bc76e8ed50dc20a344b140c5836a031406a41b587025b12062c0c502af0e8cb91835702ad03160f481e7018a127c75b415792ae2514453894d079a597206ac5b90b960a2c28280d5036a21b41e883d508061b440ab8e5f114a09a42a68e9e914b193c35588dd20b239e40a28e8f122521b60da828b03d607b41dc81e7051a39da0dac1eb0032)) (q (ReplayFast.packedGroup 6 0x4412028c0e921fe021c87b8039213e0144809903b224e095c86290e304a6115c30087cf101d03a601c909f00a2404c04390f701d244148938257218a1c0c8868807221103a604390f7013b094c81d802d08d2048c99e90e280730144809808721ee40ec01c809d03e643fc074881f24824f3436a8fec81d303a487b41f39f0e00d485990f7048e00e434a86e52482207c23487450bfa519c882409da1ee0274920881f01d317d4871409d848e4f343fe93d91fd9014604390f700a2427c2eb824721c6157c98f933e80af1b9414687a080a3021c87b903b00a20004019802d1fda3e1c02b825900de4d849a190e321fe18648829163248620c4221847e80a3021c87b80511f0e027412c806f2686438c30c8063220a490c221937b0e721f547f6882d26c2458c87f409d810e43dc02bd0b323f21e5c3eb855f21c501462fb8051010e43dc81d811704a6015c0c88185218a41a404e90b323f21e5c3ab8e3b2699027612b807504464d0c87182ab0bf6115c500405780ae438a03fc70721dd015e921844304a601fc3a8927f00ae4dea043d0e3010e404c03185e92076046c0f98611048603a404e90b3006a329c84f409d8bd20272074d03b010e404c031811b048607cc3088f87025600b4228842521660aa416090c501d2288a160c25f28590aa6043812b1f0e404c08d903b058243ba121c44308e211b47c390ef005a10940c990b301021d4c3a8924124fe10f421d85a909ce01d492a9251218a427c121941683e7021c24e409d84c2509a043d03b010e01c4035807320d23e1c87190b3006a427c01682390f2a07ca043c087213e02740f9c2a921dd02768718087213e02747c39251216608e481d8193005a016c22a9326813b11c492140878bd2021c877846d085d021e81d80352166021c0f984331f0e0984022809c8867048c23382c18326288a0f9d03b010e00e422184711f0e438c122812303260174549933d112a1d4c88290ff2482449c160869b04be431450d8a2d05a607ca043c0390bba43bc043844308e23e1c09690e30326017444a86d521fd021e2ee90ef010e3e1c13080ff1981021e088803900ee09142338193025a021c219875321fe490437245dd822211b49a98f87025a091421990ff21c61774146877081d3065c0c890ef265240ea01ad0e3006a03a42288f8681d300d40748755888a4352074c03508864ee407440358eaa00d47c34755805e1b06091842481d343dc2eb86c10eaa3e1c01780e88eab00d4360c44f21ed00d61178035130e43da358c845267d00d611793ab202601ac01a8fed007e20dc09287890d624354238843327d243fc13485dd0dca0a34862803903ea40ec18991c9221100d61179383220a13a486a847127f600d430886e5287643fc884869b28691a36958865c8cef1c0c86240058916190434685fd08b617542088677287a49bc95d84230fa6001401d909f0d8240eca2891088cef19043e387cb24fe20ac3f084390cee12e41f7856913c91c1e38390c4805700ac3aa8fed18fa40ea43ac46d08e643547c3848b0bb600c402e81231c3921be1bb86c728fe0cd20eac1d703aa151462c4805865e503a3b2c00f052b002c0c0424184820a5238bc5751c7119ee0a78b8a885700ec215445388aa114a332c35d1f3d197602d8c9c8ba701049f745c787a610222afc44f0ba50c5e2f1923a83f70c5c0fd41cb8b12072a2a7c19f179d14161208eba89870d7cb54443fa6ce10fa15bc3e7056d0ae66ee82b888330f6451443fd8b9a130a19ac3c510090c461208990855f09243b242ad8482444a14ec3e92be507b66ed859882e719ec0b9829d03d906d60da90230562451a14ec3d3225a07ac0f3829f055a034414e82ae861b14ac12542af8b8e16e4331864f03d20abc4be898912fe0f242b9871b108e46f48dc830d216a36fc48f963d2b750c3639594fb131d0abe0f483fd07ea5ae4157869d11c50a762e385b907a644b40f581e7053e0ab433180d103d20a741fe83f52e465ae420082afa16a0ac480a429d92fe17042e588b10dd6277c370829d123d0ab61e9912d0c9e07ac0f3829f016a135c2e085cb11ea199437586e1053b0fd475188ea83ef1cac88541ed8cf607ac0f381ed225a0a8c8d983db016a227414e81f711f10a7644e80b50a0a07de2bb96b71c5107b60b9867b03ee07b41cd83dd03d6079c14f80b50c9e0a741568989078615cc38d88530e9a0ffc1ab83712e4625f2156c2db110e0f0c2b9871b10a61d341ff835706e25c8c43c429d83d6079c20d84d70a0907b6459864f055e07b41fe83db055907b60f681eb00aa262414e841907720f6c47642af855e0c344c988dd10e90c3616d82dd112d0abe0f381eb0836244c28283d7113a0abc16e8921137d0abe0f381eb08361414490897e855b0f8428283c10342193c0f481e71cfe134c423885106ae1d2c19a905b113a0c3418887b1055a0abc88e869d222d106643a8337817a135a14ec1d907ca0a7443a83c30ae60bb438d894910a618d43a694192d890a7616d82d510de0f0c2b986350e365b14429835727c507de32781730cf6171c2dc898103ee02d414e84d711f2271c33180d1066e0ff6327805523de07a473e8ea505661a7445243378022006443f898105ae253c2a7809b0ae6007c1ee8337021e0ff425689d687fb15e496581c10a5e) (q (ReplayFast.packedGroup 6 0x140438929114216dc4924087810e0d5c1f886e10a9a241a00cc0c50b9617040f486eb000a055c1e4801913562494453887102e60b3c4bf40198b82172c375800503d2006401181d102f60e14b73429985320316062828902e50a661cc88bb11f258fc4e64271a93e2732124c6e30009091e45d89ab06d61b84a4189cc84870f9443f83f107de24a417c8980847f1bac002423d85ce05ca042c5c10b96021211bc89b1fbd062e9db818b108d083e32a84d283e703f424e418ba37254ca08cc89b191903a61ba866c813b0ddc363916c810f16e400880190b96007c3678969115902164a686eb01031b84002407f8dbe001202dce35101a211a02cd49b1c5901460b1965880771b144454039840219fa01bc21d2d4d00d636f94dd0a36500a016c445254500ae02f80a50e7d001601590f7005a435422d8005005a00e40158478800b00dc87f8005216600d484f802b21ee180c028802d21aa1a6480088551fda404c14d930a806f00ac87b80052166180c028802d21aa175434a8627103a20dc8714005805643dc002860121c5001601590f70d320014028802d21aa00ac87b85d50c4e508440e927f0916400487f8fed21c6157c80993e526160a6c84f4005805643dc01690d5006e00ec01e8fed2076427c12c945126c2442487f80050ced014602c80511f0d0166015825321ed014601590f700b2014487f807f2166016c882822d005643dc75093610be2010ca398fed041e094486290e306221ce4a1482bd202501fe015823b21ed016e01590f704a608ec1288f8721664e5c8624051845a00ac87b8253047609447c390b3218a00169cb910521c600ac87b802d000a435201cd0e3005643dc01690d500723e1c2ea825306a643bc99f8601103a49fc79884e50a6500e601690d5005643dc2ea90e30072014440f933e80a300b486a8051216601bc02d936f2076489c93a910900de5c949a1405b80a242cc8718039005643dc300802d21aa096484f8e0f21fe097486287032212016c40f85f480b749044b78289263100e601590f700720166123909e80730144859806f008600e2028c02b21ee08ec871802b21ee00b486a85d50d6100ae01590b301d2016402d80511f0e00b486a85eb0086438c03f90ef08e6021481d8081081a027c31d910900d6184493a901326464412040c0511f0e01fc877941520d211cc02c805b00560204859408580a23e1c03f90ef282a41a4239805900b600ac8599439010343141a08237192901fe040903b287201fa040c0511f0e438c02c802b216600b486a919d0fa6489c890848b091a43fc9698fec80ff431402d945103e5016e0288f870056021c8594059a1c600b43aa4051805a4354028844b21c5014601590b304720164862802d21aa00ac859807f010a40ec04e909f04ca014402d823f0bb6020204ec05b0bc608cc11f408580b2431401590b3287203a2040d38921fd014601590b30472441403f8059218a00ac859805b00a2427ca1c903b0d1a4de203fc059218a43bc01590b321c601fc028909f0bd6099411c865d220a18449c4863b10ea43fa03fd0e300564d548594059805642cc04080590f2e1f5c03f4081805a117486a4059a1c6014484f81e7005642cc11e805b005a43540188801255241a415580810fb21d6402c8083207604440268131010a154cb724085822e404a040c02b013901fe8ce90e280a30144015c02d21aa00ac1308f8708ba00b486a802b04c23e1c018825f218a096c84f822d01021d4c920865112de50c487f828900fe4422040c081207600b486a802b04c23e1c018825f218a096c84f822d03d2156c35f901320d231f42748fec810300b486a802b04c23e1c12f90c504b6427c040845d055d0166225880e805750247c3802d21aa00ac81d845d0102016486282af213e02140399250810b50240408059218a3e1c12780850256285a040c1231f0d0166a048f8724aa41a402c802d21aa1174042802b207600ec0408753244e49d488481191fda3d9484f827121fe4e24882882f21c5046601690d52546559c84f4085a8123e1c015903b03220614862925520d100ae30a802b2c1a3e1a015c02d21aa01dc018845d005641a402c8085213e50e49289451218a01cc884818b17fe177c0408753244e109c245848d21fe26547f64085848a00ac83480590c2a021401690d508ba00c430a811901061d4c913827121fe1354886402ba1c601d4928909f24aa43141278131005a435422e803100ee07a402e829900563fb45ff8047010638243a94085a98e404a03fc803221900b60428f8700fe43dc0169353216500b6016807f21ee4ca487780851f0e11c4121879309ce140c8348035213e50e4862823727cd090e03f90f7010a3e1c043c26701d101fe016807f1c0a442203fc087010a3e1c237807e810b021412141f38e0a4422042c051005a07cc87b932921de013c8718e052212092486285e9086a110c92a906909ce09140c6805d26c60212124c5e1005e242c189824928ad07ce0f98243a896427a0f9d0e30d322972074c035213d021e39e802c80ff1c048774051806a42ca01cc22d013d00b601c909f0bee00b4944808721ee00b48778039213e01fc2068050813b4674859407f80fe43da028c701221100b68718f8700a242cc04390f7207600b422b86c080a3021c87b8051013a) (ReplayFast.packedGroup 6 0x382a2afc37507ca14242b983c3084a23341be83ff0f7a470493095db241e25cc35d89a30572104420990c8884f129c2578882872314bca784375884e0e441ba855e884f109c07e85b90b8314bc3da45b987220f942138e5102c616e450289b5084a38d43708509108e58ac43d45b98b0a53743fd84f48b6f15e41ed91af002207022d4c411082e15c40a388db2c15092637682488ab7105c209855a89df595ca6e44278722105c20984270a1214bc1f284ef140a156e36f94dd0b0a595a277c3910a121092213c42709de0e441f2855a8abf0f9449d971b06ca249a2adc391119a22dc29dc3652e3510b687595cf2bce1324265869f08ea055c216810689df0e441f2853b09de58fc01080bd13e913be1c8837506fa5c6c277453b86ea15dc2b784ef92124ea449d4427911a0e4429d842487230e442778427111a150c29dc52710c913be29d8e5509dd14ee21383751276150c29388a2884f0dd4277839108221054213886b11ca15e4a6d921d123a02d449a857324c2196c42787db0925109e277839104860fd47328866876f15dc2088417084d0e46277839103420f3c1db853b0aa61694965872b0a8e152427485850ab612bc4fc92fd2b4a48b427c455b8a86149c46f45538a12150a213c6c5084e3b5a2a1c5770822105ca4e86c5251914ee1db83f5035e04444fa80bd095e283439596a12d1d0ede2bb83750822105c49d949d0d8a21343f684d90a12169449a872b095e250a1c8c3b7072a14fc1c8853b108e46e42a18243061e23da1dbc3750aa623942bc88cb127a0edc49d45538826090c48486c50aa610642c2890d0a5e232c8c485a70a8e4b8497e45538a4e227a2a6c72b2d41150e1ba88e50af2232ca6e893c8a770dd429d949f127514ee121949f12110ede2c2856f0a1e0eda277c53b13aa16141ba892b082e105427788fb034215dc3d28847293a273a277c6df0b0a105c20993a90a1248b42778983243e216cb0d453b86ea24ac29793a911f6273cb1f88bc89eb105c20986df09e914d61be88d289c3068c20b84150a861e1c0e644d5868e11fe07081cf295e1e1436c885d2ce20ed63e495a486eb162426a83b525aa0dd429d81a309c224221bac1a3082e105429a83752b761e0439989cf07860f8c1be8d1686eb14d409f853b291e068cadd878108fe0dd229ac3b50a6914ee1da81a3082e10542bb87a50eba1dcc3c0905b2b7614d6209818921b113c62bc85a089bf0df4b8d44d589aa0ed40d184df09e216943958589139e105c20a856f0a1e1e944ea8847119652742bc88fa89c3104420b84150ade1b1427044f18b1a16241da81a3082e10542d085630af21e9427888470a6a0f3c44f453589d24edc50644f193ea240c1e784e889bf0ed426f85a489d3105c20a856f0f4a597a273c3c30346105c20a87a50f76211c6eb87052bb5137e26a84df076a49b42b185490a8e0fec39784e72b4a4bf434f867d08ea11ec02284370b6a1baa273c1a3082e10545028e350b121e6a26fc3b524da158c1f183c30346105c20a85870f4a1eec42395db0e0a0ffa26ac3b5092f104c86c447f8ae6240a238c6551cfd10fe0d184288867068c50284298b121062213d4930eed109620884170d8a15bc9468e3487fb0f0c1f18ee6876b142429783b507fa234220cc56f076d0ff62c3841708261b7c21284ee876b14bc1fe87eb083214242c383b5084b487c42d8e2c883314242088417140a1b142b784d887fb14bc28487f707fa14e41da856f1409103636a90d687fb14bc2c487f70a12068c1da8a05076f104420b84150d8a524c3d943b5882e104c0b684f08757137c29d84e287472eec5f18e8b17a50e668de91b90da10dd620a84170eb90d4e29094b50bfe214429e87e7092d0d061ed80d123d90c561b2836b06be2cba189d0b7217a112485c423787864fc4aed4119823208da0acc0470ef60562188c569295253ea17cc30b0d8e19a486142e387ca0f0c787856907fe1bfc382949b06450b06aa38ef4855f08e4122911a8553396c6a8429987b6070a145d02b050f0a1c1458ad5029e2d5a145c14502922f7a143cbb91662051c6a74011802231f2138c011122d091e0088e2284870044721423d802214d2110c0111c7907ce0088e108027004400941f1802208820f5c011083107a6008864c83cf00441fe41d18022199a0b9c0110bf1055e00885cc820f00442a940d5802210fa062c0110851021e00883b6810b00441da403b80220eaa013c011050d008e0088314803f00440134019a7323322008c0c5002205cc17082e3059a21fc4c083cd05f224a445a8ef910b247041384011810a0a6400c801f002203140f581e708360be406a81d102e6008c16789850a523c3a011c5970e6205cc1e685690b82172c0f386eb135653ec3708859226e47041454011803e006406281e902e60a240f8801110fe0b445838980802303140b98289002207ac011823d2e82090c1fb8581020e19bc3938859238200ec1d1401f80320a64062801f13ae021c11e8890810f07ac0f3841b05f2021a00fc019010a0a6400f80c503d6079c20d85790b1e055c2d141d183d2079c31a957482af05cc17c80d503e61a7cb62835702ae0b3c1e188b1131a59744bf4157879a091a00fc2990af205cc14480110046007c06c8818810f18e44eb4019818a17042e580190dd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b443014619882e14c435886bf0e560fd4b508ba705a2186235fcb8113be2f2a358cbf3082e12bc5f246778ca22f5cb1f8d9e8ca314c4328867729761ac420b86bf13be067a35fc9df095e35fa358c41718da12bc630468d99d20f34a4f8d9e8cef194462789df1ad9199ea27873d2255194629882430ca233a41e682430cce367ca4186e11ad9199e121836b1ad91946121857907b607046cc813f1ada15cc9d485090dc2367c1b586c52a2e06ecb12883a8c9b15dc99946398906567230cd22d176117e60a490528a6317e45b684171b8214c429386c5033219a48764603ac7e370a2fcc417095a15a489185f88c0314ac2fcd5591afd17de1b194328beb048472045cd87aa24c22d4cb192246555a2b8d1fd101515b6aac8c428acb51b4af78d128abf1b84621434b8d8e1b141a5455b829238c22a9c7bd133d1546a4f922307d913de3dd8809108e0ffc27b870518e50d261f881a3237a46e41a487b08a870f0c18791b12621052eadd814b1de90f2e2bb8773108e0f2c73f450d8e5613aa26dc27d087f3b3ca6b4417954610563768080868b15d41f888f3068a45f20a5c3750d8e017cb3691e92b0a2144097814b0e9605d471493bf0ed110461e095e2872b1424286437588220e541ba8417082a557c42c94fb116d10461ba8581072a15ac20b8415034214ac9434375872a0dd420889d911b2282429385a888230dd45048375072a104420b857111b2051c21f88930332269cb5787770fda136a21fc39506ea23640a385710822105c21f87e909b7149c26d443f86ea10fc72a894088271bdc38c439588260dd446c841306ea0e542938a08887f068c21f44ef87ea164c277886883bb164c04281dc8a33246449b450d8aa24e4a27ac58307c6394a273c359046d104e1ca852b0825138642c83b58e4a1c9c36c866f0769104e1ca851f11990e562098394884f0f6ca6244198b2603d40eb84e118e9104e2b48581082e104c20a8e87250d0e56213839508310a7614e87af09cd10661ba8a0f08320dd446c836b137510661ba84f5128216240d183750832282227ac3750b2613d409f850d13b20fd446c925d1412058c2fa9611033514361f284f5027e0dd41e183ff0f7a1fac2fa8a0889eb0dd427a89d9141226ec1e1856f0c065aac4d387bd07b206648e081bd11261c6c06889fd0cb625da27ac411082621a4a2f80a903e2012c86443ab877a1b241d583fe89df004492e44e1818e021224bc37705f1124eb1c81068867132c0bb81532791109e1ba8911084e0dd4488955911ed109e2b28908872b0e541ba85690ae627f20eac1d501eb03d4077801e884b1b7c28c43b7a7e65a821bac4930ade109424983b706ea109c4f585230bee10cc24b44278926143c1cac427072a156a212c493076e10941ba84170826270c4ea850d0b0a26b41f586e709dd124e1db8a0509260dd44f3893b07e2157a249c4930a8613841db90550486058c48684f5243e216c916961b11dd150e21289ce8a330ddc38544e790b63be2270c3b70b0a162424bc90d048624f2249c425139e0dd424984970b0a068420b84150aee109c3ae851910b2138224bc493034241540b18577092d1386716892e892f105c20a85850ff213d2249c3b71409109e20b8413082a161436f9376876f17e42138e55076d10a63628716884f109c24b85090a86109c2148575119a24ec2c483f109c205ac4d9443f882e10542e643b7884e10a42ba81a1076e125c2848411082e10544468865087e051c43584db0b9a1fa221fc497076e22342138865028e06bc2fc84110826415427d817710fa1b848bd92b720a110a64fa84270aa6125a213c427120617e421384970a12090c49a843f13e9109e1db85f90b160dd42148867084e15e430044298bf2125c284858b06ea10a42bc8f6b2796536c2d180b5027e1cac24989e7094e2832249c411082e10542b684db0fde1fb43ed884d09261954930897a885317e41db84970a12109448484e71caa10a447246019cd222622fac411082e15bc26d43b782220dd41db85f513c6109c4f745f5895212d44ff43b786ea125c2fa85f90a12180446083b7297623fa300c375092e17d42fc85090952231c1db94bb120517d62fa89f48bf310941ba89c30bf2220425489c88bf3109424b89cf0ade142420b84110d8a13643f6884d0fe61df445e89c924b2259ca6d88fb028e0f3c38e81b689d313ec0024497892e162c2d0842506ea270c2bc861911f5125e24b857925f5125e24b83750c0217e42538e5511fe06844f3892f079e16242744601892e0dd42138601095254ec4f74601892e0dd4213953b1131125e24b83750c02278a2fcc3750b4a1cac50689150bf2150a30cc9cf0bef148c2a144e78342068c43388fb1caa2392212c5f709ce10921d5c7b9075510964fa85230849180629189f48bef0dd427389e28bbb02149e0455f8a32156a273c3750bee1774273855f0c0212a444680fd0f6909c61ed91af0196070406982708c07104420b94b50d9a4a32300c4250bef180c1ba860089cf17dc273860386ea279c29688cc8c03148c29388c089cf0dd42738523125d139e2b6858909cd17e629189ee8bef157c212893b0bee4b5448445f78b12068c20b84150aea0f043d28773108e57b48be45f58952279a2eec42513cd17362c487a48b971bb400245b980f6) (ReplayFast.packedGroup 6 0x16c49f048298356488240fd477054520760fe958723c520560c99046900701e4b1647938f26309a3a3cd4d0e8e36aa3edd6e1001a05723d0c2a50be20a7a2aec55d2b491e5600f817501651e4e60e835315c917ce17f81452b11175e39c9234853305dc18441ed83da175c14c45bb8b76496a2ebc56903da12b46cb841d1ad10a66556851f03da0a64ba995591535103623a804508f50c5e14490a1053e0c5c2064571878228d20f6c5710a120a640f697530f2907d61858289045a07f485081f512de175c86b846d21f115c60f6879289eb00fc96642b9885e17cc15c41ed8f4207b41eb84f50ae215ac2c083e51d9247f428484e08f4313d43d083c105b612b49888d108f4b0214a9b47a189ea15ac3de8775024245f2381c51f16bd13d614c87a10ad213d440591c1101246f40f687030f4a09f4340849d1c2e193cb4e47a58f4a55643ed470385321c0a3edcb771c3e2eb23d2c51f16fe387c5d747a1853213d440591c1245a0b6c71a8bae8e0712dc2568be889eb0a6425693f517c5139e31886a483f70e1418a90c683db19a4ba8910b25565d44334829909ce442c3e5828909ea110c87284ad03da147c87887db02b61f4c0fd903c83db15a462f81ed0e05139e2b484e70f4a1ef440585810f421662273d7510cd22054401959109cd20563e5910a89eb12cc27a88148e0712b46aa45f582b60ebc81e44e78512139a27ac5f509ea5b343818c3289eb2ee427a8b7a8beb2f7c2fa8c56902b364c5e896cd1a851ff6a2584370cc24e7c15196130ff910b62c8842d010a040c15d480f82b640c4259828688af115c407844913d9203e86d84631ef5115e86490cd08ae3de2406d2430545201e1cd93f28fb7139421c843b0c16019c3ed41fba44e490493a81fb21ae512c850452195ee148463548038b2e20061c283152ba50c4e508804506251ff6056849a875f0ebc5208a27028a2a523fcc5e9086d1e968e087a52556576a3fbd0f5213a43849798f848fe74aac86147efadfe28823f4c37d2df91f9e15282a3009a0d0a3f2c07124691f3e1ed81c086e30b6c1798b2a862b1f3c18a83708fb7001427d906a86e30df41b88b2c8f9f0c5459d83771a6d1f2e36386c51a8d1f261b58c928f73254c1ac8a1c8f67295ca5a8a4c8f4b2ab4a5a8a8e8f43147c1718aac85330a642b4879b8f0e1e562c0859910261d34aac82e315351e4e2cb873121e21e1e28f852b144d1dc629b955d09fe47ec076476b8d8a13722ddc3ef0b751d5e06587568ed3132c283475da2ca42040c68fb086a705241a9475781a60212365c5490165146613e86ca89cf146425b84e68a33083428c474389921ae2365c3db2be913d6a5a8847237a13d20f6c3e50b020ef41b881ed1a2e14240b186ca8ceb0ef490b4175819605d214cc6750eae15a41f882992e0a5d5c92d8743225d0a661ed85090eba151c14c81c1068e004436547638b220fc4361875d2eae0144897475d8a121d723abc6750ad21d5a3aec59121d64bfc27e475787e25c1cbab925b225e25ac3a1c6d90cde058c07095508d97140c36c94af01c2579a361c3db0a8e132c14c81c101a6057233ac6750d865c7c78746c3895a312a33ac6750d8618e41c285810b2e0f0c39894010aa22cd2361c59706161cc467f46758c72165c39883850cd21d0a28cc4ad1665139e1de83e50b0215a43ab84ad13e235f46938b5f06b2139c28c967b0d961b0c33a4757877a0f942c084ad0eba1d5c59f475d86de14840f64759874e256c1a1475786b21b3411b4755a9f630ba3a9c29f0546179483d4493892621a23a8c35d10c518e6219963902e6041c0bc8085068618e2249c43309251d0e3a184ad1ad11d0e3a184ad1a891d0e36396da8e7f0fcc6f94739802e002c0ae473380821d8a108d1232cce2db201ec03d0bc6084238ec6c90e1d0eae1b7852702920eaa0bac0d3003d00260ba876b0011156e293855a8e2f592c4cf470b8dc23632383c2ff06be53b2381c3f11f6a048471447018dc2326235fc5890a8519d633a86730d7e4d2a328c72d245516be32885ae8def1dd48db46e38dc23372368c3f51be51b3e3708f2a8b8f1b846bf425f8d02097c3544231814208c2298c531082b10545a1456583fa46ca298c5310aca0f942e383c31bce0df4b8d8d8480370f8c00d4565a45a1592138c57904e11afe41486be86eb1cbc664402b86ea00aa0a8c37502a11b061ba89ca80130dd400446bf86ea1f922d7c3750b5d19de1ba88148ca30dd43a145658aca14c230cd5cd0c071dd43de85348b8f0df4b8d8c668acb159437680811a25159616d84168a63180c2b28b4f0a622d842e3850d15b648b4579834d2ad62c622e3c56516de171c20b46038aca2d3c2988619082e2c9c3018adb16c2194457983f50a9a0b4458c4651ac76388230cc565082e14c45a78b2716de180c56d8b67293a211c8dc95191685180e2e394bb16dd171e2578b608acb194433b86190a62180c39585650b8e59b4a928d568b8f180c29886190aca105c710877d10a61cac34094cf0d4d097e2e392d90b7e097cb5845658aca34a435f8c6113be35fa35fc72b082e0fd4b5082d119ed159639584171c421dcc8de86bf0aca38843b991b9017a30a41f784d70c9e1a9c2af95f88d7f105c05e872b07ea5a84358c0db0e563fba301c6190c0658fc6dc4603882e)) (q (ReplayFast.packedGroup 6 0x31c07a808503ad07562c984330af6075404280f506a517b63378355250115ee1ec8155037915768e9840c89671b8459d44a585a22c82249c365163d0d4e8e183a70d9631d20f6d2370cfa1272058c1ed0162532c0f684bd01620c44ac8855c8623015444083a0846b4dfc8754117a38215ea058c11703da1e1c05896a107ea0f742b4925b046a5d5a17dd535096502c608b85690f0e02c42c08599101246e4188865d17f608d633786d90d0902c611a82fb03da129408b83d30352164c1fa886924ba256c202953502ee124cba783530d422404a0d8759040e02c4b1182a286a721e44fb42b5808617f211ac1170f0e15a42c092ab0b3208d4404880b237247042f6865d0e3e1ecc4b582b514362a2c1a98a808d0b164497a95a5093a01c49c345ed83da0bec1e9876885f707b425283d305f60e040fe91b5074e082415097250d42594a17dc117094a07b43c385690bda16042cc8809237208b434383fb0512165c334865d255643b411a82fb0a6e1b743d184430c6a208487a93750e8a434ca25909c8cbb496ca9893448c7745848cb45ed83da0fd42528687022e0f4c2cb85ed0a6e18d431d91b5080a19a412e825725561fda31dc1ed07ea21a44328095101d17b60f683f5022e17b22fec0411c6656ba2f6c787236a19a495590ec894b045c3c385692ab212942558a9e8af7533c37b44b3a8f612ca264c67127491296aac8aa68623292c54189df14350bd69218f170541045e0f683112996045a149c253047245120bdceb504fa095c10e92450cfe05d414980c4822f0c440f683d308160fd408b96a52c52592208bc1ed06220f4c20583f505120fec051817b220e045c80a822d074e0bd4252844311164394b099383053e095c85a42f5acca589cb244117845a0ad408b8f8904d2097487c90b50d1e17f417a875a8937181c22093210cb910b637585028503190c308881082f7223418881ed07a605ec140806b01324c5c006432f8bda0cf2140c31103da028c0f68311111a12543af817b0502164433783d30b2e0e1c216867d08160e9c1fa856909364e2431782a102ae56f419784c908ee55ec2848844893711e43558661018a10dc38884c9001a15846df857a885b126c284856910e90a0618881ed01460c44446875f02f6165c25282810cfa03142c884950e2213242b08563106d0a061c3867d0d5618ec98485b5105a17aca5391fb002255720bdc88d0b220c440f6828100d61a1404a842d0cfa18d435580c509922244b70817b1062141c284886a91230fd4432442d814616ac03583d32c5e36fc2164685911a0a040f683d306224c5cb13428183da0c44051888d03da0f4ca338891101e184413282810c6a1a12407c80f08f122460f683d30622224413288930d36239a449c8910c224b9c31b4891911a0c44a33826f094a1aac14d972a880f24041e9941b080d0a06140958a911b0c44b52488b896e12b40cf8b6513be3192443c071026d220e96c893f0ba10c46188922d03da165c3af855d0e591d7e02a875f1103193c94d455d8b220fcc13e83d30d02569496c85bf0aba155c08583b9026e220435a8506910304dc41a850690ff1b1461a487d84724172156c2ad053d21e6b71927c905b1794b5a44f5875a04f41a1449b88f611dc2f4928486230c440f683d309ea54d425e882d00d612845ca96e305461a8493e849b095a218e656963f171d20b60f684bd062213d4a9a83d30b2e235cb958769001a5b84b09882d13ee1a7c2d3815d279513d62c8831103da4e6424e92b310d219bc93385d109ea4f2c2e995e70a0e14242b488458db212b492d8bfb07e23092416c4ad19160f242c0855119591dc6a2590e88ed30fd41c384048e8f16d490244b3abd2077224dc4ad16050c4625981ed07a60c4420283f5074e164425e863509365b8441687470441126e0f6859107a610141fa92670ba24e6424d84f5011e120c0e0817503d648d42b48769108a21aa259c1ed07a60c4420283f50b221dc425e84b300d658bc3a3c69d25e912ce0f683d3062210141fa877110f212f42cb88d72e564b7403988632b9e12b425985090e8d1dc643c85970a6e164487584c90ee121ee0ff961690f307b41e98311080a0fd4b7281ed07a60c4420283f52d0a174243ac4b7095a55646c146eb89921baa435c5690db212b4aac8bfb1a21219e15287a10cc5218e139826b0bd64f1a3fec0691b5d1e4e3708d3a8ec709bca239236862307b42cb83110a6e12f431a840107a61d8c3c9886510c6023c13187fc90c714dc31a972b1c6e4b74039880fa89609ba3c9c537012a5cac0258e368ec707b42cb83110a6e16441c083d30a1221a493385d12732023c04a84f50ad207040ba92df0ed21b643b18bfb0f251ff696e92ad053d13d62c8849b09065b22216c26309ea0a8a188c1ed097a10b4200859103da0e04188863510c611ec23a80950ff90c46407852b09662cc41888b3c8ef74c1c06b877a90cb164492e8177020d218e1e9859310d249740bb886310d25cac05481f1009611da431c09504c61d6404280a9053d10b60f683810d8612f44318635070243ac23d8095085a4b7c41893992795218e2b48836908b1d8cb8f4837895a12cc5aa95591ae520c6b7290ea905f5b04152477b8ef605ea40acb6b16725b3456f4195832a3ec440a9164905b01cc03582729057) (q (ReplayFast.packedGroup 6 0x2c62cb81f1072a0fb401280b10b9a2b5a058c3ed03e224b42b5802501622bba1f6c1f1245a07c41ca83f30b2e194401283ed004a277c5e3856b01610fb65be856b09910e5601281f103ea0e54ab18aee872b07d42c0880f1012160401283ec829747a442391bd029507d60f8922d0b0200942b4852b099207d42cc40b187e20e52012c1f1245a009405885210b0517ce04b812c8a4302c401281f1034a14822c1c4ad142914862558af688134e9c1e9827d055a1e8490c881f070e198c12b86430b7d0d1e046812a84971b1458b41fbad3a2d4a058c0b1004a17cc2c181fb101e20220fdc5830ace07c42cc850901fe0d1a058c02503f602c41f8824b095a2862180c381081103ae32d8c1a804b009407581f51016470401280b1095a48c217bca39017e2e72075c5810ace16642568786804b03ac2b3802481d70c0417b80eb0ace12ac0cf85212ab1106e13e841a86030c0417b80eb03e2204c3a6880923720f9449b875501fe164434095112742553424181ea86030c0417b81fb0956314a2d6c82902b9131e1be967681e303c407b801e862f160c40491bd24ca202c8e086ca85ef160c2b3887703eb014440441b18eea2de460386ea81d707ec18080eb036216b432e41b18362160417b41b190161dd4b9e837d098d03ae18081fb03e206c42cb873510025c7c878853701d60e247e890c681d7044415581f50f121d8407580ff20290bde2b38652836309f42cb81110ace0aac39a88010cba0bdc1c481b1218d0bde1eb830b051208b40fe82a1062e1e343d184ab05ed06c640491bd1dea551c0d8465d8b06159c43b4653895614842cc45ad90161dd429589df0cba0df42d641b19012202c8de95930eea56ec0c381b106fa2f0a2d6c5830ace425c2cc880b10261dd43a6865d11a659dc1df8b9c898f14ac2c085670b32202c40987750e9a5cf41f283ff13160efc5b944bd9bea0dcc336430183f607c41f987b3097a48aa0fdc1a503e105ee13e827b03f60fcc6f9922b07aa0d040bd869d0b7d09ee06882ac834b03fc9ea41418a56159c2d69097101647049308b9c817359b4b1f83cf2ad6068429585670b0616b484b880910161dd48e08e290366472c73f80b90912050435e8653250e131c0d2827b06020fc43d847b383e2165c3d9872d299652441e885b32202195432d8cd52cda2eaa3d9c1f10ef21e761f980ff0d02556c094812b007e03723bcc3f304fa5512381cb03236a2cca28fce5515c913861fa859324ba05dc4ad964107aa075407a81f30ed20244096441d9caa2bda148c3cd0cb63c7c06187730ef232c43d8879d05210c36048826e83f70f54068841b29aa517a0f8c56903e207ec058830d0e06107458a430d83e207ec186852b083b0f342c095590aa235f2186c0b10a56556466d41fb83e207ec1868b2283f707ec0f8841c88ff2d7ca5a8b32883b15a423f8b3f083a2d7a23fc5691caa11fc264c52b2ab230fa23fc56907de2042186c5690a56556468841f1899207c4256847f061a286a264c47f03f607c472a856709c20fc4125447f83e20fbc125439588fe1eca125c581079a498432d88470992092a0f8c4ad0ace07c40588a19016214ac7c741f183f607c472a8567072a13864189559183d0e5672a856707e20e544f488210a3e1382410c3f110222b320f8c1f103f5147e90d85490a3d11fe2c0847e83e307c42b383ef09c3395442095590f6630320f8c56707de138490d80d10a92517c094812d0082147c07781f08a3f160423f925b0cde5692270c8211caa14241f785810a56147c42284e1158d21164228ad889c327a427048458ace27a41ca48218b02159c2cc880b13d239542b385810b3220248dc94fb10422dda420c52b0a3e2c5a41bc6612885170e9308b1c88ff1424b8f834707e211fa028d1b9237a16442e195bb1df2155c02848318a562b923cac3ef15c914a629585292a4d17ce25584ad1459126e02e849a86870d0c3ca421980ce0862273c66109cd0f1e1e385f284bf1cac12f47f787ae53f2124c4e504911d7e0588530894301ac250442b8bbe10aa1d0c1110ebd0ab69d3827d07e60e841e982ac8eb70f0442045ed87c6345a10cc60f043116ee1f083e3185907ee0fd83e50b020f0c78784f7099314248dc83b4872b160c42c878110163be4a9895bb1dea166436c866f02c603841ca44198b2603f4728939918ea05dc066841883f715a40fd87f709921604b8385991012202c8dc91c1101e16042cb8731184231341f786c50bda1c9a264c75b0956346c625852b099107ee2dd85970e6207ec0588581105a20c467283cd0aa2365a418c4ad14ea0c361e6865b061920b65a584ad144116ee41685bb0f372f4cb1f8d968b7720b42b485bb0b025c1c2cc88090f36203e1f8880e8f372de4b1f8c4c8b7712b42b485bb01fa1e6a2ddd7070ad2127433785ba905b2d2c56989e910b253ec59d482187de1eca408c52b0f65203e2c891bd2372073c0e680e102c61274959866f2c2a141a3fbcb2115d60fbcb8387b392d6496c0708d408eb7314c4ef8d708e8b1954b4e43ed87da2d7a38fc12f00551bde1b2971b15e11b2e94086c51ad5045e1eb83970d96045a375cb79266630c2365c1fd07111a16a7d865d99ae2f0a0fdc1d503f517f60a38d46813f04a409680f9013d0d4e01d812883ab164c21981d5019a) (ReplayFast.packedGroup 6 0x1df442984b68623090420e8311048612bc50a431184820c4428b84af142611c442391b92a32287a290d1010b56441a28bca1b25a22b3220ec311048212bc20e4489861e2c7a20ec6550ae6286ca99885923821c543628a2688134b4415643118ae60904188841d274e0d5c204848904e2523c09f85170a3f2b9c36394e715d1145e9d3827d07e60f4ca02934f0b8a2b82244d22d158d102632a84d7016a102220ec241062209f41f986550ae63b3c42396cf0e2a1224a4786c505832cd41f98df304fa0f4ca02934f0b8a2c12120d4db04822d9456b841d16460b04264ce5515dd0b06a99885910ba1dd43c282c11c511076a6d8ad729120d3457742418482107427b91b9099113dea758b468993536c56f8847096f52745b54241a9b6090425b84c909a3395456344c988e2211c8dc851f1caa546457444b7848219542b994db022216241568acd267621648e087150d8a2b62156c5890caa0f3c23884d72de6211c42880c1115e46f43a595bb1dea1c7c82d42418caa0154a6d83d307e609f4a4493a706ae122456383cf08e2135c42680b50f524864156829f04822b9a244c27d07e6195402a83d31ffe3b3c1a688472d9e2b3ca388ad1106a0202120c1ef04821b1c9004413927e4b62197c81f075a0cba1b8c12f02a100ae1b8841300562d2c2578a2087db12cc77c402b88260dc4015848905e60ba450f8a2b14320b741f68a1b04e22852209c3710056104c5a88b4b29b619542d984aa88270dc4015841316c6536c58a85b30cae12ae397910088270f0c9db82e9108e0b748dc8413096e24b425544b785d212dca6d8b0f07da2b8a25bcaf507da2d12209cb2929b62c2a1b8c02b16ca2d4c5b8819f082628b41738b1d096e2bdc1388370896f1afc5a94413833e0f0ca6d8b1d0b8656e457b82cf29122caa1a2d5bb0e3e3bd2015c02b068a2d8c5b28b4b082612261798a248827522416e8b22868b0d1424484130caa15cc1f282f30e8a0ba45098a1f10a6286416e82ef09ae134c3a68a1b142e02d490a87b889132d4c5168adf168e0f9416d82e7017a33845958b1d09ae2c241ac827d0c9e159459c4345868a00ac24484b68957132476984ab168913265b69489164d12de56e8ad329120b74566448989122cec5a282dd0957522458f448988e2211c8dc848916a25224a8c8b20891311c44db8852868b00ac5b881fb81fa4e641ba402b872a07ec0158345168e287c9688ad0868b0d141f6841394424b44569434596a628b456f80bd068900ae0fd802b082507ee57b8aeb158e19541f2956b09ae134c57182dd05de02d49758ae5242a2b82015c02b168e2b4459d865508e255ac26b8bf7161e0bbc05a8b1f242a2bf2015c1110b1207ec32a83ed11722b4c23883cf09ae211cb7980c1237a56ec77a8171005507ee2c4857303462d4c56f83c32ad60d14adc8719163a02d40fd864f0912574458488d314161eec2688b6a8827104c5688b2d2d9a2d02209c81507da2d3459796cd15a50fb62b983c32b721d121cacb4b167e1afc577434786822eec0a48be2868305140a38d54811315a40444141953e02ec66d4089828200940448600803b011c00e431782de05b461d421182de1b9c8eb420d87b603442bd81bd2436054c2a280f50171075e0b7816d149d06c61d6839f06710226106808881f701fc2984089811203ec0a0c02500fd03ee0128530811303ec04480250b020504255819f1b4e3b4c373816f10b6487c8eb8da2828303ec0448e55004a12ac2b3819f07d6050428b86e72ead05062b38c6d1086425a07dc14101f6022472a85170afe159c2cc880923723b4c6b885c9245a34320a0c089004a06c472a80fb804a160404481410ace0e5428b85991012202c8dc91c11da603ea0d8c4ab1b4d050629585670ada159c84b84ab1b1903ee2098471188d02e60eb8737024d02260a0922d0ace009405c814101121604295859901f606c42b3852b0b32202c8e0839524c2303a0d8c80923720d043278317287d03ee2b384b6811306c407d80891c9a15149e5921d026207cc036812a836305ec2b385810362145c2cc8809101646e48e085671da60e549308c0c83631604108880b238205ec0d841418b2e00940a0852b0e6237620a0c0251caa0502077c3f501a2486ca2f85452c8249740778013008204b20a0c14100ff1bb403f41418ace0502108c5670b2e08442cc432381f20d1a0d8c6ed000a498437141418b02165c108859910121bb400286cf0732157a05cc3230ace009405c81410b0214ac5eb83ed0b320fdc07d8809101646e48e087f10cde48bca3a41419caa16042b387790282145c1ca85991c922dca0a0c141170102e61918025017206c42b385810a5616644058775101246e407d83f7096e1a14b61922e8363395405cc3230ace00942c080b90a56166440587750a56159c25b839503625cf225bd5591ad902e605c8e2710161dd478f88092372159c1ca8ed30ef2303205cc0250b020aac2b387790a56166440587751e3e02e460b4413872a3b4c5bb43ed97ae2de41cac3f11cad0c8e2b38025064616042958599101246e4aac8bad2c362f2a191c5810ace14ac2cc89e9101507d636f8bfa804b00940fa856901622d2c171c3c307ca160478782e309ee1ef48dc91c108260c8a0f8c3e30bed02c61f68025072a2d9405884b71449)))) (q (q (ReplayFast.packedGroup 6 0x21c2076cecf05921eec42380e107fa52ba01bc58907861a0413e84e7006e0c54ba388710f761ef410f91b91d9e47040f39505074a0af4aed86d901da107201bc681006e162413e856523c6193c05a969d09ae214c0b8874d1c3605d4ba381d106ae1fda055c059022602ac5918117144a0b6c5a54117a9b62b5c5a583e123e62ccc59f81170aa50396462800916bd02ae02c8113015603945108b2107de05345108573050612a45a4428395a615e41ed81c1119604fc5a687210a610536710877d10a652745a640e5850603945758aff1642144ca148b3b07125822072cb2129b62b4c45c8b4d00130f3ca81949f029a211c8de91b91dea039400442838ae62c841ca8aeb07de536c569828310b253745a780fd0a2639440948091019202121cad4db15a615cc141885907d90a0e8e08397241e07f459740ab80b2044c14183e5072a02ac16d843e872b0f9425280ab0ae60b6c1e183e5142a134450991f3143a07f41cb87bd072913462bc83db0382287c09f8249137a14c431c8a1c894b16242528543163d129616d8bf71c6a289a21fc2d5142d02ae055971b16490a0e02c82830225107635d86b885070a0ca6d841d06220f94269848f11e5107656682d515910a0e1e1857307ca0a0c20e80b5025e135c479877d0c9e0d5c42987190d76256418a441d87ca0a0c21f8315083a23ca21fd5d1068a193c1ab84d2883b0c5424784d2868b07f48f1881d12a238ca141c3e529b62b441b2971b15b105c62a18ad08013586c004411380b200ac0898283162a05c451282e716950a0e1a28b1102e255ac9308ad3108e15e48dc841d073e0a0ca60441da4660fb45754345883a0d149168ae2883b0efc0b882e724c2214c3a68395a622287a0b8c17129120e52204c543167d05c60b88b1129122bac2c49261108e46e41878b3a82e305c4a448ae3068b16242a18b0e82e352240b8956b158e12dc5684171877e52242bc83e524c2211c42982e1237a46e43a683ff02e2054418a417181ee4cd40958ae100de1c320a8c3d9275a054c0f981c28227044c0a88b2116160b9c50d415182a22c442528a2082a30b3c16d8a188227044c5a58b15059e2c8a089c05902a215cc0898b2116160f0c32d871b10a61d349888b1e822705c458883e102262c3a0b8c2cf07de4984ab5884715a646e49d494dd169e394425984e882a305445908b0b15ca12dc58f415182a22c445718bf71c6a2c5a0a8c2cf15d649841cc884682270d94b8d8b1680b300ac1a280592b2200ac20e834500b22d8c2b987791456066459b827d07e610fc57a4059883a0d145b18b2900b239545158199166e0fd42b983ef241e211c426885123721ea43a5859529ba38845b68add24ba2d143ab811280b32d8c2b98b2915ea01645158199166e039e3bf946c80b32ca45b1834500b22bd45a288d529d61b8442c885d295e1dd48e0878501c2039cadd817119662b74a4e815080b32bd436383c90ae601649078b6d00a301444234345883a2d8c58d840909a22cdc0cc8a2b168a13dc57a892d068913de1e683f309d759f493044d1883a10249168af516360f141f994e51689102620e84d115ea102459b81991caa28aa204c4d115ea2c6c20e8b6316521b1c92c884710a246e43a582d11e3e28ac56e84e10811134658d8b632bb22d1225bc3bf290d08360ea820c88ff5accb69441d96c600ac23f84b72b222d4457a83e3083912de5a88b1b077e4984429874d26222d12249c85f2a0911fe5a88b2907c210765a895712e362da2204d61b16d90d161248b6c825f15d48be4009ab763bd477c812f01ce1b84004433581fa04a218ec52f08ed0c461bd836515f90ab637087168497120422f8e5884832b4c5a6814f165d03a60748df48157124c590402b805602ac396411385fe0f241e981bd027e2da436694e7063a0d5c0f788491be5030633490fc805702ac5b18b710caa5a0c0558b6316e2195401580c109d62ca43388520818302ac089802b2d462bd45b18b7115ba0d3415640ab805609040558b65162a03041758a2481832d941698b2307e6030442382e5066a1c0a060d1b916ca52242048aee815700ac12080ab163a170cab5884715be46e412184f715ed02ae12085b30182092c2bc8f6b07aa090ca6080ab068a0c4416984af14350d16188834505d628521a2d261108e0fcc7674311895e2862125c655062103060608243068a092c930884723720b4c57294eb163d092e32a857315c62c2ca9988592382092c38a43458182523c09f824307aa19542b983f3257e0d5c1a2926105ca211c8dc840915c246d428f44098d2254c21a2c3d5257e090c7b58ae3068a2be431190f3299a42641178245215a3e04348939721f50d161f991b5161e1a8c58640c181822b2c1e69261108e46e41a28acd2a6613421a2c3f329122b1cb378ad081831954238956b09ae03044238851237a1d2c82d8345081239545714345915604441559489068a2b8a188c0db1fce0b0616080bf017a2b2a160ca1301862862120c24105822d94512831105be2c8a188c311245a2bba188ca2516ca57fc59183f304fa0d347678ad7108e523c70d88830216074423f42c184820c445168573083a090c57b82c11656038ca5786e1168d0b061218af7291e069c1f9827d1d9e4e9c423920f16720b041988955269d10765168adf1c42) (ReplayFast.packedGroup 6 0xf60908fe51fbe3f6c7f0803d1fb11a3e7c4818520791a2e397948f0e591a1605481252d9119ee1f287668cdb09f4b6c91ec8cbf1b84310958c8cbb5c0c1b38a9a8ca7194c5c380bf171d194e05d80bd18ed05060888140823b0094a8a86690239194696491e28c9715e49d646438d8e21fa31dc6430c7645848b386ff2349190e35d87ff22c2466438291688c5b43b431690f4823b3e1408e8fea8c5b1bec00244c3804a19a4261462382463e12300c0252ce517fe350882e8bfb009454b8aa50aa62b022fbc0252929173601286692a2a1cc488542c1949a0b0454a45c98d02042c24e45c58e5e547a2e1c4e50b9516ae02d8c6a879700941e5449387ca124a0ccc025033116a60128ac08b3300946d04597804a357a2cac35f1a09150e32b85428b23131428785fe8b07143c0fb458189b2122c38a457f884a20e441d91b90f4e544c392457d87b605d48f6457b826a05722b6d1eb000915ae36f945285ef01b40be414182820bda0dfc6d3041606fa2b4d08d04723dca2b3c2410bfa15960a2814917a90e5e0f2839689c715bc27141418222050221fc377087d07de2b781f68aa715bca7745298a525862058c0b11a150c2609d830883cb03240f244638b22141a0a5d69b02950c062c8830085ef0bdc5e3424d88c6093441244e38d9a52d494584e28aa3192c29845438caa3392148c1a105211206a3385a688bf1b140d1c83d28b1017e8de81a3039e078c02f445380be56ea20ac6c51791050605e81408113303c1e6949f189900960448025064313fc20a4229845204aa125c4810496117c229832081ab09f42b2865f01a9145e228918684a7093c12990bc8a2b010cb0e4293852634ca285c2032c0113fe272807e895b01bc04c442d8c5a18cc011437180ea09ba1a4c3490d161a3c8c94349a3361a548ca4301885a13fa171c3d106010b260e881bc83770d2442341b3ae4a50d202fc05f06e206ca058c0b101120b2401295790a2e2c9a058c1bb1caa02c41718089164106ee0588089164612b450d40b1816239540dd82e301122cba184c6b7061107d605e80bb199902c605881f50ebd060e3628bbc81630b8c0dd8183016214c40fac51503e9060e0c185810aa2351a19cc36929d108f61c0833883770b8c0dd850b1caa02245698b4b03aa2d3c1068b1124c2211c8dc823c8a1706ec171850a8a570dacae1450b8a160224416450b811202c41fa85310a16448c2958a270d8a0f841ab8df28a570fd42c0961b10b6487c2568b5f0b2a57c4a9f450b8a620fbc2c094dd10b6487c2ca925d02c654fc56c41f58dbe15a45fd41bb83ea0b8c0dd423d9da62cea0ddc08907de00942b585971caa1cc45a58b4f01fa06ec1e794dd0dbe145458888592382144c094871b1cca394492980c90c9e122c1d283a70dda01b439b81390aca461411e919e83eb0224012856b0a56105c513850b03e914ae2c080250a561d7c2d4452b8a2a15ac0fa45218dda001428fc6df0e15145e70a95a710110b8e2b482e289ef0f54b7744e9844e01cc24e44d1a06240940c68f588993024c046801e898754548b844b382624ada108c2110ff659a2252c7371ca10d4e25283531a6a0b5465f44a59a3e36a416c8ca282af079c0ab8e2e84231614108416187e21b7c0b0449fac96234a244c2e1059e321221fc5270e39107607f97348813130c392438f871e1d3a1fec37d093d077624181dc87db15d474143e18dbe5264b0d43cb8dda362c002439781f2007a1cac03b024d0db6a4594df0cf50d4e17782dd1909079613f94f483c7078c0f287b086230d7cafe42cb8b0a1b7c27987f5293d0b261f8879485830fc42de42838b4e232a0fbc4c50ed506ee2be94dc82e303f49cc414d80764fe4096402b9ca203f4289806d005503962bc858f1cca394407e839b18ea070406680c702620214929851281570f3c2c296f280b314bc23a403783fa0e048da8ead1e7e0822015c17706a5006607c82ca801300ac02c80370032097c0048b2302262bbc0558a2528da1e1442e94eb167d02ae089800915de2c8ca6d80e515ad002605594bb0011045e66496f502ad044e39596a280131cac00496a3158e28541e78e211c4a2bc2004c1130b1200247108773237a46e4a3684888013002450d4113959a284cafb8ad0801321840048a268157480c1ab872b0b4a1424b5194bb01562b1c5748af10dc25c9a055c3d30e561694b5192032d420e941d38cc90a8e02ac05a94bb06ae0f742848589022638a43b991bd039e03849cc411395a22b6436281ba81570a7c09681290f4253d4021806b2902098c39d801f0a5e5ce200cc03700b200ac00c850d0156036c3958113162a28944428ad6822700dc02c802b0032143405582c10d6102ae00c850d0f3900663958019162a2c8c0558a2529762b5c06d8884815752ec56b83cb0732132200cc72b2406006408b80ab02264e8c20583f52ad62b8a08bc5790486168c574858b04922bca00cc3f10b121cac66485a70cde006407091bb039d044e5658acd059a2b22055d203070252ec3348113015655ac5864113959e02ae36381f6806f00ac08980ab006e045cac88aea822f12cca5780e127a900de01b81172b222bba08bc589081103b60768361247d03b657e836d165900deac8803715d20f9437b40378d0209f42b98037078603b4188849d057a)) (q (ReplayFast.packedGroup 6 0x1cac5cf836f0aa62e72121c4e1174a052422f850904862dcc39d84f30a5e2e745d083eb06be197c2928b99173e52241de85b9146513ce2708ba502922e9c2c884e088bf2b2c270830b08be2e92277c6c50ade392a270c4ef173e0f0c5d28b9d06ca1b8427044ef973a1cec1218b73173613bc5d386df0b0a41540b18ed310b6487c2798ba489df2e942778ba104862dcc5ce8acb07ea1494464438f8dc20fac362852b29060e3c41c45258a4a090c5b9873b0e562eac1b5865f245a2e62277c24316e61cec5ce8ba309de1cac5d585b30dc2195487f922d09f20a0a277c86d0e751386a418aca89ab14bc26a445f82b65b42212c36f029237f2121cacb13be2e7211ac51b0849074632b8ba28387195432b8c1281d703ac632416f9756196c5f4411d82da05bc62340b7835606a407880f71bee02dc02380092bae39146e781851cc103ee3959490815f090c004811d015e03bc43585a90ef215cc440889706d6117a077c4e101f502be07783d507ea03ec2c9925d0eae070c2a581bd12b621a436880af0ed103be1ea83f501f6164c92e8757037a04fc08e8243236a1b441ab80ef0bf9047607d8869023a2274448416790c21d44058411d87aa03ec0888869113e52b42a5859307ea256c12186d102ce13bc08e80af834e0744057934e82cf0f54121816703321da20b3c0fb10d2227c088945f0de2012c3688167046a226c121957d0a6d059e1fa80fb0b26497443481672b62517a11ac89b0da2090c11a8601070231fc31a88950a5243b2300c3d510ba1da211ac89f07aa03ec0888869295a151c36883570ac600241fa859324ba090c11a8a670c02200c38e423587aa03ec0888869113e52b42a385930469180653388030c021d5422fc52708bd08d6137922d0469226e44d8dbe913f03ec1fa859324ba1d5cb95489d808200fca2f489b84861cb242ec243033103ee72a80fa832342fc7c0819120691e5608880fa8633210c18c862c8f0b17a42f786aa8e3f1d844a9876a88a71c1416e86fa83c7216442e94af0eea47043c2949d08a5073e1e78471117e135c4238033237a078c0e6871f039d1c2eb9293088e071a5c348869923411b2e38186550e1513d6265953709ea0e7415044ad8b021b2c16c8716890f1174789442184ba12b21a9cd6106a62ce42108bc102b6051c33486c520b110862108c3906a61e541218669062a0e14362917086a71e542108c39090e2f04121872e804b00941a94489804a1222004c02500110aa601282a8913300946444897804a29fa44ac0252a29224e0128cf8911f0094ab8488d804a2f9a445c025137122160128af4910700944474881804a2a9243fc025198d21e60128c2a90ef009459444bb804a12ea43ac025158921c60128aae90d7009455e44c1804a130225fc025097d21860128d1490bf00945e64849804a34fa422c0251b01210e0128d78908300946b7483d804a36ca418c0251b7520b60128c68904b00946c34821804a34ba40fc02517e120760128da4902b00946e34813804a316a408c0251705203e0128c449017009461b4809804a3142400c02518dd1ffe0128a588ff700945a847f5804a366a3f8c0251b291f160128da88f73009466947b3804a35623d1c025152d1e860128b368f3b00946a54795804a35923c6c02516e11e1e0128adc8eff00945ad4779804a29f23b5c02519bd1d9e0128c188ec30094675475f804a32423aac02518f11d3e0128c9a8e8b0094651473b804a2ea239bc02517b11cd60128be08e4f00945df4725804a2fb2390c02514851c760128cb68e2f009465444b9804a12e2386c02514551c2e0128d2a8e0b00945d94703804a34d237fc0251a3d1bee0128bf48def00946e246eb804a363a365c0251b6d1afe0128dac8d6f009455b462d804a35422c0c0251a4913660128cf2884310842438bc0884300946b2857919922ce421096211ac510863978025084235942bc8f6b291e011c0128a99167235944658d610e7219a46a9809b0d8a01ec7c24421804a35942bc921b084216cc66a80c0890f3584b1f8b3888431b146b044158e8e482a1aac355178610845e5805b17910d560128421179a1caca9d80250dda2f2c36f8f4d0b0a0d543f68bcd0a1233242b18bc7179210542628581090e211a210c025179a108426c94b11785136621084d9178a0d543a4862d0a121054568837d0d6e1c3a316c025084249b45e644d9804a232c5e64421804a2f3420a8bc9178e0d543f684d917861caca9d852f22162f1456884210f8a18b40c890d7262a3e2226cc025179a10542b1854707ca576c42391b909b22f14141852f2bf64bf226cc41517922f1c29184d906aa1d24387837d15a11ade5e384d9979238d442391b90ade148c20a83e506aa1fb421084d90a7a541437e971a8c5b00945e683550e921fb43958bc9082a148c2b7870f0c3e1aa4355866f0d02193c5d6871507de211c8dc87270a7a13642108bc686ab21341aa86b717850d56012862d16ee213442d8bcd0d7e153c39595310cde2f2420a856f06aa1c5235fc84d179210542b787150caa2f1a316c6bf178639543168a388d7f213435bce35179118b6316854f095e2f1a316c025179a48b45d6811305a22e7226ac58909a915b62b6862c8d630e2c6fa882720551a8e87090c9148a40ba1d1c34107451a56819844f205d) (q (ReplayFast.packedGroup 6 0x198a0f0c025022648b40048769014257ac31e820708ae0a644018cab095e329205fc5a7004a39948ef859324ba040c029804d02c60a0c73680bf0a22078400492d70a1212d415240bf804a39948ef859324ba040c029804d1cda058c1418009017e0eac96b8509094e0a621cbccc9004902fe0128e6523be164c92e810300a639b42d980db10ca02fc08c42a5953e073c55d429b97c6073c5e34299953a073c55a41e195662f7440b8cee80a715e42db94c0809b00948ef859324ba2194141895b1cca48b40d483b9001213940f085a723564b5c66484fb0e5e1a1c029804d2506001486090b9216e181421c87d30faa49043f084b9091a122c7ee90bf01b61a1414d86a10512423c97c896e80a710bc79385b5053101363978053009a01240218e8508ae1a84b9582a5075e5d0c63840538e5e014c0509631072e028418a850b0d665c942f39652872f1cbc18986a10c5618c43e096d50461014e22b86a10542036c029815b28e2384c63841e1835207841dc4325864a113c222917e864b45ec22d918e805b00b419283970dea4132016c60b00590e5e19286f51ff645d4246842a864b463422d9178805b1104034844f1fe600b489e4255a46e495412e85b1085e115a0f0c02523be219401482830b26256c92e922d0352139420884190b4e0e241c2926d045a080c185934f064a13ec00281df246e495412e85b1085e115c0f641df845a114c0ef90df215e440c84d860b0ff9077e116860503be429c870909303c21ab42f083b30f1219dc32086f521ba1a8486d41df8c0a08b40ef908d00d211043ec87992639077e30281df216201a422087d3248207e42e7842f072d077e0ef86050d5a17841d9878924fe095422086410dea01a485686a12155114e81b902f207240a4813860500d211042f093ed0fa510663978411804a0f1e2d38cc8872b0ebc9559058852b12a403d83a320823d6c2228045207d08c6334815b075e4aac82241fb800a1b840fd41ed8b8a07b48489093213a182c21c927f204e1f1c93a41ed8d4607e43058dcb0f1106d625484b50a21059e116823082830df41b58141153502e63ce85990ea22102059c6c70c59009605980af111e00941c280b8816702cc0b387248167002405981b50c9a1ddc3d486c7078d06d600480b32cda217a0b3c0b32d9a1e1c3a8885e825321dc0b38820817f0114b9540bd9fd6047c36b40b3804a1c9c3d0963f0b2d021605e80bf0485009614a80b3052a395444782951caa044404283e503aa009409486fb1126134a094c29501fa04a414a81b51caa044404281d5016a069433d8704836b002414a8e55022202140ea80fd07860e543de91c10f6e1c6c44983950f7646e415583e5082219bcaa681ed0e6206d2208c723059e1b843b54395859e1c7a14ac199052a1c34057872107ea0f3c1e8840506ae225ca4185a8865f0efc3e883fe852b066414a870d0a4e16a214ac1990b52225c438888f09dd07ee6bd81b79ae612bc54e40f58e4222043d187070b5102e639884c281572aa42538aaa810b21c442087fb0156075404240ab911e1fec39b83cf10821b84a418598810b1e743a88598804b009472a922d03f500969168e550172009405584110011009601280b90f6e3954916800908221fd43ce873708e20f240a288510e9606dc7328e51016a03f40f2839b074e0214093829f100e0244b5e4025804a02ce0f280fd1cca39441d3817702f20214ad78394804b395491680b901561a1c01280b508a61b2c26b40ab8dfe1fd440e80ab0e6d009672a8687245a394405980f503fa009207ac3d705460cbc14f40b387ae04c414a80f50166049c036801e8173106490d854501a2109c07e80b888231a1c35884110d970b7436546b185ba1c12208c57707861c6c429874d05ba104443041a1879e062c0d0465f971a0b745c441a18b12068228bc465089e3f1a232c46708ca11347e0446788d2119c28b460187161802301c37d0f91180625e8e068bfb03b41ad8b2e8bf3056c3584185a0ca3e040c290348bbf419c0c290368b8b0e5c84e85df21210e5e2f185e121a506f6b1c83d701a206f40a98397196516e65c6963f194116ae3768591800a152e36f87008a9345442468ff689a336e43738d7c832713442a481850326418a2a4cf7d03123d9a242c0f5278109fe2a493d2819315247eb40b384fe0324059848510cd149629381ce8a2314446ce80091b06149463280af17d20f3c1b586e1290636f2292cd8313be0022288c00907ca0df4b8d8dbc89e7180cb0543e387c658842d5443f86a605245f743e387c6016c5f783ab2912536c69882cf1a010f8e02d86f687572b0c51683ab156238d442687490d8a0df429395c3154d0eae56184f314b628b443a905502c6149c0e78aa6849b132c0ae41ad8a4e0524364836f07c60ef42c496d3035a37e43de87bf0756382c36e81690f4e1d24018831f087e178c12644f3954e277c51641fb83f61d8416e887e87cf1cb446441fb85a60ba437f40ef81de395434381fa81df03bc916858081df0f9c39a80ef05ba1fc21f3ce5510861fc41f3877f06c61ca441e44e191924b9222fcddd101910a60a38428871f1a1c2e241cf86d60e3a0d0c1a10caa073a212c5110849090e12184e10d8e2b2c1858ba502b619a429385f884872b2c5d2845f09c21cec0a482431756) (ReplayFast.packedGroup 6 0x90a05fc6e107d60d7c17f91b90f5616543d88723069e21e413b9538816303d4058880f0332202c383882c816302c407a888b0332052c42440b1abbe03d407181992b8e47a405882ad0bee0d3405f40f591061c840ac87ff110203d41858577079e225ca7589df03c5052e4e2814a82b303c43868881296e16a20abc8cb03b104ee3638352826f1b8442f40f18b0a03c207bc025079503c60128416816f1bac3c680b713be2002064c5732a0102de37580b70f1a19940128814816f0d4c05b80c910020fd41f340c98f1a277c37540b78f8a1e343758ab90ded0156081872b07e60f4c13e93a70192015414f82570cda0b1202ac0c900aa10740ec405587e6040c39583d3019250149d394db02b602dc0b385b50c9e015413e83b92dd2005c998809702ad02de9d380c90012033ca6d940502b609f41e9810329120fcc150890104c6095c16282c3092a02dc07b80f1077204dc09d815882cf0024a44864f0cc6015438986470c8a4cb44438125061205664618192819309f40644157a74e09f41e98413290223f20a0cd7b13be317208fc2690c79042623284670a2e3efa048c09128b5041e36f86e282070fcc27083f308160e7c05180ff13c24cc2064c3f301fe08a205fc7b924c21eca05dc0bb0cae195463b40bb8a22196c63d403d851200f470680bb17b902ae51e8ab51bc62aa2010c49d015600a4005802107ea0fdc1ee83a707360e9401280090b26139407e81d30506040c08385a7093207042ab850703721d1c21780bf2506042411680c920564094817902d20520e1410c830b04061e2481385e303f103260648286821302841c48e068193080cb31833c817f169c0e0850901fa002408480090b4e07040da96630e8e10bc005800f095202fc22b86950a2a0e8a05fc747085e169c66480090d424f3c11080db017e09a406441098db21fa42088109023e28e455c8a40823f378c78d83ed11e629ec54a80b51c8d042651d975d1559041e01081d32b9d040e01081d32b9e009401080ab008e013c02081d301fa002c1fa83f70b26139424c85570a0e06e406440ab80420e9408381030155041e01285930946120c2ee410380420fd41fb80250b26139407e810903a6041c14184cb0136141c0dc810308660e1418a90c12172428c24d8f768207164c01081d3020e132c283802521d604241fb81b905061cf407e809b07ea139496480c980ca1b642848009078e1cbc064810308ad032600480c902071a84b9581190821032634380c9214e437c86d8f7b21923f843049710819310ec3ea87e10d0e5cac25f402180422194010859303ba128a055c1030f4a041a029c5670aca2eda010c021004a164c272922d1cca497414185a719924b5c27d80530e5602ac1ec86670cd20e1418a90c3217242dc22294be815714240b1802900160eec00480ab07ae03243f4819b281a2ab454582cf14f503261eb830b0a12058c1dd8009000a03241c4832b06520c9c0ef92370c2a552a064c0db1e4e02fca9e928307ca0ffc7ee87bf023e32ea05fc0db2daa05047f084451fbd02ae004815b070a0c5414582950461014e284816300121cbc05783d107a6100c2d98053036a02ac1d5405382b60a1c8159037206a1a24989404d86a6051421f403d810a3832016cab517be36ac9688db48043518c0bc817702c6013401280090b26139424e85a7093246ac07e8103021a041c2ab80c9284a014c14183970a1213ec010802d01420bec01e80bf08ae1cf492182b902ce209c34a40bf880a5cda01ec389070e0ae40f0402d89ca0094026946302ee05e42c991ab093a12642ab80c90506169c1cb84fb00420434a12828901fa040c0298107075a07fc0ab8159007a46d463f815b0e8600b4143800520721bd4819402d845a009424e85930932032427d8177020e00a4141810d01fa46ac0bc84e504aa187413780232c6201142e7911f064a49e43c4878f24fe1f3401640ab894e0a9201ec593235612740869425004a12640648177020e07fc284828301fa040c0298163075a0e1415c80ab0d4a0a5c01e845700ee145435d8009033a1db48e080bf0952472c14d40bfa396066a01ec22d00120a64b95825d007902ae012849d05060e1415c8177020e07fc2c98499019213ec28480fd0206014c0868179017e380419e8515015502fe05f845703f505660ff82751c9e0ad4189828a82af07fc1ab840504ea0ad418a4021a4ae127407e810300a60434a128107075a002401080a10c7a153435083890766055c33484bd0462188c7bb89d100f21e420abd691040e0a9a010c509093a0434a12810703fe495c07e810300a6058c1d68009000a05642a686a10c56139c15183b3017e055c91b80b504d61ae41ab86bb004207b416e953d1d0a12a40a38d9685bb2f4c2548bd083db0f943ad971b039f1b845e4402185320a94742819b028e15d40108aac833729040e78a3882b312740869425020e07fc01480fd0206014c0b181ec8157058c004813f02b2066cb95876f07561efc05583e507fe0b742b841ed845a495c004872f03661d4c8da82470d0a07b474281b5075d07b614c81ed02461b5a208c7e9155613bc55d43b382b21f9a05fd63127f1013693480250b2606a41dc8e6523be49744ad8283020621940b1817700a6013405f811323564b5c17a8509080a078411096e90b6a))))) (q (q (q (ReplayFast.packedGroup 6 0x16f40fb86c50ade0e343f694d081d7070c07541f582463d4a042c1f50109081e1be8aaa840700ac27e920b049507fe2ef8f8283f3185405941ef93a200aa0f2c009062a381a0e9c24b08fa00aa0e3c4a7005506ee1f896f6836f099c31e417b823214440bd81b58d3243ca0bdc693219a1a5c0bcc48b0a21059e85e90b9111a40120a2c4a50a2505061b88762800312e444c87df000237ea09bc145028e333a093c72b0205042636f841682034ccc0a2947881e329ac02d8a6481df03bc1bf837b06d22cea077c6032221039e3f487ee81c711ec084802a818315242458ff4816711e4055c457005502960cc808b8b52022c44094b70e19022e2c480f10ffd020629c805f87d6102201ec3770a361b7c2c2857e805b0fac052402b805a00ac6c9803d036a58fc5a4402d80be0204016803d036a002476b8dab1c423c7c55a8cf101de044c6da4081810200f40da808b16ae02aca4e408b83a60206016803d026e06d2016c02d011600f40da963f03fd00b602f802d01021692016c05f011641540b187770ede00f40da872b02f20dac05980ef005a051cb4640b3807a06d4b1f8db48103017c82a853309f602040bc408b8efa214c01e94bd0369017e01e81b50efe58fc41e403d805600f402f80b3155200240458d19242200ac1688ce307b615e493681c10a12364c09f86c5014a05e2059c03d0056022c68c8d9100be536c6719261108e03941cc8c48811748b401e802b02cd00f601e808b015e05045ae408b80be15e4395950d01c5017e01e802b0fe21afc05b80af1026017c2c083f3011605ec26c8179079a13aa045c02b0fe2017c2c083f3015e204c35f82a90ae6022c26d84d881171adc0cc80b30156496202fc05f0d7e00ac3f880af10261adc154857301cd017e01587f1015e204c35f857300be034429b8529107a117c8658fe30d8a0e6424888470e29017e26c827909b20f3432d857300561fc4057881302f206ec0fc403d807a00ac3f880c10b02017c18582a907aa1a1c08080d103ca0b2407c8127011612b2080c2d309b1030601e802b0fe2017c18582a904f6501426c82e50e2d017e01e862d0d7e1a1c32a9271108e21343d480b30792017c35b8101063207bc20d80c0820300ac3f891b9015e204ca99858080bf00f425786be807b00f40db820300be040493096cf1522536c66540c18b66071a02fc847040606dc1c780af007a1a1c02f8a531866536c36385b30181080e1c78009036e02bc10194db03a6294a101c38f001202bca47803d0d0e16cc0e98c5718221b1487e82d306621cfc61141f9a4c21c543628cf0838f19a4a5f90fc836f12bc01e838f015e31540558101836e1c543628daa8157211c02fd1b900bd00f632781d9034e00f4a6d83db015602bca47865515663154aff8d2107e609f49d388291ffe15f49a79528815700ac32a8d90807b195432b8cee805702ac0e3803d036a07e40158101182107e60fc802b85ce00aa0fcc02b01560b6c661403d807a00ae055802b14ee080c52981f91565080e01580ab14ee48b41678a86820302ac10185791626380c1c9810103d6332c7458cf083f70e0c7bb40ab815605e20dbc56f0ae636aa055c1b7015606d4004802b12a61eec8dc8ed30a6218e40fd41b7801206dc6a6857302f20d8ca5f8236815702ac01ec1790aee267c3de8775007906de1f281b7001224dc3de91c1040e5b7462a4207877a16240f88178836f00ac2a883bd06160f9410181b7036a09c40bc91af0d8600244a9836305fe1d443ab87bb1a460adc36c8462836f15dc74196cd16ad02ae01580ab14463a2c55a40ab80562a4451181b703f600ac1f283fb0c7202aa0dbc02b078606dc298402b838e081c00483e506fa5c6c62b8dab065e00ac67841c7838e07ea103c3e5040e2d6426f8db0840f0f0c0db805b16ad080e0bc836507be5c6c41e41fb87ca07ecb8d8b5703ff05e44ef8c5683f70fec40d40a586d61b842959521107614e4b12405fa9d605e201ec111035e45f405a803d2b9a017c3de91c11c6a36aa02fc3e507820ffc1768357194a0d140bc86751a9900ce1e183e507fe1eec8dc95310b1246f49ee85ed0f7a47043ba971b20b615dc73f91cb23e638a42ec86bd0066127c02f816902ca029436e86410b5d07e625b8178810b28dc0428bba83eb07d453841ed8cba29920f1ca4714d629842128a6483c305b40b58c9883bf0d9c69b41dd83ba0de41b9879c83bb1d141b7875e807b00f467d41d393be05e20dac1b516f605e44ef8ad4836b05e456a8bdf036a2f4439a90550373058c29241b587ca06d40bc41b78b0a1b7c1be8492836b14ec5ef4179836a05e46b341b5908606d439580e32a1a15e46ba8b3d2c7e2f120dacd73036a210c0888d7b01de30f474885730caa06845e294db19b20f3434888e0836b06d46b3884303722f140db94bb1af506e61e781b51ace2a744218d731c321dcc3be91bd10a611c46bd872b0372343c1f983a123d2498419b8d3919b2193c13e8406837306d46b38a9d10860b4466c811328da30f20dac3fb02f30f9440d971b1ae9059e5a48d6713be31220acc5271559052e1f2832e826f2bb476b8c5681eb149c55d40e38b961b7c6bb40b181ee03d40cc80b11022217c393813707e211fc17f835f1df252bc39b885b01c61ebc382834f07e6539410983c51ffe) (ReplayFast.packedGroup 6 0x3946278ef90dba1b6c96a8509109a1fb43d4884f00120ddc0b281691b3e14cc0a4856f09c6156cb9a85f3063e150407080b50e821b021ccc57924361a321cbc1ad0012052ca5d84971a910d7e092901c8347548429c81a283e300240a581ad03e2149c1af8d0902921b240168d1286bf002429381ad029614341af8d49029200b46b641f19b3e049c69641ad80120f0c0d682cf1a5a48b401b858903e23612167c2d9001106b61b185792436002408882cf19a233f40d680e5182d0d8e1b4839725a9067e04b96868297067c63680af1b4e15e490d8d03001236341b1814a833f370c2bc921b1a0600241cc8da703ee067a1ccc58902220efc0d6837d06a659ec1b4866f2a99052e0a58510872f0c8c299438d8716508a1b9cf61052a3d7a1b8c371053a0a6c7d643719f5209748a743698af205421b3c08117fa016c60243618c7a0d3a1afcd490d92367a17fc6df29ba525c38442439f12435c14390e483a307448bc82971f75074614e82fe8183152424780c082df05bc121865903a10d762a18ced0cae196c2884137826e090a1acd3bd06b10d6e87c825d1f110d6686b826f21c90d46a2793bd02590d3e1a790cd04de436a1a7c29b052a43221a6c2871f6100961a7873707861e1c42f83632d560d343dd802523723b4c40f434f8162022c72a834d90be1e1c4ef8810868b212440589df0f41017e37086c70792017a19ec52700590ce60ad866920710b8e17187f48663048c34b8030865f181c34882fa86570f94b8d431b827258d218cc38901de0c64b6a811b0942401218cc1231eed077e85c82971eed03b607681df19260d7464341df86b6077a0f0c1e1180909de7bd82771ef10c46b5083d3074e20ba17fc26f1f8903ee44a80fa85db044405285cc815b02b495742db82220c6416d82ed19010bc617882f305da32e2178cda305e2328217dc2b5253e0b22177d29f05f503d607a86e108210b8e422836507be5c6c41842e1801233d416cc3e509bd0b5e7e68297231906367bb90bb031a417a168ca8b146a2a242148a6e852314a444a86690a6e43b210ac52f0b3d083e0a3858281f719a47c24081841e31341488c15105a06241e98c410dc2085407d9203184e0e045788c350c860f240408310842b08546354291806e295c168820f189a0624613803714ae20b41488c6b0e5614341718b7f0c8656aa148c03705d6295a107c03714ae0cac0f4cc5f07ca2bc41be8189006e295c6708b7f05ce0b6c60a8c270a3231042b982370d76190c2e48e1b03fa07a20c4c189006e295c60182ed1899062610a8c6b03123054107865b18bd083e60a803714ae20b41078f6b2aca2dfa107cc15006e295c41680db05a214346134189806e295c107818918d5085601b818914ad083e41683d3180600dc52b80fb05ae309a0c4c4af18bd00de01b8c3518820bfc1f5810318d6083c60a8657078a190ca8d835f0dc21ea43d7874906a20c6cae1818915e1083e41694db16fe040c1078c4d00aa309c2bb8037186a0c446204037820631ac416821505223134a028c41184e546442c91c105a63054a6d80370aee2dfa148c3fb02061cbc081882d041e547c5bf421585222dfc4168215182a300c0818c6b23aa0b4c4268c270e923104370833901fe14243da4291905a040c635857902a2317c19181c6842b040c41694db16fe08546138055041e313210acc0302060b646354103905a040c60a94db16fe0bbc62680550e56309c62082911722300c10a86e12bca4534376874710da4f3c12b91448523040c60a882d29b62dfc1778c4d188201546138577062230d2081c82d0206480c197410385220cc41708c4d02062e4461382cd18050cc6198882c852320b414883318e560cba148c291065f3134170c2e118bd0a461ab882d0206309c2d28509186a09e41f7882d0d8e0f84633950d18be15e41488b7e85c320b4930884d10a61d243a682e1180600641978b7f25aa15e4284815115e2190c2958c40865f14d457842ef87ca0bbc8f98c3485df31041778853239639fc35d864f065e19ec05a95d12816300c16a8c26865f0d5c1b0895918050bbe3a6877d11a638a41ab8361016a0d14601420f98d60f941748c1505de300c62f8655041e310426b835706b202d41a28c3486570bcc6354329879e0f3412142abac3e521497c42178556085c3cb87d705690c9e12083aa864b28c416a8a348633347455682d719410c4e2c286df092502c608880b08107110c04143098886189a17dc44309750b7622184c08593110c25f42b78886108a15ac443087900ae230802a80fb01f401542ad895200aa154c52300550a9e296802a854b12d4015429d88ba00aa14dc45b00550a6622a802a852f11440154295889e00aa145c44d00550a1e225802a84f711240154277888e00aa137c44500550976234802a84af189401542418c4200aa0e1c50f03850006227800080a7014c120425588b64eea125d44f08bd09261ec82c8806300c424340ed81da17f457f422b8af244ac02088188453116401540b981721fea110c48910fe0b543aa40bf80e2141a02fc05f0a7214fc38c80bf108d086613e83d307e60ee20fbc1f70427092429841f7aa3e15e490d86ed015e05fca47872b0b6605ac370836b053a3be487f907f10b633543d78381065a08ac05d822f20f101ee03d802a8387)) (q (ReplayFast.packedGroup 6 0x18da015c02b1efa436414390ca811720ac83a405f80de212a028cf9304724452012c0b700a203dc442880f00be202c1f586e106d6020407b808f01161b14b1f8527004a068c0de876680a300240cc8025011e022c4ef8845079606e40de8051028906e61e580f7068a0144b6e419993be58fc41240b78e6202da0a2c76b24c2211205bc199016e223c00480f705c615cc0dc83c3028a203c3709483010105160dc83c3111e05141ff87bb0f7a46e48e0871b0c9e59c435341b981ee06e20ccc00901ee0b8c0cc81b9908220240b585250b31066644781450786479c6f8414581ee0512087d3b501f701140dc40b199821272047c0b100120bb40cc81dd024602bc0888669112a03ec14890c325422274210811b070e42c48709011045a023c08741dd86ee0dac42441db801215e403d88cb0f2900f61e486c70079075628c821d003d072617782b4838f3fac24690d2838b10bc05941a1838e05941d540e5851e0392093c0b90756022c39583cf035e002409381c50dc20daca4181a101010716045872b035e293c0d0c3f5119217d2093c9df2c7e2a8205cc0b901ea15d41e7865511c24edc42687ed108e46e409396f30a7a54640048aa10d8a149c0a384dc824f049c1f595e0824f2a0c9168a4e817303d41e793b7108e46e4343866f0ce2049c0d0841702121bb476980b915065a5452741a18cde03d40458283038d049e07a83f1034103d609380f51556022c54f800920aa058c2928aba81eb00241fd80f5153d06e6025812c835b29ec0c58a7507ca14ec539418b94f606b45248a730b12062a0d6c08b20aa29cc0dc8a18831752dc50c417387d207220aad16b22aa09ec8ae414587e20f944044129a2ba0d348aa40edac620712068c52f064102e653c85b321fd029604580af291e04fc00480a501721b1419e8a4e8173022c00480a529760eaca478f6b015e15e41e88161082e232c923824101720344050863d016503461e88381236a07f41048e01294502e60458579119652b42d9967514f248d4879863d0006482c31b86112aa10296045800929760eac0578a57154201d62c4857906d61b840fb830f1196216c153824125e101ae068806b014a02e40d6812880d7034432580ed01a2192c0aa815307b23da4004818b028a05d40b9827100d602bc00880750632074480290a30562297c11c8f7683a35c0c0f6414581a2192c0aa83d91ed202bc0f840ed83aa0512068c1dd03c2002405780d101da022c2bc81db14d22994530836f03a2298c0f883db038204fc06441f198e21bc41c941d1815e03b40f080d303a1076e05a80af048a093c0ed80d30719076e12782450706094cb5f908e81db034403b851281a3078400480ed01a248b40ed82210251076e06886d3245a02bc2bc81db07063ddc155887281db0024057808b00d607ecb8180ec83c3077419a8009015e19a41c584bd0fe50776057831883b712840ed93c11bc207020e8d22d18e1072e979916680d701ac03685d32c4644aa035c58f27824974035839b172906b69168220825302bc3b08745245a0b3437f40b9815e109c09f8009041a077405c875f0e9e154c38e40b9841a48b405780b905aa04a20c5c0af071105a606b8c6302f9043e054860f00d2085c0874083805e09140414165854a0ab428840e5823204ca015c27700560a6486440578c1a1814305913e803304ec0e840038bca18c431980190a22000c245826f21b9000e31985e9000609a404e40038c6617a400182610139000e00c86310c66144415685eb0bca17a400185e90bca0462001d0cf214a0eac1358125045a432484890070c1e0ac4102800300ad02767bc8297219100d61f88034803318cc0e3809d05c602740728633038e1a5c0b281330012071c30f82a710de0ba46a2801906d20b4c5e98d1b128e4e6a0b2c6970c66071c2f585e90bca179c144909921fa0d2c867413385c2339204ec633038e17ac2f485e50bce18c434b8415001243fc04e8269018d0276235809d0f25039631981c7054a187c0728133147e2aec15486c5293a21343a487090dc22a7a099c0af024f29542c48abb001252dc54f40e5838e0a945558abb05521b1471a884d0e921c3c1038008819b1a5c063c0c704de0a5c7dc40c7a2ee0a747e14073818e0d8c07280731caa15e490d80cd19ee334460b969f1989033606380e50af2486c03986870b664b542c6921d019a39549e581a70cd2049c09280f903e614cc09a82e502661bb4183814b02ca192421641658ec61c0a0a5cf232a8202ca099cc05195e323c64183c50315049e2bc80730d0e031c9e5812b024e005c00c808d249a0d82093c0c70af24f2c96a812b0012039490d80730d0e16cca8f83d51caa48740d381f30a6604ccb9a847309ee1c0c10d833310964f7c1dc8401111230140fb8c9881cb4b5439f80ff0a660c8cb9a8369070d031e1c78073835a052c00485792436039403986ed018e1cac0938e6d172205fc84586e30d9e0b342a540c79b3e14946b640738af203949d691cd018e054c1b48155035a052c0048163090a0594901872b0b4a2e441968533099204ac03988cf03c10596627816b1ad903960d6814b0af2486c0f894bb19d2352413c839707160e6442391bd2372039496a8c4f2a6219cc0b281cb01c25cd42994165835a15e490d8ce9078a1b1c1cc88472372) (q (ReplayFast.packedGroup 6 0x23607490be80c711cc23781e5011a025c0b7918b203e018c0bd8687036905ee08882fb0bf6183c9a1914282df19a40bd928f04a205bc09d86ab02ea0e2c8ac888d203505be343816e83cb025c092866903ca43cc94782510476093c34c813a849f1a94355912702ea0e2c89d41e58222468c8c18ffd0d3209520dac16f0cd205ee8c891a3111a40820b7c1b5027504d63348009031e395487e813b0c8604d40a2c17f030904d6095812d1d2a04e40ca804702b64b7c012816d1cde005c3488495210d047e07f87ac818f047c92b80c6823f047c7e182951f95047e12e8297231503360938a2e813700fc96481452615023e1a88072810f2e3476b8ca0807318440474019848e0a8a008c49d0022004e1a8834e8023043c008868b011e185431e80f301fe00e407e8247002605bc04380b5024a0374066801900921444135835707020d742dd88f2810f046434b85108027004420a868b0072002412380c721fe049479a811f03660cec04d80870df2415a008c1952a561cf40798195048e004402081250026094c0bd40118e7a04b4008853301661054231403981e603e4123814d003e00e412781e50e7a065409a80b304a7105493941e5848e03e4127814d007203cc00f819504a6512c24c80b30aae18f409e81fd04ca0e948f881e484a713d4299424f824a0a8ca2581b702f50536007814c807303e407982470026007c12782530c7a4ed401c80cd003100e601c87f68033481c00c4253849602ca127c12505465054a25834e848f091c3508ddd069d091e6ee8246849b4bb492e42479056023c1a740f7a71a37b4059407381ee01ca119c197040e11d421b874709f904ce7bc90a504664242028c051026615a2117c2dd27860c0a099c245045e0a347cd848b026501460288245045e3e8a072c2a301c900ae23b802a84730f7c29d4073a19609bc86c402580e60092115c3690049016602c802481a3034401242298b820092056c0ad0049085610a8024844308ac012421fa5ae009202ac05500490876957802484370f1c012421989aa009210bc4f1004908464368024841b09fc0124207a9860092102c64b0049080e1ba802484030a0c01241fb863a00920fcc6670049045e08b80248227044c01241f784be00920f9d53b004907c61c8802483db232c01241e7a97600920f0d51f00490776123802483b7523c01241d99cda00920ebd203004907567b580248383536c01241bd90ae00920dcd12b0049068e3da802483434ea40124199a59600920cbc58b004906562cd8024831f14bc012418d8b1a00920bac72b004905962d2802482bb168c01241558b42009209cc59d004904a62bc802481ef0a2c11490c8818b0094023813124a6232c2bc80de813704641a34087a08603041a3403987021cba00bc57b0ac1000e012801729b600e41ed8b95000609f49a185b107b656f40fc40398e72051200bc00307b609f40d38017106a1c4435a83b9057e0af424e4017804a005c001821d0a320f6c01c8669060e05d40ae9094807b49b40124039843e031433f825b0072021c3524017804a000c10f821d0a3200f4a6d83db04fa09c40d38315070a03dc004809b0aae15641dc82bd0686132c09c84cd0de6005a04dc02504e200f400494db0006087c10e851902521bb43a381550a5e10d404d808f01650556012803d29e104a601294db070a0c541ed85792d16009400b858b0a0214bc04d808f04ea512c1b840f78a320f6c13e83a5076216b40a2401781ee14c2001c009004a00f41c28155002e09c400181950bae0592001c0250006536c01e8385002e0f6c13e8271025217fc1fc8319148e277c5314129807a1cba001c03d070a055400b8273000618d4094868b032904a601e8385002e146418a815525be0632001c025007a005c0aa8315070a0514139800304d61464138818d02fe1f942c59243049a080c163869f02510596842875d032e063c7b84157a9c600920aac02507b615e40e0802529b600f41c2831504e204fc0aa852f0a6219a400490c30c860ff43e54155807a0e1418a801707b609f417a81ee819733240124017804a536c1ed8579002e1ccc0e04017804a055c01e94db04e2146400b852f08e60c541c2853102fe19a41368201001205140aa815d0dda0324183861d03ce032a0aac0250cd209c4a6d817f007a14c41c28315028a057437680c9060e021c0654017804a1464a6d83db04fa15e49d9809b058e0b0c0e08017007a493418a83850b921a0c8e3808f02a9055e96a8024828b00941ed94e281ef0324065c6ed02fe1b7c83f831705e60472064c6df03ae41fa05bc165034203d203ad1af004900f601283f31ed6034c06593a7291e536c1ed827d04e20e1c03a81db016e00f421081d5105231fc3218dee807b0094138948f027e02dca6d8009106616fc24a80c90a6203dc01e8c2e81ef009413888330b7e125406494db0a6219bc05b800904220202064c0250af2069c2c586c302ae158205bc02500ea076c9d3838707e63ffc0128f6b01a6032c9d383f3291e536c1ed827d084207546e8882880eb009413894db291e04fc9d3835701ea02dc28683ab0012032403a8a8c81930094a6d80f50ae609c4a47813f274e0d5c05b850d075615e40d396cf108e46e43638e2d29a614c417e88cb03b2086205bca4f01922932047c63d0006) (ReplayFast.packedGroup 6 0x4c01c80d10b4e00440ae409f86a20d3c09a813b026e04d404f8267027605d4350835101c904ee01f83510485027e009863d026a00fc04f8137824a474a04fc0130c7a04d401f81750d420d4404f804301c904d61a8802481a3065c06841338dda49f42c8412184760c2202ed0cd091a3f9201fc16500ba0d64237847321f23fbc01f90d6823f1a3c83540618c1e01840e4403f8d32048412a400f801e00fc1104117824e28e207cc533005503a60a4814f158d00de0f980e9006e0fac61d40898dbe0b2c0e18187290500de0f980e90112313c0cb821716f215dc57580f9108e21348dc87ed006e1b14293814709ba14f41da40f983e603a40448c4f032e085c5bc949d189902260f980e929ba21643f58aeb01122de41078c4c811307cc07494dd10b247040e0808881d30b3c01b40cfa5f208b4b0f80cf2d621272046c22d01d2023403c8230819f587c97c822d0d3e449c0e540a9865602a2019c0371b3e2fac5018379006502ee05480372c42367a054d63f17ae05845bc40a38e5e0a4a041c13b071100ee36f8fae8063038c0c78082804f028c013839d074a102a013c0cb02521a14054802707a20f4c0af851d01ba003c025803103d205f2018d03d019604a40048137068e196c0188184804f079406581290d0a02a401d80db01ba007402580490816009c018c1df0b4d009e983816500620e04013830c806300240c28111070e5c04b31972501761a1c355870b03f600142a58133006204d205dc0bb249e27da01dc0cb02521a14a65961301f200ec067840b074e045c36a944b0541045e20583a7019604a42a3821d0196151c0b285a70166050c08f82a1287217ac402813d26a2045a10ec38102b604f40bf81e9842200920f2c481019503de0c680f683bf050c05941dd90c60e040ee8bbb178e1d445f141ddacda58fc6aa41d9855e3dba0e5c20d043906be0f380db03ee584a0c1c6df0abd04563638182800707ac00140d18a66023a029c46f08e6063c284868701d2072c29887332d260bdc0da80d11fba42e40dc902b20be04542768053035e05b40f441cb88de11cc3438111036906fe6e495690dd106d67ee90bd04aa42da0d7c4c5028e05242078b7483530dec189419f82ea1aa20cac6531bc9013e0718477009e1fe206ac1a907ee09f406a940b1c2e035cae5409d813a0a5c12e90da83230f3c6f4417b853a0a6c7e741799f7a09748c0416f828e2dd208ec11d1b1a05ac636414b827e055a02ec20d00b90516025804f037103b609480ec82770fd40bf40ed83b60f5439c80ec821f122c841408381060a5c12e9156817b0dcc05e82972099040e0c68498817b09741b9407d869e4e3c1ad834f086204e40878103069e4e3c9218509260e3774063807d07120764b9582a314f101f60279243083e3c9c09d81d700fa19a4955832705ad01f6334806b00fa4be49478827017a2bea03ec37300f601f458284e315f504ee07781de821f513c1a74103869e4e3ca27812c811b0e2c04640eb8d02003201ac035148d02767bf82951ef5020e7d582951f59009604e826f0049018e64f8caf0962300202ec125043900be094815c804f005c087802704de0272013c10f013a009614e8f7a802f005c34b802508de11cc04b8017031e034401386ab027205d4334838b01d200bc02e87cb251e1b146ae84b105aa341c081405d8222454c8b3915b04aa22341af8ff8805f03a41c58669022200bc0a486c9208a454c0ad848b045e07040df9124805f19a4363811122a6176c24582dd27860ada013c0d106a60ddc0128097027619a42378017070e05e48a9402580c6002400b818f025a04ac017805d0106056c0238027025200940e081bf0d2e056c0358669027602ec075816d048a41da041c05d005e04b405a80630012005c0c7808306a605bc0a58009048a19a40a2813b2d3242720a5cb9719720db465e40838d2e005a02ec0630012005c0c7805d0d2e020a048c66902763d8a02ec02f025604b40318009002e063c0ad8047004e00940e0806b0d2e19a409d80eb02da3db2017c12b025a018c00b818f005e011c013869702760172017c01700c600bc34b8009031e020e0b7804d1eb100be0318009002e00bc0488083029611b4aa081c10d2e05120a5d0a9005d0516026866902760cc4825408382b607040a5402f810608b4095812d00c6005c0c7802f008e009c34b805d82b607040c78025035e002400b811107c619a41ae81dd023a147c3769088805f018c0048017028a0444334909d005e0174827416f822206bc01281db03820f8c1ae41458d2e0d4c0268149038248e2041c063002e1a5c09d406382221a1c031812b028a11b435586a502ea05bc8548385033d00be01786e50f16020a0b7c6692d32449c1c580e913b64a3c8ad81cb224905160318687002e0444abe8031070e075c07490b680c7018c0ba81d72a860e1a09ac1331ee6122c117408d81d23dda031c38501a219a47c296470f95005e0a2815b0252032c0a2801700c604d4397401782b6018c0968047025604440f08175002e1a9431a838b0119005e0ca868702b604a474a869f092a005c6f58f151e664bcc282414581a2018c096816f028a05ec255414580c6063c72a814482f7018c0bd817503b6550c355812b062202a406e417b80c60e140c8416f80c6063c28989fb0309)))) (q (q (ReplayFast.packedGroup 6 0x8c004801b00220e2c1eb800b044e00cc4fb801f006f14c40c782b9015500ce000818d0d3e0a040ae962f2731002e000800b01ae5cac41b80f5086e02cc1408118805f00040148509001a002400d8011031a069c09480750f9e0784069813f0d3e1a74480803306ae0e2c0a980b3013a10dc0c785b50a62133c2b081bb092a17440174033801a078434e869f003604a43e783db0012004401980b328961dc415040338002004433484bd0fb617443f94029801a00440b2869f01c50036006821e804f00041c480ef0dda05fc01d80790191007e0008028801b0004013800d0012063c298801f005303c45fc816105b5007e008801f004613a44fb401f800200340c785310a12009c004818d0162127497a8071005203c4017816d10fa007a017c0010312016c5284029800200340c7802717f200042988509001205b4091801e804f05d410d400d804600349a080110049003600d8011001a02ac03e819f00121cf415c8600801b00440e98431000200340de4023802216c433e802700460712013c0010cfa16c4008849d29f2003421b4023800206343098499093a4bd42ab800d017e4ed407c401b8002006c638801d8cfa05d46e486a68037006c0f9801b0022009c33c801d0166000400d800903ce004400b8023031e14c4014818b21ce0b3416840298002079c06d80112e55008e00080db02ea3d5400080f50046062a013c175033e005c35340238cb6031a00ec1750f0a10bc335846d0d55006e0008c70802f0634ab485e5271a008a008c0012c52028400b8011003a14c400d800900ee009c0b68bf8804f00042848bf9003f00241f880010a62161c0e687830ede03bc0ce401d800258a40c6939902ea057200dc0012c52068a00bc0012d26028403682f7013208540c7855c8023063caf3400787e20862000c001003a006c003803f0166009c34d85a6800f001c00d8001025200740088009010605d409c8037002e074c04b80bb00120df4b1080a9013d005e00d80010d3e169a003c01d0036004410882010d3e0162000c01b031a05540088001034a020c00481ed02ba05d423983230d42005c11580bb07ca001c014801f0c5e18a434f91ab004604ac070861f0a1200bc1bc80330d760c1c36c805187860892019c00906f20f943878839237a46e4a6e82d51dea30a2017c011064606340aa80070052007c00d80010c5e18a40ae869f2356008c3508017045611cc09680b50256038431a861f0a1205d40f680090106018c1b383f1295e3bd436c8781060e1dd435d8087025e0bfc5c9402980361a1c0088111031a055400082c90fbe49041918635034a23c40ae86a108e604b434f817503da007400480290eca0534024804700ca06140ff80510dca0cbc8494001800e004400080930065001e0c680f30575000600d818d02ba00440198097034a001c24e869d00be006c343801102220074000900b21e6433485590db09160182000c02f0002402442a90a680032234000848b201900be864888d200d001e00d868700220444017803305921f743e187df244e069404b81ed003a125409286a500ba0154b9293190dde4504144800500ae019c00390c921a242941599716800f044400d8687003a004416487df244e019c3f18823000e17540908fda80cf43340038fe480bb006c01784950d4a06340ae8033024a00440d2809702ea07b400e80090106019c0df952d1b9200148a0927d00c61bd402e40678036004408881a5003a0c8c144806721924344197806904464292033c01b0d0e004408882c90fbe489c1918083000e3fa47f28fe1065e029c0338fd325d23f52003c00720da436a02ac01b0d0e044400e80550512434c87080071fd5015600d818d0022069404b815d02ea07b400e8009010654b46e4914124fa071c0314033803a11e4008402f8206063400d80110646007c0ae817502aa07b400e800901061a7400b822b0f3e02cc04b802f01ba0ca408c80630f360dfc0d4832b006500be34e81ab02ea063448083d70ac20a1426683892b31007600d8011031a0c8c07d944b259e10dc2f483a90bde1a9400e815508de005c095812d045603cc24a801f01ba24049c094a6803b006c07d8011086e1e142f481390466006c07d84370b6a16c43748785027217a4967856c8037006c008818f0402068c10392fd01fe13e200dc009031a015401f802f025604b4079801b0116023c00e80dd0eca047a047c011031a00fc017812b01fe083400483230106023c0ad817f023d023e0fe87630205022e02a803f02ca004423680f7004f3e2486b83312201006e008832300aa00fc065820d025603fc041812d004e022c05a8563031a00bc004808f06ce197c00d85b8811708b404580a30f5a040a045c84b0b4d0156397808302fe0154068808b0a421bb407e80e50ad6043c05a80c30546041a045c0d10012020ca25808b28961bb407e80e5016a0464087c6df0b8d03f634b90fe81171bb4288811d0a3e043c87f4055802203f404b818d0b6620ac0458055228204cc2f8938d0cc503f60688521025a02d4376800501cb15ac00484d70caa58fc26840d180220c8c0c681290382085c0a885b3002d023e6048cb902c232f2041c171002206640f685131ca203f4732809708e6020c0478166813f00cc65a408f81de20fc0bf401382f605e2008c08f013e) (ReplayFast.packedGroup 6 0x56da03bc0010ef501d60c6875880e70004298406d85ce007a035c00b19a901a6b95801e80cf0004b494065a5a2007a031c0012591018600080a080bf002c2d9405d8002036202dc00b0a9d015e0058da280ab002c680405380163622028c00b17dd01260058352808f002c5ed403f80162e1201ec2eb003d00de179801e806b0b7c00fc0010076002401a851b082e001c0058001007a007c1d580b9006a28bc0948036807b002c000801f075602e400480350a4e02bc52040358016000400f800901ea0eac2b98655017200d452086c50e2a21343a4852b022d00d6005800101ea0eac32a801f0ae600ec0048129015e076c052813f25561c544268749007a063c20b82350581007e000801f0a6200b401d401f800200d4004803f1476007c556403f801600042c28009006a03d41d58471079e211cb7991bd150a24149168a508077002c00080b6806f142401e4035801600041d580f51be2214c3a683c3098e0022019c23709a615543de86bb0c9e02d43ba88a920e100be0058202805b002c0f8400380065122014c00305e1009e00187ac8047063c875401d831e4bf200dc003172d004e0018cb8801f000c31e400b831a000400480230252057400d801d002635ac00f853103da002c00793b323a607e41a7400b8002007401181290012006c0098d6b003e14c40f6800a803f022400f81c28047006c00e802300262cea011c01b003a004c5e1963f1ad500760c68001003a05d40ae800909fe14c4108807b0006075c0b285090252158c1c083570026008c080835480472ed40c88d3c803f0eec0a5401b8026006c004801f05b22f2200fc01d0012004c27986191af9006e004800106fa0f0c00d818d003a04a40aa85090026063c03d83e507860df41fd971b1c1604fc102838505f234f200ec0010026287c00e87e915360f94b8d8aa0803b0634000801302ea0574094811680370c4c2984013831a000400981750006075c0ae8c7f02520e040ad8395031a004c0ba815d0012000c0eb8c7f02520e040ad81650a12158c1ab801b003a007c1a081471c421dcc3bb91bd0ede008c61a811b02e5008e0c6800102ea057400481650a1204a40eb835727d6044c0b180db033a01dcb95401f9bfe40e40b1816b27d6190a00ec1230201006e0c68001002605d40ae80090006075c63f81290702056c08a90392542006c06d81490226277c5bf401b831a0004009817502ba000c0eb8381001204a463f81152542036c08989df16e9002e04e800b0049004e00082130dc200143a3801b003a004c2068232803b10bc039401b803600143a3836507be14240c7801d0c3e014200ec09d25120d3a00dc001003628840738159155a1b14370802d2906548c09f83bb02ae28ea00dc0090dc20004001801d000a1bb43a3922913be020400f818f0026068431f8d9717aa0e14ab5833719ce193c0fe801b2ba24f5c06a86a5018a050200fc2ad1b2d0076000852706d6170c29880052cc61b1486190ed031e01ec8708f85052a4c0487a401b8002063492e83a707360e949b2800303fa194498d887b2e56011c1264017acda005c5f78be30caa0c2c08a866921fa20ac7ce81cf047d005e366814906160ce2009c635000500461e8823c801b03a40b7400b828a1fe2001c00b0d021274000800b001a09f40fb8009002204140858013002e000c00d86a11c2e007a001c00b0252000a009c00b021600340fb95910012004434086a9273e091c0c780130039007e1c58036803b000429880270b55004e000800b04fa0024b49935d013256bc04d82210716008a006c00b0d02004c0cf83890002002c00e810d0d02004c0cf801f01b600240088029001a06540178fe51ea2063c12e400d8d0e4be4837972b001a06d2017c0010a6258841b3402980020044004800b0d02004c0cf801d021a007c06d802302165b8c9ae833b26321a92011c001006e014c050401f8002002c00e810b020a04343408013033e004400f8023049206e49ae820b03c21a940008009097a091c0c781f525f2078c29840238002007400984a12ca202ca00fc1290016007408581050d02004c0cf81eb071500769ea800a8027002c340849d00260c6400080110016004c08581050d0206b407a801d0716086c000800b02721a840f580db051e38ac08c401d8002004c0048011001a03d4005810d002e006c00f86a10039007e92b81ee803b0004008800d002e187c0c7846d0a62030401a94cd019d006e00586810435005e000833e802705d400586810d4e007400b401180161a0410f400b801600440ba83f509c1004618c80010012002c03580110002002c035832500020f0400483e5001a0ffc3de89e901e9004651d8aad028e1b1419e8a9a801b00040e8400b80360034005817507a6004c1408011076e00040f381af009202b2008c001002600a4008801b0046002c0f38175001a0a0400f853100120a8c0d780d702d2089cb0180cd21ce05b400086ed0212076200fc18f0496090a009c01b001605d4008801f0496004a00fc0010036002c0ba86ab0cc200a4284800d03ce00440c7853101661b5421b80eb1eae000400480cd02da049c0cd400b80360044004802f007600dc1eb800d0046002c0198227003d00de000808d0bf1007e000802f0052002400d801113ee007c01b85f8807700040178029001a)) (q (ReplayFast.packedGroup 4 0x76c00c807d0691009e0058001008201e41148014803b007400080210c361abcb97805880431bb400ec00b002a00040c785030016000418d801c802b172c00381828003018400b802103b6075444e8001236a021c1c0801500de009c13681fd00b9009e046808304110086003800b0102022400cc007001658fc01f400b8032005c057800a8033005c41f80af0d0a0084014808b008600b401383d300324c5a016d605002d00a6010801707ea02548da8021045a005c41f80af0d0a0fd4024802707a610140ee8065177a2ed4131801707a64fac14f807502ee53fc0394027802e02bc02f806b010a3f9a010c017107e01849f58079008a1d949168059004e080200bc01700520084016803700a100b611c803700b5008601080170052011c016808880430084014c129005d008600b856b0b95007e0148020802f005c01b801e802f005c00fc033003e13cc0368054806758fc02b401f803e59b4024401f806613cc00f403386fa13cc1e7857700a60f7c01996aa811f04a40f6400780760024003962100e5005eb1f80651b2d002e005801680030004076403980160242014c00b0071007e014801e811b002c0db408b80024eca044c2a5003d01ee03d801e810f00049af408580020212026c00b0099020e00581b280fb002c41540798002) (q (ReplayFast.packedGroup 3 0x2e00b883f0002001c0ed806900c6012c0154007800e000439e8024800f00040058015002e4fac098883f00e2060400380010017063c0274007802e4fac098883f00e202bc00084b30302007c059400380f60a9c1208257003606440094001800200840478003000e0004010809501be0a140114007800e0004010818f001602040018017003a076c006801900220e0419d81b1074a0c140fe8f3504b218ec01e803523f60b14605400380ce00040058003002a58d40c785028007000c010400d800e005c0ed800b0102149c00e8643001a414a001c0030016019cb1a8001031e009c1808617000e002c0408527002e) (ReplayFast.packedGroup 2 0x4800b0002063c03f80728003002c299807b000e000404480030072003c05e40038112005c00693eb001613ec00381db00020134007800500221bf400183810061003e00b800d07ea46d4007401180f600047bf400d801600540c7803a8017005c00381db001600040c9807700d1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33918 : (runProg 6 (evenMask 217) (s33918,get4 s33918 0) p33918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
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
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h40 h60 h62 h63 h64 h76 h80 h88 h91 h99 h102 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s33918 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3737,(R (R Z7068 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z922,(R Z4608 u102 102),Z922,Z922⟩,⟨Z1639,(R Z5199 u102 102),Z1639,Z1639⟩,⟨(R u49 Z2578 49),Z6046,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z163,Z4007,(R Z7352 u64 64),Z163⟩,⟨(R u93 Z1077 93),Z4813,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5333 u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2823 103),(R (R Z6308 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z340,Z4152,(R (R (R Z7482 u16 16) u64 64) u80 80),Z340⟩,⟨Z1278,(R Z4942 u76 76),Z1278,Z1278⟩,⟨Z2238,(R Z5490 u106 106),Z2238,Z2238⟩,⟨(R u60 Z3066 60),Z6556,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z4378,(R Z7758 u64 64),(R (R Z562 u76 76) u91 91)⟩,⟨Z1450,Z5067,Z1450,Z1450⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z5675 u91 91) u102 102),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3462,(R (R Z6788 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3795,Z7164,(R u65 Z30 65)⟩,⟨Z981,(R Z4740 u76 76),Z981,Z981⟩,⟨Z1723,Z5224,Z1723,Z1723⟩,⟨(R u60 Z2645 60),Z6086,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z192 u76 76),(R Z4054 u76 76),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z192 u76 76)⟩,⟨(R Z1143 u88 88),(R (R Z4842 u91 91) u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),(R Z5366 u106 106),(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨Z2877,(R (R Z6342 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R u40 (R u24 Z369 24) 40),Z4200,(R Z7513 u99 99),(R u40 (R u24 Z369 24) 40)⟩,⟨Z1335,(R Z4968 u76 76),Z1335,Z1335⟩,⟨Z2255,(R Z5542 u102 102),Z2255,Z2255⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6596 u99 99),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4442 u106 106),Z7833,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1487 93),Z5092,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z5733 u106 106),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3546,Z6812,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,(R Z7239 u99 99),(R u65 Z63 65)⟩,⟨Z999,(R Z4761 u106 106),Z999,Z999⟩,⟨(R Z1791 u39 39),(R (R Z5251 u91 91) u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2682 49),Z6164,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z265,(R Z4083 u76 76),(R (R Z7440 u16 16) u80 80),Z265⟩,⟨Z1193,(R Z4884 u106 106),Z1193,Z1193⟩,⟨(R u40 Z2056 40),Z5420,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u62 Z2952 62),Z6396,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z460,Z4235,Z7612,Z460⟩,⟨Z1368,(R (R (R Z4995 u76 76) u91 91) u106 106),Z1368,Z1368⟩,⟨(R u45 Z2306 45),(R Z5594 u91 91),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3323,Z6676,Z3323,Z3323⟩⟩,⟨⟨(R Z720 u80 80),Z4514,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1503 29),Z5123,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2514 113),(R Z5838 u106 106),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3618,(R Z6850 u99 99),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3973 u76 76),(R (R (R Z7298 u16 16) u80 80) u99 99),(R u1 Z100 1)⟩,⟨Z1025,Z4786,Z1025,Z1025⟩,⟨Z1833,(R Z5279 u102 102),Z1833,Z1833⟩,⟨Z2773,(R (R Z6234 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z300,(R Z4108 u76 76),(R (R (R Z7458 u16 16) u80 80) u99 99),Z300⟩,⟨(R u24 Z1212 24),(R Z4921 u76 76),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2161,(R Z5450 u91 91),Z2161,Z2161⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6496,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4318,Z7715,(R (R Z511 u76 76) u106 106)⟩,⟨Z1418,(R (R Z5023 u76 76) u102 102),Z1418,Z1418⟩,⟨(R u109 Z2328 109),(R Z5634 u106 106),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3382,Z6758,Z3382,Z3382⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4554 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),Z5152,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2531 49),(R Z5996 u99 99),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3691,(R (R (R Z6937 u16 16) u80 80) u99 99),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R (R (R Z7073 u16 16) u80 80) u99 99),(R u1 Z18 1)⟩,⟨Z927,(R Z4655 u106 106),Z927,Z927⟩,⟨(R Z1655 u80 80),Z5204,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2588 49),Z6058,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z167,(R Z4016 u102 102),Z7395,Z167⟩,⟨Z1095,(R Z4817 u102 102),Z1095,Z1095⟩,⟨Z1934,Z5342,Z1934,Z1934⟩,⟨(R u40 Z2843 40),(R (R (R Z6314 u16 16) u80 80) u99 99),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4163 u106 106),(R (R Z7486 u16 16) u80 80),(R u103 Z344 103)⟩,⟨(R Z1304 u91 91),(R Z4948 u76 76),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2242,Z5515,Z2242,Z2242⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z6566 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z569,(R Z4386 u102 102),(R Z7779 u99 99),Z569⟩,⟨(R (R (R Z1464 u76 76) u91 91) u124 124),Z5074,(R (R (R Z1464 u76 76) u91 91) u124 124),(R (R (R Z1464 u76 76) u91 91) u124 124)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z5689 u91 91) u106 106),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3488,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z35,Z3813,(R (R Z7189 u16 16) u80 80),Z35⟩,⟨(R Z986 u91 91),(R Z4745 u76 76),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1736,Z5229,Z1736,Z1736⟩,⟨Z2660,Z6094,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z221 65),(R Z4060 u76 76),(R (R Z7416 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R Z1147 u88 88),Z4849,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u40 Z2043 40),Z5377,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R (R Z2891 u88 88) u104 104),Z6352,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4210,Z7525,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1345,(R Z4974 u76 76),Z1345,Z1345⟩,⟨(R u60 Z2259 60),(R Z5553 u102 102),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6636,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4454,(R Z7852 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1491 93),Z5097,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2490 49),Z5743,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3566,Z6829,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,(R Z7248 u99 99),(R u65 Z67 65)⟩,⟨Z1003,Z4769,Z1003,Z1003⟩,⟨Z1821,Z5258,Z1821,Z1821⟩,⟨(R u113 Z2719 113),Z6180,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z276,(R (R Z4088 u76 76) u102 102),(R (R (R Z7444 u16 16) u80 80) u99 99),Z276⟩,⟨(R Z1198 u88 88),(R Z4905 u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2121 109),Z5432,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2962 60),(R Z6414 u99 99),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z475,Z4258,Z7630,Z475⟩,⟨Z1376,(R Z5002 u76 76),Z1376,Z1376⟩,⟨(R u109 Z2315 109),Z5602,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3333,Z6704,Z3333,Z3333⟩⟩,⟨⟨(R Z745 u16 16),(R Z4519 u102 102),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5131 u91 91) u106 106),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2518 113),Z5954,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3633,(R Z6868 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3980,(R (R Z7305 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z1035,(R Z4790 u102 102),Z1035,Z1035⟩,⟨(R u40 Z1837 40),(R Z5293 u106 106),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R (R Z2784 u102 102) u126 126),(R Z6258 u99 99),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R Z323 u39 39),Z4126,(R (R Z7469 u16 16) u80 80),(R Z323 u39 39)⟩,⟨(R u24 Z1216 24),(R (R Z4925 u76 76) u91 91),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2198,Z5458,Z2198,Z2198⟩,⟨(R (R Z3046 u124 124) u127 127),Z6512,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z517,Z4330,Z7721,Z517⟩,⟨(R u60 Z1422 60),(R (R Z5037 u76 76) u106 106),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z5654 u91 91) u102 102),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3424,Z6766,Z3424,Z3424⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4564 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1565 29),(R Z5161 u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2551 113),Z6010,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3707,(R (R Z6942 u16 16) u80 80),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R (R Z7079 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z934,Z4680,Z934,Z934⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5212,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2602 113),(R Z6066 u99 99),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z179,Z4030,(R (R Z7401 u16 16) u80 80),Z179⟩,⟨Z1120,Z4828,Z1120,Z1120⟩,⟨Z1943,Z5347,Z1943,Z1943⟩,⟨(R u40 (R u24 Z2850 24) 40),(R (R Z6326 u16 16) u80 80),(R u40 (R u24 Z2850 24) 40),(R u40 (R u24 Z2850 24) 40)⟩⟩,⟨⟨Z353,Z4171,Z7494,Z353⟩,⟨Z1321,(R Z4955 u76 76),Z1321,Z1321⟩,⟨Z2246,(R (R Z5523 u91 91) u102 102),Z2246,Z2246⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6580 u99 99),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z579,Z4404,(R Z7788 u99 99),Z579⟩,⟨(R u29 Z1471 29),(R Z5081 u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5708 u102 102),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3496,Z6800,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3824,(R (R Z7195 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z991,Z4752,Z991,Z991⟩,⟨(R (R Z1760 u102 102) u106 106),Z5236,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2667,(R (R Z6112 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z233 65),(R Z4066 u76 76),(R (R Z7420 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R u24 Z1154 24),Z4855,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u40 Z2047 40),(R Z5385 u102 102),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u113 Z2927 113),(R Z6366 u99 99),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4216,Z7552,(R u65 Z434 65)⟩,⟨Z1349,(R Z4981 u76 76),Z1349,Z1349⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z5568 u106 106),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),Z6654,(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4486 u91 91) u106 106),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1495 93),Z5109,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2506 113),(R Z5768 u106 106),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3589,(R Z6838 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,(R Z7263 u99 99),(R u65 Z71 65)⟩,⟨(R u24 Z1007 24),Z4773,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u40 Z1825 40),Z5263,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u62 Z2736 62),Z6196,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z287,(R Z4099 u76 76),(R (R Z7449 u16 16) u80 80),Z287⟩,⟨(R u24 Z1204 24),(R (R Z4909 u76 76) u91 91),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2146,Z5437,Z2146,Z2146⟩,⟨(R (R Z2994 u124 124) u126 126),Z6428,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z483,Z4276,Z7692,Z483⟩,⟨Z1383,(R Z5007 u76 76),Z1383,Z1383⟩,⟨(R u109 Z2319 109),Z5612,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3351,(R (R Z6716 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z750,(R Z4528 u106 106),Z750,Z750⟩,⟨(R u93 Z1527 93),Z5138,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2523 49),(R (R Z5972 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3642,(R (R Z6886 u16 16) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3990,(R Z7311 u99 99),(R u65 Z125 65)⟩,⟨Z1039,Z4800,Z1039,Z1039⟩,⟨Z1860,Z5313,Z1860,Z1860⟩,⟨(R u63 Z2796 63),Z6280,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z329,Z4136,(R (R (R Z7473 u16 16) u64 64) u80 80),Z329⟩,⟨(R u24 Z1220 24),(R (R Z4930 u76 76) u106 106),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2211,(R Z5466 u106 106),Z2211,Z2211⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),Z6528,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z524,(R Z4342 u106 106),(R Z7731 u64 64),Z524⟩,⟨(R u60 Z1426 60),(R Z5047 u76 76),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2336 45),(R Z5659 u91 91),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3437,(R Z6778 u64 64),Z3437,Z3437⟩⟩,⟨⟨Z894,(R (R Z4593 u102 102) u106 106),Z894,Z894⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5178,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2555 113),Z6024,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3713,Z6956,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3769,(R Z7106 u64 64),(R u65 Z26 65)⟩,⟨Z960,(R Z4736 u76 76),Z960,Z960⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5217,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2614 113),Z6078,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z188 u76 76),Z4035,(R (R Z7406 u16 16) u80 80),(R Z188 u76 76)⟩,⟨Z1139,Z4834,Z1139,Z1139⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),(R Z5357 u91 91),(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨(R u40 (R u24 Z2859 24) 40),(R (R Z6334 u16 16) u80 80),(R u40 (R u24 Z2859 24) 40),(R u40 (R u24 Z2859 24) 40)⟩⟩,⟨⟨(R u40 Z360 40),Z4190,Z7498,(R u40 Z360 40)⟩,⟨Z1329,(R Z4960 u76 76),Z1329,Z1329⟩,⟨(R u60 Z2250 60),Z5532,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z6588 u99 99),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4426,Z7821,(R Z586 u16 16)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5088,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5719 u102 102),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3506,Z6807,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3858,(R (R Z7199 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u24 Z995 24),(R Z4756 u91 91),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1786 u39 39),Z5243,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2676 u124 124),Z6148,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z256,(R Z4077 u76 76),(R (R (R Z7435 u16 16) u80 80) u99 99),Z256⟩,⟨Z1186,Z4864,Z1186,Z1186⟩,⟨(R u40 (R Z2051 u39 39) 40),(R Z5399 u106 106),(R u40 (R Z2051 u39 39) 40),(R u40 (R Z2051 u39 39) 40)⟩,⟨Z2942,Z6382,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z447 65),(R Z4226 u106 106),Z7582,(R u65 Z447 65)⟩,⟨Z1356,(R Z4987 u76 76),Z1356,Z1356⟩,⟨(R u45 Z2297 45),(R Z5588 u91 91),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3318,Z6664,Z3318,Z3318⟩⟩,⟨⟨Z714,(R Z4493 u91 91),Z714,Z714⟩,⟨(R u93 Z1499 93),Z5117,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2510 113),(R (R Z5796 u102 102) u106 106),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3613,Z6843,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3882,(R Z7291 u64 64),(R u1 Z90 1)⟩,⟨Z1018,Z4779,Z1018,Z1018⟩,⟨(R u40 Z1829 40),Z5271,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2750,Z6216,Z2750,Z2750⟩⟩,⟨⟨(R Z296 u102 102),(R Z4103 u76 76),(R (R (R Z7454 u16 16) u80 80) u99 99),(R Z296 u102 102)⟩,⟨(R u24 Z1208 24),(R (R Z4914 u76 76) u106 106),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2157,(R Z5444 u91 91),Z2157,Z2157⟩,⟨Z2999,Z6438,Z2999,Z2999⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4288 u106 106),(R Z7700 u99 99),(R (R Z507 u76 76) u106 106)⟩,⟨Z1414,(R Z5015 u76 76),Z1414,Z1414⟩,⟨(R u109 Z2323 109),(R Z5620 u102 102),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3359,(R (R Z6749 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z773 u80 80),Z4535,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1532 93),Z5143,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2527 49),Z5980,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3651,(R (R Z6932 u16 16) u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z158,Z3998,Z7318,Z158⟩,⟨(R u29 Z1044 29),(R Z4804 u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1867 u99 99) u104 104),Z5322,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u103 Z2816 103),(R (R Z6296 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u103 Z333 103),Z4146,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u103 Z333 103)⟩,⟨(R u24 Z1226 24),(R Z4937 u76 76),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2222,(R Z5476 u102 102),Z2222,Z2222⟩,⟨(R u60 Z3056 60),Z6546,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z556,Z4354,(R Z7738 u99 99),Z556⟩,⟨Z1430,Z5062,Z1430,Z1430⟩,⟨(R u109 Z2359 109),(R Z5667 u91 91),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3455,(R (R Z6783 u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨Z907,(R Z4599 u102 102),Z907,Z907⟩,⟨(R (R Z1604 u91 91) u127 127),Z5194,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2574,Z6036,Z2574,Z2574⟩,⟨Z3719,Z6989,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,(R (R Z7069 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z923,(R Z4649 u106 106),Z923,Z923⟩,⟨Z1645,(R Z5201 u106 106),Z1645,Z1645⟩,⟨(R u49 Z2579 49),Z6048,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z164,Z4011,Z7360,Z164⟩,⟨(R u93 Z1082 93),(R Z4814 u91 91),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5334,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2832 103),(R (R Z6310 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4155 u102 102),(R (R Z7483 u16 16) u80 80),(R u103 Z341 103)⟩,⟨(R u93 Z1286 93),(R (R Z4943 u76 76) u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2239 u99 99),Z5495,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u60 Z3067 60),Z6558,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R Z563 u76 76) u91 91),Z4379,Z7760,(R (R Z563 u76 76) u91 91)⟩,⟨(R (R Z1460 u76 76) u91 91),Z5068,(R (R Z1460 u76 76) u91 91),(R (R Z1460 u76 76) u91 91)⟩,⟨(R u45 Z2386 45),(R (R Z5676 u91 91) u102 102),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3463,(R (R Z6789 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3799,(R Z7169 u64 64),(R u65 Z31 65)⟩,⟨(R Z983 u91 91),(R Z4741 u76 76),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1733,Z5225,Z1733,Z1733⟩,⟨(R u60 Z2646 60),Z6088,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R Z193 u76 76),(R Z4055 u76 76),(R (R Z7412 u16 16) u80 80),(R Z193 u76 76)⟩,⟨(R Z1144 u88 88),(R Z4843 u91 91),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5368,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R Z2888 u88 88),(R (R Z6344 u16 16) u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u40 (R u24 Z372 24) 40),Z4202,Z7516,(R u40 (R u24 Z372 24) 40)⟩,⟨Z1336,(R (R Z4970 u76 76) u102 102),Z1336,Z1336⟩,⟨(R u60 Z2256 60),(R Z5544 u106 106),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z6598 u64 64) u99 99),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4443 u106 106),Z7834,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1488 93),(R Z5093 u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z5734 u106 106),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3547,Z6813,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,Z7243,(R u65 Z64 65)⟩,⟨(R u24 Z1000 24),Z4763,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1818,(R Z5252 u91 91),Z1818,Z1818⟩,⟨(R u113 Z2708 113),(R Z6168 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z267,(R Z4084 u76 76),(R (R Z7441 u16 16) u80 80),Z267⟩,⟨(R Z1195 u88 88),(R Z4885 u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2083,Z5421,Z2083,Z2083⟩,⟨(R u62 Z2953 62),(R Z6400 u64 64),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z466,Z4239,Z7618,Z466⟩,⟨Z1369,(R (R Z4996 u76 76) u91 91),Z1369,Z1369⟩,⟨(R (R u45 Z2312 45) u61 61),Z5598,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3325,Z6680,Z3325,Z3325⟩⟩,⟨⟨(R Z721 u80 80),Z4515,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5127 u91 91),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2515 113),(R Z5839 u106 106),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3619,(R Z6851 u99 99),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3974 u76 76),(R (R Z7300 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z1029,(R Z4787 u91 91),Z1029,Z1029⟩,⟨Z1834,(R Z5280 u102 102),Z1834,Z1834⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R Z6236 u16 16) u80 80),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z308,Z4122,(R (R (R Z7459 u16 16) u80 80) u99 99),Z308⟩,⟨(R u24 Z1213 24),(R Z4922 u76 76),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2162,Z5454,Z2162,Z2162⟩,⟨(R u60 Z3009 60),(R Z6500 u99 99),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z512,(R Z4322 u91 91),Z7716,Z512⟩,⟨Z1419,(R (R Z5024 u76 76) u102 102),Z1419,Z1419⟩,⟨Z2329,Z5639,Z2329,Z2329⟩,⟨Z3384,Z6761,Z3384,Z3384⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4555 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1556 29),(R (R Z5158 u102 102) u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2532 49),Z6004,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3694,(R (R Z6939 u16 16) u80 80),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R (R Z7076 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z930,(R Z4656 u106 106),Z930,Z930⟩,⟨(R (R Z1656 u80 80) u88 88),Z5208,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2589 49),Z6060,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z173,(R Z4022 u106 106),(R Z7397 u64 64),Z173⟩,⟨(R u24 Z1107 24),(R Z4819 u106 106),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u40 Z1936 40),(R Z5343 u102 102),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u24 Z2844 24),(R (R (R Z6316 u16 16) u80 80) u99 99),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4164 u106 106),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u103 Z345 103)⟩,⟨Z1307,(R Z4952 u76 76),Z1307,Z1307⟩,⟨Z2243,Z5516,Z2243,Z2243⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6568 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z573,(R Z4388 u102 102),(R Z7782 u99 99),Z573⟩,⟨(R (R Z1465 u76 76) u124 124),Z5075,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2409 109),(R Z5693 u91 91),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3489,Z6793,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3818,(R (R Z7191 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z988 u91 91),(R Z4746 u76 76),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1737,Z5230,Z1737,Z1737⟩,⟨Z2661,Z6096,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z226 65),(R Z4061 u76 76),(R (R Z7417 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1148,(R Z4850 u102 102),Z1148,Z1148⟩,⟨(R u40 Z2044 40),Z5378,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R (R Z2892 u88 88) u104 104),Z6360,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4211,(R Z7532 u99 99),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1346,(R Z4975 u76 76),Z1346,Z1346⟩,⟨(R u60 Z2261 60),(R Z5554 u102 102),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3310,Z6640,Z3310,Z3310⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4470 u91 91),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1492 93),Z5098,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2495 49),(R (R Z5754 u102 102) u106 106),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3572,(R Z6830 u99 99),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,Z7254,(R u65 Z68 65)⟩,⟨Z1004,Z4770,Z1004,Z1004⟩,⟨Z1822,(R Z5259 u102 102),Z1822,Z1822⟩,⟨(R u113 Z2720 113),Z6182,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z281,(R (R Z4094 u76 76) u106 106),(R (R Z7446 u16 16) u80 80),Z281⟩,⟨(R Z1199 u88 88),(R Z4906 u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2122 109),Z5433,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u62 Z2964 62),(R Z6416 u99 99),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z476,Z4262,(R Z7631 u64 64),Z476⟩,⟨Z1380,(R (R Z5003 u76 76) u102 102),Z1380,Z1380⟩,⟨(R u109 Z2316 109),Z5603,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3337,(R Z6708 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R Z746 u16 16),(R Z4520 u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1508 29),(R Z5132 u91 91),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2519 113),Z5956,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3635,Z6869,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3983,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z115 65)⟩,⟨(R Z1036 u88 88),(R Z4792 u106 106),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1838,(R Z5294 u106 106),Z1838,Z1838⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z6260 u99 99),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R Z324 u39 39),Z4130,(R (R Z7470 u16 16) u80 80),(R Z324 u39 39)⟩,⟨(R u24 Z1217 24),(R Z4926 u76 76),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2199,Z5459,Z2199,Z2199⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),Z6516,(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z518,Z4332,(R Z7722 u64 64),Z518⟩,⟨(R u60 Z1423 60),(R (R Z5038 u76 76) u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2333 45),(R (R Z5656 u91 91) u106 106),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3427,(R Z6770 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4567,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5172 u106 106),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2552 113),Z6012,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3708,(R (R Z6943 u16 16) u80 80),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,(R (R Z7080 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z936,(R Z4733 u76 76),Z936,Z936⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5213 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2603 113),(R Z6068 u99 99),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z180,Z4031,(R (R (R Z7402 u16 16) u80 80) u99 99),Z180⟩,⟨Z1127,(R Z4829 u102 102),Z1127,Z1127⟩,⟨Z1949,(R Z5352 u91 91),Z1949,Z1949⟩,⟨(R u40 Z2852 40),(R (R Z6328 u16 16) u80 80),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u24 Z356 24),Z4174,Z7495,(R u24 Z356 24)⟩,⟨Z1322,(R Z4956 u76 76),Z1322,Z1322⟩,⟨Z2247,(R Z5526 u91 91),Z2247,Z2247⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6582 u99 99),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z580,Z4406,Z7818,Z580⟩,⟨(R u29 Z1473 29),Z5082,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2421 109),(R Z5710 u106 106),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3498,Z6801,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3825,(R (R Z7196 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z992,Z4753,Z992,Z992⟩,⟨(R Z1761 u102 102),Z5237,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2670,Z6128,Z2670,Z2670⟩⟩,⟨⟨Z244,(R Z4070 u76 76),(R (R Z7421 u16 16) u80 80),Z244⟩,⟨(R u24 Z1155 24),(R Z4859 u102 102),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u40 Z2048 40),(R Z5386 u102 102),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u113 Z2928 113),(R Z6368 u99 99),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4218 u102 102),Z7564,(R u65 Z440 65)⟩,⟨Z1353,(R (R Z4982 u76 76) u102 102),Z1353,Z1353⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z5572,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R (R Z3314 u126 126) u127 127),Z6656,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4487 u91 91) u106 106),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1496 93),Z5110,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2507 113),(R Z5769 u106 106),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3591,(R Z6839 u99 99),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z87,Z3879,Z7275,Z87⟩,⟨(R u24 Z1008 24),Z4774,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1826,Z5264,Z1826,Z1826⟩,⟨(R u62 Z2742 62),(R Z6198 u99 99),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z290,(R Z4100 u76 76),(R (R Z7450 u16 16) u80 80),Z290⟩,⟨(R u24 Z1205 24),(R Z4910 u76 76),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2150,Z5438,Z2150,Z2150⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z6430,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z491,(R Z4277 u102 102),Z7694,Z491⟩,⟨Z1384,(R Z5008 u76 76),Z1384,Z1384⟩,⟨(R u109 Z2320 109),Z5613,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3352,Z6720,Z3352,Z3352⟩⟩,⟨⟨Z767,Z4530,Z767,Z767⟩,⟨(R u93 Z1528 93),(R Z5139 u102 102),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2524 49),Z5974,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3644,(R (R Z6902 u16 16) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3992,Z7313,(R u65 Z126 65)⟩,⟨(R Z1040 u88 88),(R Z4801 u91 91),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1864,Z5316,Z1864,Z1864⟩,⟨(R u63 Z2802 63),Z6284,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u103 Z330 103),Z4138,(R (R Z7474 u16 16) u80 80),(R u103 Z330 103)⟩,⟨(R u24 Z1221 24),(R Z4931 u76 76),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2212,Z5468,Z2212,Z2212⟩,⟨(R (R Z3051 u91 91) u127 127),(R Z6532 u64 64),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨Z531,(R Z4343 u106 106),(R Z7734 u99 99),Z531⟩,⟨Z1427,Z5058,Z1427,Z1427⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z5663 u91 91) u102 102),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3451,(R (R Z6779 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨Z904,(R (R Z4594 u102 102) u106 106),Z904,Z904⟩,⟨(R u93 Z1581 93),Z5179,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2556 113),(R Z6028 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3715,Z6965,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3773,Z7123,(R u65 Z27 65)⟩,⟨Z962,(R Z4737 u76 76),Z962,Z962⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5218,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2616 113),Z6080,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z189 u76 76),Z4036,(R (R Z7407 u16 16) u80 80),(R Z189 u76 76)⟩,⟨Z1140,(R Z4838 u91 91),Z1140,Z1140⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),(R Z5358 u91 91),(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨Z2867,(R (R Z6336 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u40 (R u24 Z363 24) 40),Z4194,Z7499,(R u40 (R u24 Z363 24) 40)⟩,⟨Z1330,(R Z4961 u76 76),Z1330,Z1330⟩,⟨(R u60 Z2252 60),(R Z5533 u102 102),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z6590 u99 99),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4430,Z7823,(R Z588 u16 16)⟩,⟨(R u93 Z1484 93),Z5089,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2467,(R Z5720 u102 102),Z2467,Z2467⟩,⟨Z3521,Z6808,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3859,(R (R Z7200 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u24 Z996 24),Z4757,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1787 u39 39),(R Z5247 u91 91),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2678 u124 124),Z6150,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z261,(R Z4078 u76 76),(R (R Z7437 u16 16) u80 80),Z261⟩,⟨Z1190,(R (R Z4869 u102 102) u106 106),Z1190,Z1190⟩,⟨(R u40 (R Z2052 u39 39) 40),Z5403,(R u40 (R Z2052 u39 39) 40),(R u40 (R Z2052 u39 39) 40)⟩,⟨Z2946,Z6384,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z452 65),(R Z4227 u106 106),Z7583,(R u65 Z452 65)⟩,⟨Z1357,(R (R Z4991 u76 76) u91 91),Z1357,Z1357⟩,⟨(R u45 Z2298 45),(R (R Z5589 u91 91) u102 102),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3319,Z6668,Z3319,Z3319⟩⟩,⟨⟨Z715,(R Z4495 u91 91),Z715,Z715⟩,⟨Z1500,(R Z5118 u102 102),Z1500,Z1500⟩,⟨(R u113 Z2511 113),(R (R Z5797 u102 102) u106 106),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3614,Z6845,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3883,(R (R Z7293 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z1019,Z4780,Z1019,Z1019⟩,⟨(R u40 Z1830 40),Z5272,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u62 Z2754 62),Z6220,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4104 u76 76),(R (R (R Z7455 u16 16) u80 80) u99 99),(R Z297 u102 102)⟩,⟨(R u24 Z1209 24),(R Z4915 u76 76),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2158,(R (R Z5445 u91 91) u102 102),Z2158,Z2158⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6440,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4296,(R Z7702 u99 99),(R (R Z508 u76 76) u106 106)⟩,⟨Z1415,(R Z5016 u76 76),Z1415,Z1415⟩,⟨(R u109 Z2324 109),(R Z5621 u102 102),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3366,Z6753,Z3366,Z3366⟩⟩,⟨⟨(R Z774 u80 80),Z4536,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1534 93),Z5144,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2528 49),Z5988,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3675,(R (R Z6933 u16 16) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z159,(R Z4002 u91 91),(R Z7323 u99 99),Z159⟩,⟨Z1065,(R Z4806 u106 106),Z1065,Z1065⟩,⟨(R (R Z1869 u99 99) u104 104),Z5323,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2817,(R (R Z6298 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z334,Z4147,(R (R Z7479 u16 16) u80 80),Z334⟩,⟨(R u24 Z1227 24),(R Z4939 u76 76),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2225,(R Z5477 u102 102),Z2225,Z2225⟩,⟨(R u60 Z3060 60),Z6548,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4355,(R Z7739 u99 99),(R (R Z559 u76 76) u91 91)⟩,⟨(R u60 Z1431 60),Z5063,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R (R (R Z2381 u102 102) u106 106) u126 126),(R Z5668 u91 91),(R (R (R Z2381 u102 102) u106 106) u126 126),(R (R (R Z2381 u102 102) u106 106) u126 126)⟩,⟨Z3456,(R (R (R Z6784 u16 16) u80 80) u99 99),Z3456,Z3456⟩⟩,⟨⟨Z908,(R Z4600 u102 102),Z908,Z908⟩,⟨Z1606,(R Z5196 u91 91),Z1606,Z1606⟩,⟨Z2575,Z6038,Z2575,Z2575⟩,⟨Z3722,(R Z7003 u99 99),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3741,(R (R Z7071 u16 16) u80 80),(R u1 Z6 1)⟩,⟨Z925,(R Z4651 u106 106),Z925,Z925⟩,⟨(R (R Z1653 u80 80) u88 88),Z5202,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2586 49),Z6050,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z165,Z4012,(R Z7382 u64 64),Z165⟩,⟨(R u93 Z1083 93),Z4815,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1917 109),Z5335,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2835 u127 127),(R (R Z6312 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4156 u102 102),(R (R Z7484 u16 16) u80 80),(R u103 Z342 103)⟩,⟨(R u93 Z1287 93),(R (R Z4945 u76 76) u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2240 u99 99),Z5499,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u60 Z3068 60),Z6560,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z567,Z4382,(R Z7768 u64 64),Z567⟩,⟨(R (R (R Z1462 u76 76) u91 91) u124 124),Z5069,(R (R (R Z1462 u76 76) u91 91) u124 124),(R (R (R Z1462 u76 76) u91 91) u124 124)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z5687 u91 91) u106 106),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3465,(R (R Z6790 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3800,(R (R Z7173 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z984 u91 91),(R (R Z4742 u76 76) u102 102),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1734,(R Z5226 u102 102),Z1734,Z1734⟩,⟨(R u60 Z2648 60),Z6090,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4056 u76 76),(R (R Z7413 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R Z1145 u88 88),(R Z4844 u91 91),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u40 Z2041 40),(R Z5373 u102 102),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z380,(R Z4206 u91 91),Z7519,Z380⟩,⟨Z1337,(R (R Z4972 u76 76) u106 106),Z1337,Z1337⟩,⟨Z2257,Z5546,Z2257,Z2257⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z6600 u64 64) u99 99),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4450,Z7840,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1489 93),(R Z5095 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z5738,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3561,Z6815,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,Z7245,(R u65 Z65 65)⟩,⟨(R u24 Z1001 24),Z4764,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u40 Z1819 40),(R Z5253 u91 91),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2713 113),(R (R Z6174 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z270,(R (R Z4085 u76 76) u102 102),(R (R Z7442 u16 16) u80 80),Z270⟩,⟨(R Z1196 u88 88),Z4894,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2084 45),Z5425,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u62 (R u60 Z2958 60) 62),Z6408,(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z471,Z4254,(R Z7622 u64 64),Z471⟩,⟨Z1370,(R (R Z4997 u76 76) u91 91),Z1370,Z1370⟩,⟨(R u109 Z2313 109),(R Z5599 u102 102),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3328,Z6692,Z3328,Z3328⟩⟩,⟨⟨Z722,Z4516,Z722,Z722⟩,⟨(R u29 Z1505 29),(R Z5128 u91 91),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2516 113),(R Z5843 u106 106),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3620,(R Z6853 u99 99),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3975 u76 76),(R (R Z7302 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z1030,Z4788,Z1030,Z1030⟩,⟨(R u40 Z1835 40),(R Z5281 u102 102),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R Z2782 u126 126),Z6242,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z314,Z4123,(R (R (R (R Z7460 u16 16) u64 64) u80 80) u99 99),Z314⟩,⟨(R u24 Z1214 24),(R Z4923 u76 76),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2189,(R Z5455 u102 102),Z2189,Z2189⟩,⟨(R u63 Z3012 63),Z6508,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z513,Z4326,(R Z7717 u64 64),Z513⟩,⟨(R u60 Z1420 60),(R (R Z5025 u76 76) u102 102),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2330 45),Z5643,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3385,(R Z6763 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4556 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5159 u102 102),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2549 113),Z6006,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3701,(R (R Z6940 u16 16) u80 80),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R (R Z7077 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z932,(R Z4659 u106 106),Z932,Z932⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5210 u91 91),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2590 49),Z6062,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z174,(R Z4023 u106 106),(R (R Z7398 u16 16) u80 80),Z174⟩,⟨(R u24 Z1108 24),(R Z4826 u91 91),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u40 Z1937 40),(R Z5345 u106 106),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u40 Z2846 40),(R (R Z6322 u16 16) u80 80),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u103 Z346 103),Z4167,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u103 Z346 103)⟩,⟨Z1310,(R Z4953 u76 76),Z1310,Z1310⟩,⟨Z2244,(R Z5521 u91 91),Z2244,Z2244⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z6576 u99 99),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z574,(R Z4394 u106 106),(R Z7784 u99 99),Z574⟩,⟨(R u29 Z1468 29),Z5077,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5694 u91 91),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3491,Z6795,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3821,(R (R Z7192 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z989,(R Z4747 u76 76),Z989,Z989⟩,⟨Z1754,Z5231,Z1754,Z1754⟩,⟨Z2664,(R Z6098 u64 64),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z227 65),(R Z4062 u76 76),(R (R Z7418 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R u24 Z1149 24),(R Z4852 u106 106),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u40 Z2045 40),(R (R Z5383 u102 102) u106 106),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u49 Z2895 49),Z6362,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4212,(R Z7533 u99 99),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1347,(R (R Z4979 u76 76) u91 91),Z1347,Z1347⟩,⟨(R u60 Z2262 60),(R Z5566 u106 106),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),Z6644,(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4471 u91 91),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1493 93),(R Z5103 u91 91),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2498 49),(R Z5756 u102 102),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3574,Z6833,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,(R Z7259 u99 99),(R u65 Z69 65)⟩,⟨Z1005,Z4771,Z1005,Z1005⟩,⟨(R u40 Z1823 40),(R Z5261 u106 106),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2731,Z6192,Z2731,Z2731⟩⟩,⟨⟨Z284,(R (R Z4095 u76 76) u106 106),(R (R Z7447 u16 16) u80 80),Z284⟩,⟨(R u24 Z1202 24),(R Z4907 u76 76),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u109 Z2128 109),(R Z5434 u102 102),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u62 Z2965 62),Z6424,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z477,(R Z4266 u91 91),(R Z7632 u64 64),Z477⟩,⟨Z1381,(R (R Z5005 u76 76) u106 106),Z1381,Z1381⟩,⟨(R u109 Z2317 109),(R Z5608 u102 102),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3339,(R Z6709 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R Z747 u16 16),(R Z4526 u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5133 u91 91),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2521 113),Z5964,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3639,Z6871,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3984,Z7309,(R u65 Z116 65)⟩,⟨(R Z1037 u88 88),Z4795,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1858,Z5299,Z1858,Z1858⟩,⟨(R (R Z2786 u102 102) u126 126),Z6270,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R Z325 u39 39),Z4134,(R (R Z7471 u16 16) u80 80),(R Z325 u39 39)⟩,⟨(R u24 Z1218 24),(R Z4927 u76 76),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2209,Z5460,Z2209,Z2209⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),Z6520,(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z519,(R Z4334 u102 102),Z7724,Z519⟩,⟨Z1424,(R Z5042 u76 76),Z1424,Z1424⟩,⟨(R u45 Z2334 45),(R Z5657 u91 91),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3433,Z6776,Z3433,Z3433⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4568,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1567 29),(R Z5173 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2553 113),Z6016,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3710,(R (R Z6944 u16 16) u80 80),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3765,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u65 Z24 65)⟩,⟨Z941,(R Z4734 u76 76),Z941,Z941⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5215 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2605 113),Z6074,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z183,Z4033,(R (R Z7404 u16 16) u80 80),Z183⟩,⟨Z1128,(R Z4831 u106 106),Z1128,Z1128⟩,⟨(R u103 Z2019 103),(R Z5353 u91 91),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u24 Z2853 24),(R (R Z6330 u16 16) u80 80),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u40 Z357 40),Z4175,Z7496,(R u40 Z357 40)⟩,⟨Z1323,(R (R Z4957 u76 76) u102 102),Z1323,Z1323⟩,⟨(R u60 Z2248 60),(R Z5527 u91 91),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z6584 u99 99),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z581,Z4408,Z7819,Z581⟩,⟨(R u29 Z1475 29),Z5083,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5712,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3501,Z6803,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R (R Z7197 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z993,Z4754,Z993,Z993⟩,⟨(R Z1762 u106 106),(R Z5240 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2673,(R Z6134 u99 99),Z2673,Z2673⟩⟩,⟨⟨Z247,(R (R Z4074 u76 76) u91 91),(R (R (R Z7422 u16 16) u64 64) u80 80),Z247⟩,⟨(R u24 Z1158 24),(R Z4861 u106 106),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u40 Z2049 40),(R Z5397 u106 106),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u113 Z2934 113),Z6378,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4219 u102 102),(R Z7565 u64 64),(R u65 Z441 65)⟩,⟨Z1354,(R (R Z4984 u76 76) u106 106),Z1354,Z1354⟩,⟨(R (R Z2293 u76 76) u124 124),Z5577,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R (R Z3315 u124 124) u127 127),Z6658,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4491 u91 91),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1497 93),(R Z5115 u91 91),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2508 113),(R Z5770 u106 106),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3595,Z6841,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3880,(R Z7277 u64 64),Z88⟩,⟨Z1009,(R Z4775 u102 102),Z1009,Z1009⟩,⟨Z1827,(R Z5268 u102 102),Z1827,Z1827⟩,⟨(R u62 Z2748 62),Z6210,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z294,(R Z4101 u76 76),(R (R Z7451 u16 16) u80 80),Z294⟩,⟨(R u24 Z1206 24),(R Z4911 u76 76),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2151,Z5439,Z2151,Z2151⟩,⟨(R (R Z2996 u106 106) u124 124),Z6432,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z502,(R Z4280 u102 102),(R Z7696 u64 64),Z502⟩,⟨Z1385,(R (R Z5012 u76 76) u102 102),Z1385,Z1385⟩,⟨(R u109 Z2321 109),(R (R Z5618 u102 102) u106 106),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3353,(R Z6730 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R Z771 u80 80),Z4531,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1529 93),(R Z5141 u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2525 49),Z5976,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3645,(R (R Z6917 u16 16) u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3994,Z7314,(R u65 Z128 65)⟩,⟨(R Z1041 u88 88),Z4802,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R Z1865 u99 99) u104 104),Z5317,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R u63 Z2805 63),Z6288,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z331,(R Z4142 u91 91),(R (R Z7476 u16 16) u80 80),Z331⟩,⟨(R u24 Z1223 24),(R Z4932 u76 76),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2215,(R (R Z5474 u102 102) u106 106),Z2215,Z2215⟩,⟨(R u60 Z3054 60),(R Z6534 u99 99),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z536,Z4350,(R Z7735 u99 99),Z536⟩,⟨(R u60 Z1428 60),Z5060,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2338 45),(R (R Z5665 u91 91) u106 106),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3452,(R (R Z6780 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨Z905,(R (R Z4595 u102 102) u106 106),Z905,Z905⟩,⟨(R u93 Z1582 93),Z5183,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2557 113),Z6032,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3716,Z6982,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3793,Z7125,(R u65 Z28 65)⟩,⟨Z968,(R Z4738 u76 76),Z968,Z968⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5222,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2626 u99 99),Z6082,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z190,(R Z4050 u76 76),(R (R Z7408 u16 16) u80 80),Z190⟩,⟨Z1141,(R Z4839 u91 91),Z1141,Z1141⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),Z5363,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨Z2868,(R (R Z6338 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u24 Z365 24),Z4195,(R Z7500 u64 64),(R u24 Z365 24)⟩,⟨Z1332,(R Z4962 u76 76),Z1332,Z1332⟩,⟨Z2253,(R Z5535 u106 106),Z2253,Z2253⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z6592 u99 99),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4434 u102 102),Z7830,(R Z590 u16 16)⟩,⟨(R u93 Z1485 93),(R Z5090 u91 91),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2473,(R Z5721 u102 102),Z2473,Z2473⟩,⟨Z3531,(R Z6809 u99 99),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u1 Z45 1)⟩,⟨Z997,Z4758,Z997,Z997⟩,⟨(R Z1788 u39 39),(R Z5248 u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2679 u124 124),Z6156,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z262,(R Z4079 u76 76),(R (R Z7438 u16 16) u80 80),Z262⟩,⟨Z1191,(R Z4871 u102 102),Z1191,Z1191⟩,⟨(R u40 (R Z2053 u39 39) 40),Z5404,(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,⟨(R u62 (R u60 Z2947 60) 62),Z6388,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z455,Z4231,Z7591,Z455⟩,⟨Z1358,(R (R Z4992 u76 76) u91 91),Z1358,Z1358⟩,⟨(R u45 Z2302 45),(R (R Z5591 u91 91) u106 106),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3320,(R Z6672 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R Z718 u80 80),(R Z4496 u91 91),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1501 29),(R Z5120 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2512 113),(R (R Z5798 u102 102) u106 106),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3615,(R Z6847 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,(R (R Z7294 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z1023,Z4784,Z1023,Z1023⟩,⟨(R u40 Z1831 40),Z5273,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2757,Z6224,Z2757,Z2757⟩⟩,⟨⟨(R Z298 u102 102),(R Z4106 u76 76),(R (R (R Z7456 u16 16) u80 80) u99 99),(R Z298 u102 102)⟩,⟨(R u24 Z1210 24),(R Z4916 u76 76),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2159,(R Z5448 u91 91),Z2159,Z2159⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6444,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4314,(R (R Z7704 u64 64) u99 99),(R (R Z509 u76 76) u106 106)⟩,⟨Z1416,(R Z5017 u76 76),Z1416,Z1416⟩,⟨(R u109 Z2325 109),(R Z5632 u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3368,Z6754,Z3368,Z3368⟩⟩,⟨⟨Z776,Z4538,Z776,Z776⟩,⟨Z1553,(R Z5148 u102 102),Z1553,Z1553⟩,⟨(R u49 Z2529 49),Z5990,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3689,(R (R Z6935 u16 16) u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z160,(R Z4003 u91 91),Z7330,Z160⟩,⟨(R u93 Z1070 93),Z4808,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1870 u104 104),Z5329,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u103 Z2819 103),(R (R Z6300 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u103 Z335 103),Z4150,(R (R Z7480 u16 16) u80 80),(R u103 Z335 103)⟩,⟨Z1254,(R (R Z4940 u76 76) u91 91),Z1254,Z1254⟩,⟨(R Z2236 u99 99),(R Z5488 u106 106),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u60 Z3061 60),Z6550,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z560 u76 76),Z4370,Z7748,(R Z560 u76 76)⟩,⟨(R u60 Z1432 60),(R Z5064 u102 102),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2382,(R (R (R Z5673 u91 91) u102 102) u106 106),Z2382,Z2382⟩,⟨Z3458,(R (R Z6786 u16 16) u80 80),Z3458,Z3458⟩⟩,⟨⟨Z920,(R Z4603 u102 102),Z920,Z920⟩,⟨(R u24 Z1617 24),Z5197,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2576 49),(R (R Z6042 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3733,Z7028,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,(R (R Z7072 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z926,(R Z4652 u106 106),Z926,Z926⟩,⟨(R Z1654 u88 88),Z5203,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2587 49),Z6052,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z166,(R Z4014 u102 102),Z7388,Z166⟩,⟨Z1091,Z4816,Z1091,Z1091⟩,⟨(R u40 Z1925 40),Z5341,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2840,(R (R (R Z6313 u16 16) u80 80) u99 99),Z2840,Z2840⟩⟩,⟨⟨Z343,(R Z4162 u106 106),(R (R (R Z7485 u16 16) u64 64) u80 80),Z343⟩,⟨(R u93 Z1299 93),(R Z4947 u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2241 u99 99),(R Z5514 u106 106),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u60 Z3072 60),Z6564,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z568,Z4384,(R Z7776 u99 99),Z568⟩,⟨(R (R (R Z1463 u76 76) u91 91) u124 124),Z5073,(R (R (R Z1463 u76 76) u91 91) u124 124),(R (R (R Z1463 u76 76) u91 91) u124 124)⟩,⟨(R u45 Z2395 45),(R (R Z5688 u91 91) u106 106),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3467,(R (R Z6791 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3811,(R (R Z7188 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z985,(R (R Z4744 u76 76) u106 106),Z985,Z985⟩,⟨Z1735,(R Z5228 u106 106),Z1735,Z1735⟩,⟨Z2651,Z6092,Z2651,Z2651⟩⟩,⟨⟨Z218,(R Z4058 u76 76),(R (R (R Z7414 u16 16) u80 80) u99 99),Z218⟩,⟨Z1146,(R Z4845 u91 91),Z1146,Z1146⟩,⟨(R u40 Z2042 40),(R Z5375 u106 106),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6350,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4207 u91 91),(R Z7522 u99 99),(R (R Z400 u80 80) u88 88)⟩,⟨Z1344,(R Z4973 u76 76),Z1344,Z1344⟩,⟨(R u60 Z2258 60),(R (R Z5552 u102 102) u106 106),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6632,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4451,Z7849,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1490 93),Z5096,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z5739,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3564,(R Z6817 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,(R Z7247 u64 64),(R u65 Z66 65)⟩,⟨(R u24 Z1002 24),Z4768,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1820,(R Z5254 u91 91),Z1820,Z1820⟩,⟨(R u113 Z2714 113),Z6178,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z275,(R (R Z4087 u76 76) u102 102),(R (R (R Z7443 u16 16) u64 64) u80 80),Z275⟩,⟨(R Z1197 u88 88),(R Z4904 u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2107,Z5426,Z2107,Z2107⟩,⟨(R u62 (R u60 Z2959 60) 62),Z6412,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z472,Z4256,(R Z7629 u64 64),Z472⟩,⟨Z1375,(R (R Z4998 u76 76) u91 91),Z1375,Z1375⟩,⟨(R u109 Z2314 109),(R Z5601 u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3331,Z6696,Z3331,Z3331⟩⟩,⟨⟨Z724,(R Z4518 u102 102),Z724,Z724⟩,⟨(R u29 Z1506 29),(R (R Z5129 u91 91) u102 102),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2517 113),Z5853,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3632,Z6863,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3979,(R (R Z7303 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z1031,Z4789,Z1031,Z1031⟩,⟨(R u40 Z1836 40),(R Z5292 u106 106),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R Z2783 u102 102),Z6256,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z317,Z4124,(R (R Z7468 u16 16) u80 80),Z317⟩,⟨(R u24 Z1215 24),(R Z4924 u76 76),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2197,(R Z5457 u106 106),Z2197,Z2197⟩,⟨(R u63 Z3018 63),Z6510,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z515,Z4327,Z7720,Z515⟩,⟨Z1421,(R (R Z5036 u76 76) u106 106),Z1421,Z1421⟩,⟨(R u45 Z2331 45),(R Z5653 u91 91),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3417,(R (R Z6764 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4563 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),(R Z5160 u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2550 113),Z6008,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3706,(R (R Z6941 u16 16) u80 80),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R (R Z7078 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z933,Z4675,Z933,Z933⟩,⟨(R (R Z1658 u80 80) u88 88),Z5211,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2591 49),Z6064,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z177,Z4029,(R (R Z7400 u16 16) u80 80),Z177⟩,⟨(R u24 Z1111 24),Z4827,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u40 Z1940 40),Z5346,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u24 Z2847 24),(R (R Z6324 u16 16) u80 80),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z347,Z4170,Z7490,Z347⟩,⟨Z1316,(R (R Z4954 u76 76) u91 91),Z1316,Z1316⟩,⟨(R u60 Z2245 60),(R Z5522 u91 91),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6578 u99 99),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z575,Z4402,(R Z7785 u99 99),Z575⟩,⟨(R u29 Z1469 29),(R Z5079 u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2412 109),(R Z5698 u91 91),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3495,Z6799,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R (R (R Z7193 u16 16) u80 80) u99 99),(R u1 Z38 1)⟩,⟨(R u24 Z990 24),Z4751,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5235 u91 91),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2666,(R (R Z6110 u16 16) u80 80),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z232 65),(R Z4065 u76 76),(R (R Z7419 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R u24 Z1152 24),Z4854,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u40 Z2046 40),(R Z5384 u102 102),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u113 Z2921 113),Z6364,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4215,Z7546,(R u1 Z408 1)⟩,⟨Z1348,(R Z4980 u76 76),Z1348,Z1348⟩,⟨Z2273,(R Z5567 u106 106),Z2273,Z2273⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),Z6648,(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z671,(R Z4476 u91 91),Z671,Z671⟩,⟨(R u93 Z1494 93),(R Z5108 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2505 49),(R Z5757 u102 102),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3575,Z6837,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3877,(R Z7262 u99 99),(R u65 Z70 65)⟩,⟨(R u24 Z1006 24),(R Z4772 u91 91),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u40 Z1824 40),Z5262,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2734,Z6194,Z2734,Z2734⟩⟩,⟨⟨Z285,(R (R Z4096 u76 76) u106 106),(R (R Z7448 u16 16) u80 80),Z285⟩,⟨(R u24 Z1203 24),(R Z4908 u76 76),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2133 u106 106),(R Z5436 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z6426,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z478,Z4270,Z7691,Z478⟩,⟨Z1382,(R Z5006 u76 76),Z1382,Z1382⟩,⟨(R u109 Z2318 109),(R Z5610 u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3341,(R Z6712 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R Z748 u16 16),(R Z4527 u106 106),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5134 u91 91),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2522,(R (R Z5970 u16 16) u80 80),Z2522,Z2522⟩,⟨Z3641,(R Z6873 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3986,Z7310,(R u65 Z117 65)⟩,⟨(R Z1038 u88 88),Z4799,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1859,Z5303,Z1859,Z1859⟩,⟨Z2787,Z6276,Z2787,Z2787⟩⟩,⟨⟨Z328,Z4135,(R (R Z7472 u16 16) u80 80),Z328⟩,⟨(R u24 Z1219 24),(R (R Z4928 u76 76) u102 102),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2210,(R Z5464 u102 102),Z2210,Z2210⟩,⟨(R (R Z3049 u91 91) u124 124),Z6524,(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨Z522,(R Z4336 u102 102),Z7730,Z522⟩,⟨Z1425,(R Z5043 u76 76),Z1425,Z1425⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z5658 u91 91),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3434,Z6777,Z3434,Z3434⟩⟩,⟨⟨Z883,Z4575,Z883,Z883⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5174 u106 106),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2554 113),Z6020,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3712,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3767,Z7084,(R u65 Z25 65)⟩,⟨Z959,(R Z4735 u76 76),Z959,Z959⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5216,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2612 113),Z6076,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z186,Z4034,(R (R Z7405 u16 16) u80 80),Z186⟩,⟨Z1131,Z4833,Z1131,Z1131⟩,⟨(R u103 Z2023 103),(R (R Z5354 u91 91) u102 102),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u40 (R u24 Z2856 24) 40),(R (R Z6332 u16 16) u80 80),(R u40 (R u24 Z2856 24) 40),(R u40 (R u24 Z2856 24) 40)⟩⟩,⟨⟨(R u24 Z359 24),Z4176,Z7497,(R u24 Z359 24)⟩,⟨Z1327,(R (R Z4959 u76 76) u106 106),Z1327,Z1327⟩,⟨Z2249,(R Z5528 u91 91),Z2249,Z2249⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z6586 u99 99),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z585,(R Z4422 u91 91),Z7820,Z585⟩,⟨(R u29 Z1477 29),Z5084,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2435,(R (R Z5718 u102 102) u106 106),Z2435,Z2435⟩,⟨Z3505,(R Z6805 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R (R Z7198 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u24 Z994 24),Z4755,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5242,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2675 u124 124),Z6146,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z255,(R (R Z4075 u76 76) u91 91),(R (R Z7434 u16 16) u80 80),Z255⟩,⟨Z1161,Z4863,Z1161,Z1161⟩,⟨(R u40 Z2050 40),(R Z5398 u106 106),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u113 Z2939 113),Z6380,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4220 u102 102),(R Z7566 u64 64),(R u65 Z446 65)⟩,⟨Z1355,(R Z4986 u76 76),Z1355,Z1355⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z5587 u91 91),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3317,Z6660,Z3317,Z3317⟩⟩,⟨⟨Z696,(R Z4492 u91 91),Z696,Z696⟩,⟨(R u93 Z1498 93),Z5116,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2509 113),Z5779,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3596,Z6842,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3881,Z7284,(R u1 Z89 1)⟩,⟨Z1017,(R Z4777 u106 106),Z1017,Z1017⟩,⟨Z1828,(R Z5270 u106 106),Z1828,Z1828⟩,⟨(R u62 Z2749 62),Z6212,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4102 u76 76),(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z295 u102 102)⟩,⟨(R u24 Z1207 24),(R (R Z4912 u76 76) u102 102),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2156,(R Z5443 u91 91),Z2156,Z2156⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z6434,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4286 u106 106),(R Z7699 u99 99),(R Z506 u76 76)⟩,⟨Z1413,(R (R Z5014 u76 76) u106 106),Z1413,Z1413⟩,⟨(R u109 Z2322 109),(R Z5619 u102 102),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3357,(R (R Z6733 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R Z772 u80 80),Z4534,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1531 93),Z5142,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2526 49),Z5978,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3649,Z6918,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z141,Z3996,Z7317,Z141⟩,⟨Z1042,Z4803,Z1042,Z1042⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5318 u102 102),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R Z2810 u39 39),(R (R Z6294 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z332,(R Z4143 u91 91),(R (R Z7477 u16 16) u80 80),Z332⟩,⟨(R u24 Z1224 24),(R Z4933 u76 76),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2219,(R Z5475 u102 102),Z2219,Z2219⟩,⟨(R u60 Z3055 60),(R Z6536 u99 99),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z551,Z4351,(R Z7736 u99 99),Z551⟩,⟨(R u60 Z1429 60),(R Z5061 u91 91),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z5666 u91 91),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3454,(R (R Z6782 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨Z906,(R (R Z4596 u102 102) u106 106),Z906,Z906⟩,⟨(R u93 Z1593 93),Z5193,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2558 113),Z6034,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3718,Z6987,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3794,Z7158,(R u65 Z29 65)⟩,⟨Z969,(R (R Z4739 u76 76) u91 91),Z969,Z969⟩,⟨Z1712,(R Z5223 u91 91),Z1712,Z1712⟩,⟨Z2628,Z6084,Z2628,Z2628⟩⟩,⟨⟨(R Z191 u76 76),(R Z4051 u76 76),(R (R Z7409 u16 16) u80 80),(R Z191 u76 76)⟩,⟨(R Z1142 u88 88),(R (R Z4840 u91 91) u102 102),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5364 u102 102),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2871,(R (R Z6340 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R u40 Z366 40),Z4198,Z7512,(R u40 Z366 40)⟩,⟨Z1333,(R (R Z4967 u76 76) u91 91),Z1333,Z1333⟩,⟨(R u60 Z2254 60),Z5537,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u63 Z3229 63),(R Z6594 u99 99),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4436 u102 102),(R Z7832 u64 64),(R Z591 u16 16)⟩,⟨(R u93 Z1486 93),Z5091,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2482 u104 104),(R Z5732 u106 106),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3545,Z6811,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,Z7238,(R u65 Z62 65)⟩,⟨Z998,(R Z4759 u102 102),Z998,Z998⟩,⟨Z1789,(R (R Z5249 u91 91) u102 102),Z1789,Z1789⟩,⟨(R Z2680 u124 124),Z6158,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z263,(R Z4080 u76 76),(R (R Z7439 u16 16) u80 80),Z263⟩,⟨Z1192,(R Z4872 u102 102),Z1192,Z1192⟩,⟨(R u40 (R Z2055 u39 39) 40),Z5408,(R u40 (R Z2055 u39 39) 40),(R u40 (R Z2055 u39 39) 40)⟩,⟨(R u60 Z2949 60),Z6392,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z459,Z4232,(R Z7601 u99 99),Z459⟩,⟨Z1359,(R (R (R Z4993 u76 76) u91 91) u102 102),Z1359,Z1359⟩,⟨(R u45 Z2305 45),(R Z5593 u91 91),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3321,Z6674,Z3321,Z3321⟩⟩,⟨⟨(R Z719 u80 80),(R Z4498 u91 91),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1502 29),Z5122,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2513 113),(R Z5807 u102 102),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3616,(R Z6849 u99 99),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3886,(R (R Z7296 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z1024,Z4785,Z1024,Z1024⟩,⟨Z1832,(R (R Z5278 u102 102) u106 106),Z1832,Z1832⟩,⟨Z2764,Z6228,Z2764,Z2764⟩⟩,⟨⟨(R Z299 u102 102),(R Z4107 u76 76),(R (R (R Z7457 u16 16) u80 80) u99 99),(R Z299 u102 102)⟩,⟨(R u24 Z1211 24),(R Z4917 u76 76),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2160,(R Z5449 u91 91),Z2160,Z2160⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z6448 u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R Z510 u106 106),Z4316,Z7712,(R Z510 u106 106)⟩,⟨(R u60 Z1417 60),(R (R (R Z5022 u76 76) u102 102) u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2326 109),(R Z5633 u106 106),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3373,(R Z6755 u99 99),Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4553 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1554 29),(R Z5150 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2530 49),Z5992,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3690,(R (R Z6936 u16 16) u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z162,Z4006,Z7351,Z162⟩,⟨(R u93 Z1076 93),Z4809,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1879 45),Z5330,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2820,(R (R Z6306 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨(R u103 Z336 103),Z4151,(R (R Z7481 u16 16) u80 80),(R u103 Z336 103)⟩,⟨(R u29 Z1255 29),(R Z4941 u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2237 u99 99),(R Z5489 u106 106),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u60 Z3062 60),Z6552,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R (R Z561 u76 76) u91 91),(R Z4374 u91 91),Z7757,(R (R Z561 u76 76) u91 91)⟩,⟨(R u60 Z1433 60),(R Z5066 u106 106),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2383 45),(R (R Z5674 u91 91) u102 102),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3460,(R (R Z6787 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨Z921,(R Z4607 u102 102),Z921,Z921⟩,⟨(R (R Z1629 u16 16) u64 64),Z5198,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2577 49),(R (R Z6044 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3735,(R (R Z7053 u16 16) u80 80),Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33918 ok33918)
