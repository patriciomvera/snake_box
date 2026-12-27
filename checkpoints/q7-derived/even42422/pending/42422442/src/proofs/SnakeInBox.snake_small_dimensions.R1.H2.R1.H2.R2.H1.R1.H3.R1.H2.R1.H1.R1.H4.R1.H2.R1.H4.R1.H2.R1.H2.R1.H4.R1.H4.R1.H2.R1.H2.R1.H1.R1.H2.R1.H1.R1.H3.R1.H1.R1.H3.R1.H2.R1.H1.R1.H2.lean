import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s33181 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087703092) (lf 57349) (lf 57349)) (node (lf 101716168335525) (lf 9298122870339612098590) (lf 101716168335525) (lf 101716168335525)) (node (lf 12249052438445024641036) (lf 1062939682415673380) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 110016382146554406048989228) (lf 891795194289324054) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13624254603) (lf 6715389541134645952528) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864357) (lf 8265060173910305767468) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510330671253) (lf 138004548747372) (lf 121510330671253) (lf 121510330671253)) (node (lf 1112522164304265398) (lf 1153030367264423972) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 117108257235091) (lf 9298077831044803428376) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362543129) (lf 1135019264605814860) (lf 4362543129) (lf 4362543129)) (node (lf 2056395) (lf 1062931982679457800) (lf 2056395) (lf 2056395)) (node (lf 3375385) (lf 1153049061244076102) (lf 3375385) (lf 3375385))) (node (node (lf 118759605084310) (lf 112163071557696) (lf 118759605084310) (lf 118759605084310)) (node (lf 12819292319) (lf 891797947900542990) (lf 12819292319) (lf 12819292319)) (node (lf 7315726437) (lf 972867688861040652) (lf 7315726437) (lf 7315726437)) (lf 3424599))) (node (node (node (lf 1597587) (lf 917571) (lf 1597587) (lf 1597587)) (node (lf 15771984011) (lf 864791195288076342) (lf 15771984011) (lf 15771984011)) (node (lf 121509793800333) (lf 1130538757541249062) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960527) (lf 9076861016248450646038) (lf 7449960527) (lf 7449960527))) (node (node (lf 774698310208405636) (lf 9298077826646756917264) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915996881045) (lf 864790089736650804) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748167) (lf 140754334580840) (lf 119311441748167) (lf 119311441748167)) (node (lf 1711436585662906428) (lf 1062968270456193062) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 30238650327059) (lf 116558836432926) (lf 30238650327059) (lf 30238650327059)) (node (lf 516157) (lf 137999849668616) (lf 516157) (lf 516157)) (node (lf 1826911) (lf 1071946878649925640) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 140753327816812) (lf 3227943) (lf 3227943))) (node (node (lf 8191210140077751713934) (lf 117661435084876) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 581699) (lf 1044920335634071572) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 1107963581577822222) (lf 16443547845) (lf 16443547845)) (lf 3539297))) (node (node (node (lf 11074183301) (lf 117660831105096) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877763674252) (lf 11275206728) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15034056848) (lf 891820488761327684) (lf 15034056848) (lf 15034056848)) (node (lf 9224480056519836713138) (lf 140750642249760) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671497359) (lf 116558433779736) (lf 10671497359) (lf 10671497359)) (node (lf 93696104730989123407855638) (lf 8265006136212335362102) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571222) (lf 1108019659154571380) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249042624) (lf 1153049060304551992) (lf 17249042624) (lf 17249042624))) (node (node (lf 118208171532435) (lf 16912810108) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466539) (lf 138005219033096) (lf 1466539) (lf 1466539)) (node (lf 193520556818524) (lf 1062957271447273480) (lf 193520556818524) (lf 193520556818524)) (node (lf 3359035) (lf 9076897093423981297774) (lf 3359035) (lf 3359035))) (node (node (lf 1400995) (lf 16912449648) (lf 1400995) (lf 1400995)) (node (lf 1026937276964839618) (lf 1071941933532561430) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15638257831) (lf 675621310113693716) (lf 15638257831) (lf 15638257831)) (lf 3252619))) (node (node (node (lf 11208351879) (lf 9664266256) (lf 11208351879) (lf 11208351879)) (node (lf 167130062749712) (lf 810742498443296812) (lf 167130062749712) (lf 167130062749712)) (node (lf 12544308438262509879364) (lf 118760544624710) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1135041812513849524) (lf 140753058463776) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 9731948684) (lf 92369178198040) (lf 9731948684) (lf 9731948684)) (node (lf 7010591510958326464662) (lf 918839882334961728) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778323) (lf 140747017928712) (lf 778323) (lf 778323)) (node (lf 3211529) (lf 8707908145663846449220) (lf 3211529) (lf 3211529))) (node (node (lf 18143619768329) (lf 12080234548) (lf 18143619768329) (lf 18143619768329)) (node (lf 16980123837) (lf 118757658820620) (lf 16980123837) (lf 16980123837)) (node (lf 843843) (lf 1108013059601661960) (lf 843843) (lf 843843)) (lf 3227975)) (node (node (lf 8412490009117514285188) (lf 774706004842872862) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035945575395639430) (lf 138004279394336) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638233256) (lf 8707754996888236507156) (lf 15638233256) (lf 15638233256)) (lf 3383707)))) (node (node (node (node (lf 155659) (lf 13087801408) (lf 155659) (lf 155659)) (node (lf 101166412513444) (lf 94569274867756) (lf 101166412513444) (lf 101166412513444)) (node (lf 13758980293) (lf 882796796832153638) (lf 13758980293) (lf 13758980293)) (node (lf 139104127590573) (lf 1107967979624333334) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1155085) (lf 810727102998806544) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337364) (lf 94565516820524) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834406036) (lf 138005219836022) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852597305) (lf 1098997067341004836) (lf 7852597305) (lf 7852597305))) (node (node (lf 117110136316053) (lf 9298113859841822457880) (lf 117110136316053) (lf 117110136316053)) (node (lf 106115288719529) (lf 85221546491912) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510321749) (lf 108856349032456) (lf 6510321749) (lf 6510321749)) (node (lf 3440927) (lf 1153051260267364422) (lf 3440927) (lf 3440927))) (node (node (lf 1302683) (lf 123158187999296) (lf 1302683) (lf 1302683)) (node (lf 4362575929) (lf 1130534357884059662) (lf 4362575929) (lf 4362575929)) (node (lf 7315693637) (lf 1153030365653811212) (lf 7315693637) (lf 7315693637)) (lf 3391835))) (node (node (node (lf 1409359877) (lf 878301993499017246) (lf 1409359877) (lf 1409359877)) (node (lf 3020201997) (lf 963870387090407478) (lf 3020201997) (lf 3020201997)) (node (lf 43435743043599) (lf 1130511270958104632) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856946281) (lf 118758396182560) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 918828891447050372) (lf 9298113855443775946768) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424759956) (lf 98963563282484) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653084887) (lf 1130537662727225452) (lf 135804653084887) (lf 135804653084887)) (node (lf 141304224653533) (lf 7305793459875714990136) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 84023517546404981246148614) (lf 138549069316126) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 516123) (lf 108862053597192) (lf 516123) (lf 516123)) (node (lf 6510338079) (lf 1062940778772611080) (lf 6510338079) (lf 6510338079)) (node (lf 3391789) (lf 1108019663248212084) (lf 3391789) (lf 3391789))) (node (node (lf 35736342749201) (lf 14362001486) (lf 35736342749201) (lf 35736342749201)) (node (lf 1630403) (lf 140754333892628) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 972885281181564942) (lf 7449944167) (lf 7449944167)) (lf 3178857))) (node (node (node (lf 1105927) (lf 756688309945827344) (lf 1105927) (lf 1105927)) (node (lf 16040419471) (lf 117659019165774) (lf 16040419471) (lf 16040419471)) (node (lf 5839167571) (lf 1044942872669356059) (lf 5839167571) (lf 5839167571)) (node (lf 8389566517) (lf 1107994367903711264) (lf 8389566517) (lf 8389566517))) (node (node (lf 1187857) (lf 138548666662936) (lf 1187857) (lf 1187857)) (node (lf 101717107957911) (lf 963870381587365942) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622509781) (lf 140753998405750) (lf 123709622509781) (lf 123709622509781)) (node (lf 141304157438144) (lf 1153056756886061112) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 118209782210711) (lf 11543314476) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056363) (lf 698139315498287116) (lf 2056363) (lf 2056363)) (node (lf 193520556802080) (lf 118760543928328) (lf 193520556802080) (lf 193520556802080)) (lf 3375425)) (node (node (lf 10773348923200854310916) (lf 864783498035593246) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670172895966150788) (lf 140747891458070) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781959) (lf 8707538824106122330132) (lf 16577781959) (lf 16577781959)) (lf 3449251))) (node (node (node (lf 13356032135) (lf 123154966773776) (lf 13356032135) (lf 13356032135)) (node (lf 3691421747) (lf 7527091331768779194412) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771155) (lf 1062958374113345606) (lf 134704738771155) (lf 134704738771155)) (node (lf 7986896951) (lf 140753461166112) (lf 7986896951) (lf 7986896951))) (node (node (lf 12013707411) (lf 8264916047727113371672) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 963875880890449984) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827037) (lf 747678904554258440) (lf 1827037) (lf 1827037)) (node (lf 3178765) (lf 1153051260133146692) (lf 3178765) (lf 3178765))) (node (node (lf 31338296188949) (lf 12080513076) (lf 31338296188949) (lf 31338296188949)) (node (lf 1135012671898681516) (lf 1071941932861472780) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1990885) (lf 140753326931976) (lf 1990885) (lf 1990885)) (lf 3440973)) (node (node (lf 1324087979878400006) (lf 819742001116659742) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 57729259986953) (lf 138005084799008) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 1098997066267262996) (lf 15906726091) (lf 15906726091)) (lf 3506559)))) (node (node (node (node (lf 1138821) (lf 13691805772) (lf 1138821) (lf 1138821)) (node (lf 127555698237606) (lf 1008900885806055468) (lf 127555698237606) (lf 127555698237606)) (node (lf 112713566560397) (lf 138003206160422) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930598572) (lf 1153029266813255702) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 81000834017446539126980612) (lf 819734301850910736) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702591025331) (lf 963864885774172204) (lf 134702591025331) (lf 134702591025331)) (node (lf 1761367) (lf 1130533264412213352) (lf 1761367) (lf 1761367)) (node (lf 206716105719864) (lf 8707745999584586399782) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 954862087250813074) (lf 11275583518) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 106115288703129) (lf 85222083428360) (lf 106115288703129) (lf 106115288703129)) (node (lf 8389369941) (lf 134148203479048) (lf 8389369941) (lf 8389369941)) (node (lf 3178789) (lf 1062977069904658536) (lf 3178789) (lf 3178789))) (node (node (lf 18144022421519) (lf 639048) (lf 18144022421519) (lf 18144022421519)) (node (lf 141300197728441) (lf 85222083526676) (lf 141300197728441) (lf 141300197728441)) (node (lf 6778560549) (lf 140751985016844) (lf 6778560549) (lf 6778560549)) (lf 3539291))) (node (node (node (lf 2483134469) (lf 107214464679988) (lf 2483134469) (lf 2483134469)) (node (lf 90673421238057828838834188) (lf 105564391194688) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12322920488879339946054) (lf 1044936279022436408) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1657386792662171752) (lf 1044936275599491104) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9961376916589078724614) (lf 11275534360) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1499191) (lf 98963563331636) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 140753327317100) (lf 135804250415255) (lf 135804250415255)) (node (lf 9335178535360133824700) (lf 972886383511781432) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 118207768879251) (lf 12886278208) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548467) (lf 127553751547912) (lf 1548467) (lf 1548467)) (node (lf 778319) (lf 882806686598234120) (lf 778319) (lf 778319)) (node (lf 3309873) (lf 1153051262549065832) (lf 3309873) (lf 3309873))) (node (node (lf 53328528744465) (lf 117661971955796) (lf 53328528744465) (lf 53328528744465)) (node (lf 46734412161093) (lf 1130494776001740822) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927751) (lf 1153030365788028942) (lf 7449927751) (lf 7449927751)) (lf 3391851))) (node (node (node (lf 4764803079) (lf 684626313432203280) (lf 4764803079) (lf 4764803079)) (node (lf 130853293572238) (lf 1135023665605214292) (lf 130853293572238) (lf 130853293572238)) (node (lf 16309215443) (lf 1130533261996294212) (lf 16309215443) (lf 16309215443)) (node (lf 139104664576181) (lf 130856380121120) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 18143082831881) (lf 711652311524687896) (lf 18143082831881) (lf 18143082831881)) (node (lf 135802505339063) (lf 918834387058524214) (lf 135802505339063) (lf 135802505339063)) (node (lf 1008925627905638552) (lf 891789696731021320) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3219847) (lf 8781541999571487998020) (lf 3219847) (lf 3219847))) (node (node (lf 7896026205551489900690) (lf 117659287601196) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362575925) (lf 738675560435449868) (lf 4362575925) (lf 4362575925)) (node (lf 15101305049) (lf 140750776483848) (lf 15101305049) (lf 15101305049)) (lf 3547567)) (node (node (lf 95119098552453) (lf 92369580851230) (lf 95119098552453) (lf 95119098552453)) (node (lf 43435608825863) (lf 138001057775648) (lf 43435608825863) (lf 43435608825863)) (node (lf 1908841) (lf 118757188173844) (lf 1908841) (lf 1908841)) (lf 3375485))) (node (node (node (lf 9739988966106397196292) (lf 6715326490739862650896) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12148170899) (lf 864785691690139692) (lf 12148170899) (lf 12148170899)) (node (lf 134704470319253) (lf 1098987171132375110) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986667575) (lf 7231952429390097743908) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161436819) (lf 7084369463003828371480) (lf 14161436819) (lf 14161436819)) (node (lf 31339772813337) (lf 954875276826345544) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810587) (lf 1044916484389896200) (lf 1810587) (lf 1810587)) (node (lf 3293453) (lf 1044953874094161990) (lf 3293453) (lf 3293453))) (node (node (lf 10330428900450345598984) (lf 112162400469046) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 532543) (lf 1107970729880502284) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 639588115048153100) (lf 1990887) (lf 1990887)) (lf 3440975)) (node (node (lf 11342766215) (lf 864777997390446622) (lf 11342766215) (lf 11342766215)) (node (lf 15772262603) (lf 17181138976) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 1153049057888632852) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 13087473688)))) (node (node (node (node (lf 1204359) (lf 14362001475) (lf 1204359) (lf 1204359)) (node (lf 11611234443) (lf 98967321378868) (lf 11611234443) (lf 11611234443)) (node (lf 13758931085) (lf 1071947981182058534) (lf 13758931085) (lf 13758931085)) (node (lf 1135037413527748780) (lf 1062968269382451222) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 95117487743109) (lf 79170072281104) (lf 95117487743109) (lf 95117487743109)) (node (lf 103916265447573) (lf 7084369478396991160372) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104422856248672278) (lf 1130537662458789992) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056427) (lf 8560181054193896308774) (lf 2056427) (lf 2056427))) (node (node (lf 1237015) (lf 105563719991326) (lf 1237015) (lf 1237015)) (node (lf 864792845495992472) (lf 16844587016) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16980386013) (lf 882795691481792520) (lf 16980386013) (lf 16980386013)) (node (lf 3309861) (lf 140753059381352) (lf 3309861) (lf 3309861))) (node (node (lf 855771350710796430) (lf 917576) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 140750441922748) (lf 882790749048438804) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638241445) (lf 9076861010750892507148) (lf 15638241445) (lf 15638241445)) (lf 3440993))) (node (node (node (lf 4630814725) (lf 954870335466537012) (lf 4630814725) (lf 4630814725)) (node (lf 130304812884109) (lf 11274928200) (lf 130304812884109) (lf 130304812884109)) (node (lf 12322920488879339913230) (lf 1130534360702631992) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16443662515) (lf 891820483057057824) (lf 16443662515) (lf 16443662515))) (node (node (lf 87420906365067) (lf 105563317338136) (lf 87420906365067) (lf 87420906365067)) (node (lf 65424767508503) (lf 864791188845625398) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804653068487) (lf 1108016360619688046) (lf 135804653068487) (lf 135804653068487)) (node (lf 210014103650366) (lf 1062968271664152632) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 100615582834823) (lf 14228455508) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564851) (lf 130852286480392) (lf 1564851) (lf 1564851)) (node (lf 15101321375) (lf 1107986671322202120) (lf 15101321375) (lf 15101321375)) (node (lf 3408183) (lf 9076870070726705397868) (lf 3408183) (lf 3408183))) (node (node (lf 303139) (lf 14362214486) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 891797948437413910) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6912794663) (lf 1108004265119367182) (lf 6912794663) (lf 6912794663)) (lf 3285391))) (node (node (node (lf 2617434119) (lf 94567664025616) (lf 2617434119) (lf 2617434119)) (node (lf 4362444817) (lf 138549740404848) (lf 4362444817) (lf 4362444817)) (node (lf 64327135158341) (lf 1107993270875504708) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664330421) (lf 1062977062656868384) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1140957193) (lf 864783497632940056) (lf 1140957193) (lf 1140957193)) (node (lf 135801968418983) (lf 963870383332311094) (lf 135801968418983) (lf 135801968418983)) (node (lf 778333) (lf 140746883694600) (lf 778333) (lf 778333)) (node (lf 3514795) (lf 1062968272469459012) (lf 3514795) (lf 3514795))) (node (node (lf 1253401) (lf 100067638165556) (lf 1253401) (lf 1253401)) (node (lf 8389107765) (lf 882790748511567884) (lf 8389107765) (lf 8389107765)) (node (lf 1153045214564942040) (lf 134154915053576) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3293509)) (node (node (lf 99517413499013) (lf 774706002158518302) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023044231) (lf 138001997414432) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108541542568) (lf 972878684514353172) (lf 128108541542568) (lf 128108541542568)) (lf 3473789))) (node (node (node (lf 9740205143287027277828) (lf 9297870661063897497616) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 8929043885775664726162) (lf 94563235069996) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771141) (lf 140754334302278) (lf 134704738771141) (lf 134704738771141)) (node (lf 135805928259766) (lf 972886382169604132) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 10182981059645284720658) (lf 7527136356769936703512) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 3825655833) (lf 1135019264605536332) (lf 3825655833) (lf 3825655833)) (node (lf 1826971) (lf 82465519747080) (lf 1826971) (lf 1826971)) (node (lf 3195157) (lf 1108004268877463622) (lf 3195157) (lf 3195157))) (node (node (lf 119309428007061) (lf 123157516910646) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953575607) (lf 698140415144149006) (lf 12953575607) (lf 12953575607)) (node (lf 1925315) (lf 118756651302924) (lf 1925315) (lf 1925315)) (lf 3391829)) (node (node (lf 12282290311) (lf 963857187447881758) (lf 12282290311) (lf 12282290311)) (node (lf 1679437) (lf 891802896575283236) (lf 1679437) (lf 1679437)) (node (lf 68727060930637) (lf 1153055654958497812) (lf 68727060930637) (lf 68727060930637)) (lf 1376419))))) (node (node (node (node (node (lf 90117) (lf 12214362166) (lf 90117) (lf 90117)) (node (lf 128104447402149) (lf 1008893185466564638) (lf 128104447402149) (lf 128104447402149)) (node (lf 12249124496039062568972) (lf 1071946881670430756) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 139104127639757) (lf 118757322391574) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13624270987) (lf 7527046280379342618640) (lf 13624270987) (lf 13624270987)) (node (lf 64324987297813) (lf 918828889500385324) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 138004682965102) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986913385) (lf 1044953871812460580) (lf 7986913385) (lf 7986913385))) (node (node (lf 117110136283283) (lf 954846689524039704) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288719541) (lf 1135023662652325972) (lf 106115288719541) (lf 106115288719541)) (node (lf 1663131) (lf 140747554865160) (lf 1663131) (lf 1663131)) (node (lf 3408153) (lf 8781713137456840015942) (lf 3408153) (lf 3408153))) (node (node (lf 118759605084308) (lf 12885540928) (lf 118759605084308) (lf 118759605084308)) (node (lf 1564831) (lf 1044920335231418382) (lf 1564831) (lf 1564831)) (node (lf 7852597349) (lf 972878683977482252) (lf 7852597349) (lf 7852597349)) (lf 3473751))) (node (node (node (lf 7158066364012550996100) (lf 1597552) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 100066833006646) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 140748629696550) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927759) (lf 1062939679260966944) (lf 7449927759) (lf 7449927759))) (node (node (lf 918813498284261508) (lf 954842291477528592) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702322458773) (lf 7822284277342989189172) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415315) (lf 1071986464089030764) (lf 135804250415315) (lf 135804250415315)) (node (lf 1711436585126035516) (lf 140751985229862) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 47830836371475) (lf 117658348077086) (lf 47830836371475) (lf 47830836371475)) (node (lf 499763) (lf 101165472088072) (lf 499763) (lf 499763)) (node (lf 6510338135) (lf 1098968476816801800) (lf 6510338135) (lf 6510338135)) (node (lf 3260711) (lf 1099009165458571374) (lf 3260711) (lf 3260711))) (node (node (lf 18144022437905) (lf 123158993305676) (lf 18144022437905) (lf 18144022437905)) (node (lf 614467) (lf 1130531059751780372) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 972868788506902542) (lf 16443547813) (lf 16443547813)) (lf 3162467))) (node (node (node (lf 13221666949) (lf 117660831105102) (lf 13221666949) (lf 13221666949)) (node (lf 1062952877763625100) (lf 138549740404808) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1835152) (lf 1130512371275055172) (lf 1835152) (lf 1835152)) (node (lf 2007157) (lf 118760543928352) (lf 2007157) (lf 2007157))) (node (node (lf 10671480971) (lf 117657945423896) (lf 10671480971) (lf 10671480971)) (node (lf 93696104703966975552176150) (lf 864791191529979958) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076770979996205891734) (lf 1130538762775740532) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304157438144) (lf 9003074058645175894072) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 118209782145171) (lf 98967589650476) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466523) (lf 17181138952) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348640) (lf 1071964470836232200) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3391803) (lf 1153056760509939822) (lf 3391803) (lf 3391803))) (node (node (lf 1466531) (lf 774711505488019486) (lf 1466531) (lf 1466531)) (node (lf 954875284410613892) (lf 1130534358420930582) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16577847527) (lf 6789077440436839301140) (lf 16577847527) (lf 16577847527)) (lf 3375481))) (node (node (node (lf 13355835527) (lf 9664315408) (lf 13355835527) (lf 13355835527)) (node (lf 167133283975184) (lf 9297969755648862617644) (lf 167133283975184) (lf 167133283975184)) (node (lf 12544200348022960848916) (lf 138003206422598) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1103514964915290292) (lf 1108015258624950304) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1204243) (lf 1134999475275661336) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 7896125303430559924288) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778315) (lf 675621309442588680) (lf 778315) (lf 778315)) (node (lf 3227913) (lf 9076843027138708570180) (lf 3227913) (lf 3227913))) (node (node (lf 31338296188951) (lf 116560312827956) (lf 31338296188951) (lf 31338296188951)) (node (lf 12685058221) (lf 1044920335097200652) (lf 12685058221) (lf 12685058221)) (node (lf 106994141370981130044981282) (lf 140753058463752) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293511)) (node (node (lf 8412526037914533249156) (lf 9297933719155262193694) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035945575395639430) (lf 129752774836256) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976939) (lf 1153030366190682132) (lf 7449976939) (lf 7449976939)) (lf 3408255)))) (node (node (node (node (lf 286731) (lf 1335368) (lf 286731) (lf 286731)) (node (lf 1044936279962468516) (lf 918828893258481708) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15906480331) (lf 1130511269750145062) (lf 15906480331) (lf 15906480331)) (node (lf 130307497500845) (lf 140747554947094) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 42334217707533) (lf 7822230214356251344912) (lf 42334217707533) (lf 42334217707533)) (node (lf 93091568025198314593222676) (lf 1135001672419491884) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9002984002601856041108) (lf 17181638811) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 206716105818216) (lf 140751985213476) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 117110136283269) (lf 963853890657894424) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115288719513) (lf 137998104625160) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321741) (lf 14495776776) (lf 6510321741) (lf 6510321741)) (node (lf 3490079) (lf 1153052359779008582) (lf 3490079) (lf 3490079))) (node (node (lf 1269907) (lf 12885819456) (lf 1269907) (lf 1269907)) (node (lf 4362543137) (lf 140754333843470) (lf 4362543137) (lf 4362543137)) (node (lf 7315693605) (lf 1044953870201847820) (lf 7315693605) (lf 7315693605)) (lf 3440987))) (node (node (node (lf 2483101701) (lf 107212987498526) (lf 2483101701) (lf 2483101701)) (node (lf 7315234853) (lf 1008906383364194358) (lf 7315234853) (lf 7315234853)) (node (lf 61029271330887) (lf 891813891691561016) (lf 61029271330887) (lf 61029271330887)) (node (lf 7584211053) (lf 1107976775717404704) (lf 7584211053) (lf 7584211053))) (node (node (lf 918828891648401540) (lf 1008885488885170192) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9002839869819446395028) (lf 918833287546896436) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881943) (lf 1108015258624950299) (lf 122610110881943) (lf 122610110881943)) (node (lf 9445872513900345131228) (lf 972885284000137272) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 84023517546408279781031942) (lf 11544100908) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 417835) (lf 138001997414408) (lf 417835) (lf 417835)) (node (lf 6376054863) (lf 1071947978161569800) (lf 6376054863) (lf 6376054863)) (node (lf 3178801) (lf 140753864687732) (lf 3178801) (lf 3178801))) (node (node (lf 53328528793617) (lf 15033172046) (lf 53328528793617) (lf 53328528793617)) (node (lf 1663171) (lf 85222217744406) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 8560172033800502018062) (lf 7986815079) (lf 7986815079)) (lf 3211625))) (node (node (node (lf 1006706695) (lf 6346364587667236257808) (lf 1006706695) (lf 1006706695)) (node (lf 16040386703) (lf 11275206734) (lf 16040386703) (lf 16040386703)) (node (lf 14430150867) (lf 1044942876092203076) (lf 14430150867) (lf 14430150867)) (node (lf 7852433461) (lf 140750776483872) (lf 7852433461) (lf 7852433461))) (node (node (lf 9346855575561) (lf 7084261376612771282968) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802102669491) (lf 1008906378532159542) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441764505) (lf 140754334695542) (lf 119311441764505) (lf 119311441764505)) (node (lf 3162371) (lf 972886384317087812) (lf 3162371) (lf 3162371))) (node (node (lf 118209782145159) (lf 112161729380396) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056347) (lf 1130484879725854732) (lf 2056347) (lf 2056347)) (node (lf 15101321433) (lf 1062958370958917640) (lf 15101321433) (lf 15101321433)) (lf 3408193)) (node (node (lf 10773348927598900822020) (lf 92369580572702) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630279) (lf 140754333909014) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 1153003977911222292) (lf 16577781927) (lf 16577781927)) (lf 3506553))) (node (node (node (lf 891803995751956615) (lf 9664593936) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 7717969971) (lf 819749697698054188) (lf 7717969971) (lf 7717969971)) (node (lf 119311307530389) (lf 1130533262130511942) (lf 119311307530389) (lf 119311307530389)) (node (lf 974935) (lf 1108019656671526944) (lf 974935) (lf 974935))) (node (node (lf 14161191059) (lf 9297933715856727310360) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 9298122889031309770816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 828743699054886920) (lf 1810643) (lf 1810643)) (node (lf 3195149) (lf 1153052359644790852) (lf 3195149) (lf 3195149))) (node (node (lf 31337759285257) (lf 138550545711156) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564735) (lf 1130534357749841932) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 140753461166088) (lf 1876163) (lf 1876163)) (lf 3457357)) (node (node (lf 1324114368157466630) (lf 864777994706092062) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 57729259970569) (lf 135247849324571) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726059) (lf 1108004265522020372) (lf 15906726059) (lf 15906726059)) (lf 3539327)))) (node (node (node (node (lf 1204357) (lf 639043) (lf 1204357) (lf 1204357)) (node (lf 127555698237604) (lf 94569275195436) (lf 127555698237604) (lf 127555698237604)) (node (lf 130305886871693) (lf 1044926383417786406) (lf 130305886871693) (lf 130305886871693)) (node (lf 1067481769849749676) (lf 972886381230080022) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9887797121270329483268) (lf 819734302253563920) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 134702322573477) (lf 1008900882047959084) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426780905495) (lf 1071984265065775208) (lf 65426780905495) (lf 65426780905495)) (node (lf 206715971502136) (lf 8781532975879558823974) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 7822230218758660702340) (lf 94568603549726) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973658265) (lf 85222217662472) (lf 101716973658265) (lf 101716973658265)) (node (lf 8389369933) (lf 135247849324552) (lf 8389369933) (lf 8389369933)) (node (lf 3195173) (lf 1071984269159415912) (lf 3195173) (lf 3195173))) (node (node (lf 86441664369572614550798358) (lf 14227767368) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115624304824) (lf 738675560972320788) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906709733) (lf 8707908114877520871436) (lf 15906709733) (lf 15906709733)) (lf 3318163))) (node (node (node (lf 4630618117) (lf 100066832859171) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125925) (lf 1008911880922333248) (lf 130303739125925) (lf 130303739125925)) (node (lf 12322848423038629232654) (lf 1130531062167699512) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7986913395) (lf 1062950674377408544) (lf 7986913395) (lf 7986913395))) (node (node (lf 9961593089371192508422) (lf 94568200896536) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 31339772796951) (lf 8265105214304626065460) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116164807) (lf 140754334613612) (lf 135804116164807) (lf 135804116164807)) (node (lf 210014640652382) (lf 8560181064089500958776) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 87421443301511) (lf 1376328) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548459) (lf 138004279394312) (lf 1548459) (lf 1548459)) (node (lf 6375989279) (lf 891813885987192840) (lf 6375989279) (lf 6375989279)) (node (lf 3195187) (lf 1153052362060709992) (lf 3195187) (lf 3195187))) (node (node (lf 53330676293657) (lf 14227996756) (lf 53330676293657) (lf 53330676293657)) (node (lf 97926090784102505085681668) (lf 1130504671606538262) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449927719) (lf 1044953870336065550) (lf 7449927719) (lf 7449927719)) (lf 3195245))) (node (node (node (lf 1543626759) (lf 9297843639466133225488) (lf 1543626759) (lf 1543626759)) (node (lf 130854635782286) (lf 1008923975550238806) (lf 130854635782286) (lf 130854635782286)) (node (lf 14430134419) (lf 1071964473856475204) (lf 14430134419) (lf 14430134419)) (node (lf 134706483601589) (lf 134154915053600) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1140973577) (lf 9297870665461944008728) (lf 1140973577) (lf 1140973577)) (node (lf 101717107859607) (lf 1008906378532208694) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311374647448) (lf 118756651139080) (lf 119311374647448) (lf 119311374647448)) (node (lf 3350935) (lf 9076689904751377694788) (lf 3350935) (lf 3350935))) (node (node (lf 7896026202252887867526) (lf 123156845821996) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575917) (lf 747682759690207244) (lf 4362575917) (lf 4362575917)) (node (lf 141302345474265) (lf 127557845188616) (lf 141302345474265) (lf 141302345474265)) (lf 3178821)) (node (node (lf 125905692598437) (lf 1134999475678314526) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217785703672605851654) (lf 107762541953056) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584161865) (lf 1062930883167911956) (lf 7584161865) (lf 7584161865)) (lf 3391869))) (node (node (node (lf 9740205138888510980100) (lf 7084261372214724771856) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16308936883) (lf 7896071249239915102252) (lf 16308936883) (lf 16308936883)) (node (lf 121510599237829) (lf 1130537660177088582) (lf 121510599237829) (lf 121510599237829)) (node (lf 135805995245751) (lf 7305793448880598712356) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7748434236364146507923) (lf 819738699897421848) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825655861) (lf 7516831816) (lf 3825655861) (lf 3825655861)) (node (lf 1827027) (lf 1062930883167813640) (lf 1827027) (lf 1827027)) (node (lf 3162383) (lf 1062968272603676742) (lf 3162383) (lf 3162383))) (node (node (lf 101715094462613) (lf 12214452278) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228309023) (lf 1130538755796418572) (lf 4228309023) (lf 4228309023)) (node (lf 1892547) (lf 972855594232954892) (lf 1892547) (lf 1892547)) (lf 3457359)) (node (node (lf 15503532199) (lf 963857187447832606) (lf 15503532199) (lf 15503532199)) (node (lf 13758980235) (lf 17181925408) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 9076861015148939018260) (lf 1941613) (lf 1941613)) (lf 819744752580083736)))) (node (node (node (node (lf 1335431) (lf 14362894422) (lf 1335431) (lf 1335431)) (node (lf 15772000427) (lf 954862088324022324) (lf 15772000427) (lf 15772000427)) (node (lf 14832738445) (lf 1130534359494672422) (lf 14832738445) (lf 14832738445)) (node (lf 1957999) (lf 1108004265656238102) (lf 1957999) (lf 1957999))) (node (node (lf 112709673787525) (lf 79172353982480) (lf 112709673787525) (lf 112709673787525)) (node (lf 101716973625493) (lf 819754093060210740) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419007622332438) (lf 1108013062084804712) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2072701) (lf 8707755006783841157158) (lf 2072701) (lf 2072701))) (node (node (lf 30238650343447) (lf 10603790366) (lf 30238650343447) (lf 30238650343447)) (node (lf 833265998702641304) (lf 90170355646472) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14832804045) (lf 891802890870751240) (lf 14832804045) (lf 14832804045)) (node (lf 3326245) (lf 1071986468182671468) (lf 3326245) (lf 3326245))) (node (node (lf 999886538786652302) (lf 16912449608) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140750441922744) (lf 1130511268542185492) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443613413) (lf 1153051256375050252) (lf 16443613413) (lf 16443613413)) (lf 3473761))) (node (node (node (lf 10000375941) (lf 107214598111286) (lf 10000375941) (lf 10000375941)) (node (lf 846771849111306380) (lf 116559507521608) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101173905) (lf 1130537659237564472) (lf 15101173905) (lf 15101173905)) (node (lf 16577880275) (lf 118760409694240) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956875) (lf 10201137176) (lf 9731956875) (lf 9731956875)) (node (lf 65424633258007) (lf 7527136373262611120182) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116066455) (lf 1130538762373087342) (lf 135804116066455) (lf 135804116066455)) (node (lf 1720439936224313406) (lf 1098997068683182136) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 118207768879239) (lf 14362673238) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564843) (lf 138004682096648) (lf 1564843) (lf 1564843)) (node (lf 14967038111) (lf 140749836845064) (lf 14967038111) (lf 14967038111)) (node (lf 3424567) (lf 1153052362329145452) (lf 3424567) (lf 3424567))) (node (node (lf 319523) (lf 138552827412566) (lf 319523) (lf 319523)) (node (lf 125908377247941) (lf 1044920335768289302) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040927463) (lf 140751985033230) (lf 16040927463) (lf 16040927463)) (lf 3375473))) (node (node (node (lf 4764917767) (lf 98965710602256) (lf 4764917767) (lf 4764917767)) (node (lf 7583834157) (lf 810742495758942252) (lf 7583834157) (lf 7583834157)) (node (lf 46734814781461) (lf 1130538759554515012) (lf 46734814781461) (lf 46734814781461)) (node (lf 134705544077493) (lf 1071984262045827104) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 2214731789) (lf 92369177919512) (lf 2214731789) (lf 2214731789)) (node (lf 135801968418967) (lf 1008906379606097974) (lf 135801968418967) (lf 135801968418967)) (node (lf 761939) (lf 78067473170440) (lf 761939) (lf 761939)) (node (lf 3547567) (lf 1071975471724216388) (lf 3547567) (lf 3547567))) (node (node (lf 18143619768341) (lf 105565196386356) (lf 18143619768341) (lf 18143619768341)) (node (lf 8389107757) (lf 1130511268005314572) (lf 8389107757) (lf 8389107757)) (node (lf 843877) (lf 135254426697736) (lf 843877) (lf 843877)) (lf 3342661)) (node (node (lf 125906229502117) (lf 7527046288075924013086) (lf 125906229502117) (lf 125906229502117)) (node (lf 126458200121538) (lf 14496784416) (lf 126458200121538) (lf 126458200121538)) (node (lf 128108541542568) (lf 9002839851673342902292) (lf 128108541542568) (lf 128108541542568)) (lf 3506557))) (node (node (node (lf 1006739467) (lf 774711504548495376) (lf 1006739467) (lf 1006739467)) (node (lf 1482805) (lf 1135001672419442732) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 127557845606504) (lf 119311307415701) (lf 119311307415701)) (node (lf 135805928128694) (lf 8707755005684329529380) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 83418980840614172431630340) (lf 864774696573861912) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953542169) (lf 954875278705459276) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728715) (lf 828744798566531080) (lf 1728715) (lf 1728715)) (node (lf 3277077) (lf 140751985492038) (lf 3277077) (lf 3277077))) (node (node (lf 101165338640532) (lf 12214730806) (lf 101165338640532) (lf 101165338640532)) (node (lf 1581247) (lf 738675560569667598) (lf 1581247) (lf 1581247)) (node (lf 1990851) (lf 1062926485121400844) (lf 1990851) (lf 1990851)) (lf 3424597)) (node (node (lf 15503646887) (lf 1008893184392675358) (lf 15503646887) (lf 15503646887)) (node (lf 42336231399437) (lf 1130512369127571492) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930605) (lf 1153056754470141972) (lf 68727060930605) (lf 68727060930605)) (lf 1597608))))) (node (node (node (node (node (lf 155653) (lf 13087719478) (lf 155653) (lf 155653)) (node (lf 128105521160359) (lf 9298167906335885885470) (lf 128105521160359) (lf 128105521160359)) (node (lf 12249124504285601153036) (lf 1098968479434702884) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104127639725) (lf 1044917583901622294) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624500363) (lf 774698308261478416) (lf 13624500363) (lf 13624500363)) (node (lf 93089501971846011145191444) (lf 9298077842039919706156) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002018649834406084) (lf 138005085618292) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986913337) (lf 1062968270321975332) (lf 7986913337) (lf 7986913337))) (node (node (lf 99516071190661) (lf 963853888912998424) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107974313) (lf 1008923971792142422) (lf 101717107974313) (lf 101717107974313)) (node (lf 9224371956932425629850) (lf 101158828113928) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3424537) (lf 9003074066341757288518) (lf 3424537) (lf 3424537))) (node (node (lf 1269787) (lf 116561118134336) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 1062934733740933134) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 1153022669072302092) (lf 7047258181) (lf 7047258181)) (lf 3490135))) (node (node (node (lf 1089541) (lf 16913031292) (lf 1089541) (lf 1089541)) (node (lf 3020251173) (lf 100066833055798) (lf 3020251173) (lf 3020251173)) (node (lf 8707854107422429315212) (lf 140754334040102) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503521126143666995278) (lf 1107975676205760544) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 7527046280383705464964) (lf 1008885487811280912) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6936804533563976614036) (lf 9298023803242437673012) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748119) (lf 1130534364192292972) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020088509751603462204) (lf 9076861025044543668262) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 47832447049751) (lf 123155906297886) (lf 47832447049751) (lf 47832447049751)) (node (lf 499739) (lf 107762541953032) (lf 499739) (lf 499739)) (node (lf 6510338127) (lf 140748494503944) (lf 6510338127) (lf 6510338127)) (node (lf 3309863) (lf 1108016364713328750) (lf 3309863) (lf 3309863))) (node (node (lf 35736342749209) (lf 13691125836) (lf 35736342749209) (lf 35736342749209)) (node (lf 680003) (lf 1062934734143586324) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 1153012773601722382) (lf 15369543845) (lf 15369543845)) (lf 3195235))) (node (node (node (lf 13221798021) (lf 83572547584016) (lf 13221798021) (lf 13221798021)) (node (lf 11476983951) (lf 1135019267558703180) (lf 11476983951) (lf 11476983951)) (node (lf 15034056848) (lf 118760410406980) (lf 15034056848) (lf 15034056848)) (node (lf 7852679253) (lf 1044943972181000224) (lf 7852679253) (lf 7852679253))) (node (node (lf 10671480967) (lf 123155503644696) (lf 10671480967) (lf 10671480967)) (node (lf 93696104730989123407757334) (lf 9298023804341949300790) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061472918) (lf 140753864188020) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304157438144) (lf 9076861034940148318264) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 100615985488007) (lf 100067101294636) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056371) (lf 17181925384) (lf 2056371) (lf 2056371)) (node (lf 1585320401457348640) (lf 1107993268392067080) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3522875) (lf 1153056760912593012) (lf 3522875) (lf 3522875))) (node (node (lf 1351717) (lf 810740302507048990) (lf 1351717) (lf 1351717)) (node (lf 1026932878448541828) (lf 1130537656955863062) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911047) (lf 7305586274501646270484) (lf 16040911047) (lf 16040911047)) (lf 3408249))) (node (node (node (lf 11208417415) (lf 116557896908816) (lf 11208417415) (lf 11208417415)) (node (lf 167133284139024) (lf 7084369473998944649260) (lf 167133284139024) (lf 167133284139024)) (node (lf 12544308438262509879316) (lf 1044943975603830854) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1135041811574325428) (lf 140753326932000) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1543675923) (lf 7084324427007554584600) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 918839884616663104) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 680011) (lf 81366008102920) (lf 680011) (lf 680011)) (node (lf 3293449) (lf 1153049061109858372) (lf 3293449) (lf 3293449))) (node (node (lf 31337759301641) (lf 117659824472116) (lf 31337759301641) (lf 31337759301641)) (node (lf 16980091061) (lf 1130531059214909452) (lf 16980091061) (lf 16980091061)) (node (lf 1892581) (lf 1099008059235991560) (lf 1892581) (lf 1892581)) (lf 3342663)) (node (node (lf 8412526040113556504708) (lf 7084360459103108497438) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 130852286480416) (lf 57729259987013) (lf 57729259987013)) (node (lf 13355938164705535279146) (lf 1062968269248233492) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3441023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 589891) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127554691580068) (lf 94569274916908) (lf 127554691580068) (lf 127554691580068)) (node (lf 13758980237) (lf 891803996086911014) (lf 13758980237) (lf 13758980237)) (node (lf 139104127393965) (lf 1153011674626949142) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9887652990688889487364) (lf 9297969740255699828752) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 101716973740197) (lf 954857686519414828) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002017000365523092) (lf 17181925592) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693418338862825528) (lf 9076861023945032040484) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 810731505810817156) (lf 9298122867041077215256) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107875993) (lf 85221680726024) (lf 101717107875993) (lf 101717107875993)) (node (lf 8389402717) (lf 127550328406024) (lf 8389402717) (lf 8389402717)) (node (lf 3522847) (lf 1153055658313941062) (lf 3522847) (lf 3522847))) (node (node (lf 1269899) (lf 138551351017536) (lf 1269899) (lf 1269899)) (node (lf 11806208975238779568160) (lf 698140415546802196) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852564549) (lf 1062968268711362572) (lf 7852564549) (lf 7852564549)) (lf 3473755))) (node (node (node (lf 4630585349) (lf 107212987547678) (lf 4630585349) (lf 4630585349)) (node (lf 7315234829) (lf 100066833334326) (lf 7315234829) (lf 7315234829)) (node (lf 52232104501263) (lf 1130512370469748792) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584211049) (lf 140748628738080) (lf 7584211049) (lf 7584211049))) (node (node (lf 1171471) (lf 1134986279256981520) (lf 1171471) (lf 1171471)) (node (lf 9002857884217955877012) (lf 9298077846437966217268) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415303) (lf 1108015261108060268) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445872513900345000124) (lf 8560172056890246201400) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 87421443301523) (lf 12080971828) (lf 87421443301523) (lf 87421443301523)) (node (lf 11584834534455200006170) (lf 14496784392) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 778327) (lf 1098969576328445960) (lf 778327) (lf 778327)) (node (lf 3211569) (lf 140753998905462) (lf 3211569) (lf 3211569))) (node (node (lf 53330676293663) (lf 917582) (lf 53330676293663) (lf 53330676293663)) (node (lf 1728707) (lf 738675561106538518) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 972886380693209102) (lf 7047274567) (lf 7047274567)) (lf 3309929))) (node (node (node (lf 1543577607) (lf 6715299469142098378768) (lf 1543577607) (lf 1543577607)) (node (lf 104465014505614) (lf 138549740404814) (lf 104465014505614) (lf 104465014505614)) (node (lf 16309199059) (lf 1130531062973005892) (lf 16309199059) (lf 16309199059)) (node (lf 68727329169461) (lf 127557845188640) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 18143082831885) (lf 7526983234382605828120) (lf 18143082831885) (lf 18143082831885)) (node (lf 105015777091751) (lf 100063074910262) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622509721) (lf 76967961526280) (lf 123709622509721) (lf 123709622509721)) (node (lf 3187075) (lf 8560181070686570725444) (lf 3187075) (lf 3187075))) (node (node (lf 6715326495144419672198) (lf 11543363628) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9224227824150015983770) (lf 698140415009931276) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 141302345490649) (lf 1098987168514752520) (lf 141302345490649) (lf 141302345490649)) (lf 3506497)) (node (node (lf 88255274414894044026257412) (lf 954855490583167006) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 47834058006599) (lf 90170355646496) (lf 47834058006599) (lf 47834058006599)) (node (lf 15503777959) (lf 828743699054985236) (lf 15503777959) (lf 15503777959)) (lf 3187075))) (node (node (node (lf 40133852209157) (lf 138548129792016) (lf 40133852209157) (lf 40133852209157)) (node (lf 92487031301390908245950482) (lf 9297978762848117375020) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704470319301) (lf 1071965573368102982) (lf 134704470319301) (lf 134704470319301)) (node (lf 974903) (lf 140753863868448) (lf 974903) (lf 974903))) (node (node (lf 12013723795) (lf 6715425574329711493144) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 1008911877164236864) (lf 1515577) (lf 1515577)) (node (lf 1810635) (lf 891794094777597960) (lf 1810635) (lf 1810635)) (node (lf 3244301) (lf 1153055658179723332) (lf 3244301) (lf 3244301))) (node (node (lf 31338296188937) (lf 105565330604086) (lf 31338296188937) (lf 31338296188937)) (node (lf 4362592311) (lf 1098963530625744908) (lf 4362592311) (lf 4362592311)) (node (lf 1876131) (lf 140753863868424) (lf 1876131) (lf 1876131)) (lf 3490125)) (node (node (lf 10847144912192639614982) (lf 864777995108745246) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663051) (lf 135250333057056) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 140751985082388) (lf 16040943819) (lf 16040943819)) (lf 13087408144)))) (node (node (node (node (lf 1335429) (lf 1597518) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 1135001675372658732) (lf 1400875) (lf 1400875)) (node (lf 14832738501) (lf 1130531060959739942) (lf 14832738501) (lf 14832738501)) (node (lf 1135037413930401964) (lf 1153030366324899862) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 95117487743115) (lf 864770298527350800) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702322573461) (lf 9298167914032467279916) (lf 134702322573461) (lf 134702322573461)) (node (lf 12618104422856248672326) (lf 1130534363923857512) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2072827) (lf 1153029267886997542) (lf 2072827) (lf 2072827))) (node (node (lf 954862087049461892) (lf 98966650126366) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115288604825) (lf 137998775795720) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101305045) (lf 17180131336) (lf 15101305045) (lf 15101305045)) (node (lf 3227941) (lf 1099005866923688040) (lf 3227941) (lf 3227941))) (node (node (lf 86441664369572614550798350) (lf 14362001480) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1153027620231151800) (lf 747682760227078164) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 1153049057351761932) (lf 16443580645) (lf 16443580645)) (lf 3375457))) (node (node (node (lf 2483200005) (lf 11275624520) (lf 2483200005) (lf 2483200005)) (node (lf 130304812884133) (lf 105564391473216) (lf 130304812884133) (lf 130304812884133)) (node (lf 12322920480632667160590) (lf 1062950677531951160) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16577896691) (lf 1107986671322202144) (lf 16577896691) (lf 16577896691))) (node (node (lf 9961593097067841052682) (lf 98966247473176) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 31339772698647) (lf 9298122882434240004148) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211661586583) (lf 1099009161364930670) (lf 118211661586583) (lf 118211661586583)) (node (lf 210014640652350) (lf 1153030368606601272) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 100615985504407) (lf 13691584588) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548443) (lf 129752774836232) (lf 1548443) (lf 1548443)) (node (lf 778271) (lf 118759604289544) (lf 778271) (lf 778271)) (node (lf 3391797) (lf 1153055660595642472) (lf 3391797) (lf 3391797))) (node (node (lf 53330676293649) (lf 138552693194836) (lf 53330676293649) (lf 53330676293649)) (node (lf 97926681079912863791333380) (lf 882790749182656534) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798663) (lf 1062968268845580302) (lf 7986798663) (lf 7986798663)) (lf 3244397))) (node (node (node (lf 2617368583) (lf 86871082516496) (lf 2617368583) (lf 2617368583)) (node (lf 130854635749518) (lf 117659019378774) (lf 130854635749518) (lf 130854635749518)) (node (lf 8929188018558074372242) (lf 1098986071620747332) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461525) (lf 135254426697760) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 2214731791) (lf 810740302104395800) (lf 2214731791) (lf 2214731791)) (node (lf 135802102669479) (lf 100063074959414) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159866687640) (lf 1044912086343319560) (lf 123159866687640) (lf 123159866687640)) (node (lf 3449251) (lf 1153030369411907652) (lf 3449251) (lf 3449251))) (node (node (lf 7896026205551489900678) (lf 11543642156) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8389140541) (lf 828747552983023628) (lf 8389140541) (lf 8389140541)) (node (lf 17248821469) (lf 129756868476936) (lf 17248821469) (lf 17248821469)) (lf 3195205)) (node (node (lf 99517145063557) (lf 6715389548831227346974) (lf 99517145063557) (lf 99517145063557)) (node (lf 98531217821732469624815622) (lf 138001863180320) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282160193960349040712) (lf 1107966880112705556) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3416479))) (node (node (node (lf 9740205143286557491204) (lf 711647911196475408) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12282388627) (lf 8265006130714777223212) (lf 12282388627) (lf 12282388627)) (node (lf 134705007239381) (lf 1130538759688732742) (lf 134705007239381) (lf 134705007239381)) (node (lf 135805189939383) (lf 972885282657959972) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1220629) (lf 7527091320773662916632) (lf 1220629) (lf 1220629)) (node (lf 35737953558553) (lf 138546787516488) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827019) (lf 1107966880112607240) (lf 1827019) (lf 1827019)) (node (lf 3211535) (lf 1071975471858434118) (lf 3211535) (lf 3211535))) (node (node (lf 119307280507029) (lf 116560447045686) (lf 119307280507029) (lf 119307280507029)) (node (lf 516151) (lf 140754333827084) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 1153003977374351372) (lf 1892515) (lf 1892515)) (lf 3490127)) (node (node (lf 100616656707719) (lf 86868935376926) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772246155) (lf 828752501791981604) (lf 15772246155) (lf 15772246155)) (node (lf 62129722712141) (lf 1153051256911921172) (lf 62129722712141) (lf 62129722712141)) (lf 10603749406)))) (node (node (node (node (lf 1597575) (lf 15033172035) (lf 1597575) (lf 1597575)) (node (lf 1400971) (lf 1008905283852566580) (lf 1400971) (lf 1400971)) (node (lf 15906480269) (lf 1130537658029604902) (lf 15906480269) (lf 15906480269)) (node (lf 7584211047) (lf 140751985098774) (lf 7584211047) (lf 7584211047))) (node (node (lf 112711552868493) (lf 1134986279256653840) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702591025317) (lf 819754095744565300) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104422856248573974) (lf 1130538761970434152) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1711436585663037532) (lf 8781541983078813581350) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 47830836387863) (lf 112160789856286) (lf 47830836387863) (lf 47830836387863)) (node (lf 864792845495894168) (lf 137999715434504) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 16980353237) (lf 118758261948424) (lf 16980353237) (lf 16980353237)) (node (lf 3162407) (lf 1099008065946943596) (lf 3162407) (lf 3162407))) (node (node (lf 999903581552459926) (lf 13690847308) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441906360) (lf 891797948303196180) (lf 140750441906360) (lf 140750441906360)) (node (lf 15906676933) (lf 118756785520654) (lf 15906676933) (lf 15906676933)) (lf 3490145))) (node (node (node (lf 11074117765) (lf 963877534855512118) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877763674276) (lf 117659019165768) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1835212) (lf 1130538758749208632) (lf 1835212) (lf 1835212)) (node (lf 16577880243) (lf 1044942872669356064) (lf 16577880243) (lf 16577880243))) (node (node (lf 87420906365063) (lf 112160387203096) (lf 87420906365063) (lf 87420906365063)) (node (lf 65424633159703) (lf 864791189248278582) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571270) (lf 140753461534830) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224555201) (lf 1108004267937939512) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 118209782161559) (lf 15033761888) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564827) (lf 134150821412872) (lf 1564827) (lf 1564827)) (node (lf 123160269340830) (lf 891820483057057800) (lf 123160269340830) (lf 123160269340830)) (node (lf 3506487) (lf 9076897092324469669996) (lf 3506487) (lf 3506487))) (node (node (lf 1351843) (lf 15033303136) (lf 1351843) (lf 1351843)) (node (lf 117111747289221) (lf 1130531059885998102) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577798375) (lf 1153049057485979662) (lf 16577798375) (lf 16577798375)) (lf 3457393))) (node (node (node (lf 4765048839) (lf 100065222246416) (lf 4765048839) (lf 4765048839)) (node (lf 7583670289) (lf 7527082324569524437036) (lf 7583670289) (lf 7583670289)) (node (lf 51132995510293) (lf 140750642962500) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135041812513980628) (lf 1099005860212703264) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 2214731785) (lf 954855490180513816) (lf 2214731785) (lf 2214731785)) (node (lf 135802505322663) (lf 105558351347776) (lf 135802505322663) (lf 135802505322663)) (node (lf 761931) (lf 118756785373192) (lf 761931) (lf 761931)) (node (lf 3383707) (lf 1098997069488488516) (lf 3383707) (lf 3383707))) (node (node (lf 13745439023113) (lf 12080185396) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559221) (lf 891797947766325260) (lf 12953559221) (lf 12953559221)) (node (lf 942181) (lf 17181638664) (lf 942181) (lf 942181)) (lf 3162439)) (node (node (lf 6641602578041397330052) (lf 7822194193255813709854) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 117661100425350) (lf 16846094368) (lf 117661100425350) (lf 117661100425350)) (node (lf 128108541542568) (lf 1153022669609173012) (lf 128108541542568) (lf 128108541542568)) (lf 3539325))) (node (node (node (lf 2885804043) (lf 864783497096069136) (lf 2885804043) (lf 2885804043)) (node (lf 31339638579237) (lf 918828887218683948) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704738771093) (lf 138004280311912) (lf 134704738771093) (lf 134704738771093)) (node (lf 1112522164304265398) (lf 8781541981979301953572) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10182981059645284720644) (lf 7822284261949826400280) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 4362543157) (lf 1008918474234003532) (lf 4362543157) (lf 4362543157)) (node (lf 2056403) (lf 118757322309640) (lf 2056403) (lf 2056403)) (node (lf 3162391) (lf 8707908146763358076998) (lf 3162391) (lf 3162391))) (node (node (lf 118757524684948) (lf 138550679928886) (lf 118757524684948) (lf 118757524684948)) (node (lf 12953575583) (lf 1130504671069667342) (lf 12953575583) (lf 12953575583)) (node (lf 8929278100447367282850) (lf 1098955282677235724) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359063)) (node (node (lf 15503515783) (lf 86868935426078) (lf 15503515783) (lf 15503515783)) (node (lf 59928551661581) (lf 118758262923300) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722466349) (lf 828744798566613014) (lf 62129722466349) (lf 62129722466349)) (lf 11544059948))))) (node (node (node (node (node (lf 90119) (lf 12885450816) (lf 90119) (lf 90119)) (node (lf 128105521160357) (lf 864785697729937452) (lf 128105521160357) (lf 128105521160357)) (node (lf 12249124504285601103884) (lf 140754334023716) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 139104127590605) (lf 1062931982679539734) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7453250302387237781643) (lf 9297933711458680799248) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025198314593337380) (lf 1008900880974069804) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8117540287063797563540) (lf 135254426697755) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986815033) (lf 1071975469576732708) (lf 7986815033) (lf 7986815033))) (node (node (lf 117108257235077) (lf 1134990677303214104) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107974297) (lf 1135030259722092640) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810525) (lf 107756703186952) (lf 1810525) (lf 1810525)) (node (lf 3359007) (lf 9076861042636729712710) (lf 3359007) (lf 3359007))) (node (node (lf 253979) (lf 117660629778496) (lf 253979) (lf 253979)) (node (lf 4362592313) (lf 1071941932995690510) (lf 4362592313) (lf 4362592313)) (node (lf 7047258149) (lf 8707754992490189996044) (lf 7047258149) (lf 7047258149)) (lf 3359067))) (node (node (node (lf 872488965) (lf 878300893987373086) (lf 872488965) (lf 872488965)) (node (lf 59926403964965) (lf 954863187835650102) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028197556295) (lf 882806692436803640) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040935654) (lf 140748494503968) (lf 16040935654) (lf 16040935654))) (node (node (lf 918828891648401546) (lf 1134986279256702992) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9002857885867424759972) (lf 1008905279020531764) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881991) (lf 1099008061853302892) (lf 122610110881991) (lf 122610110881991)) (node (lf 141304224719085) (lf 1153052357631524902) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 84023517438318590189256710) (lf 10604118046) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 516147) (lf 138001863180296) (lf 516147) (lf 516147)) (node (lf 794719) (lf 118758396182536) (lf 794719) (lf 794719)) (node (lf 3326247) (lf 140753462034542) (lf 3326247) (lf 3326247))) (node (node (lf 53328528793625) (lf 138552156323916) (lf 53328528793625) (lf 53328528793625)) (node (lf 1614019) (lf 1130538756333289492) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 972878684111699982) (lf 1892455) (lf 1892455)) (lf 3342691))) (node (node (node (lf 882795696851353733) (lf 5829855753602429288464) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 16040419495) (lf 116559507521614) (lf 16040419495) (lf 16040419495)) (node (lf 1728595) (lf 138003206406212) (lf 1728595) (lf 1728595)) (node (lf 8389566549) (lf 1062958370958917664) (lf 8389566549) (lf 8389566549))) (node (node (lf 711647915559436422) (lf 10201464856) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 101717107957927) (lf 100060793208886) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 140754334679156) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248813248) (lf 1153055657374416952) (lf 17248813248) (lf 17248813248))) (node (node (lf 118208171532423) (lf 105564659515436) (lf 118208171532423) (lf 118208171532423)) (node (lf 1400987) (lf 698136016963354636) (lf 1400987) (lf 1400987)) (node (lf 193520556818464) (lf 140750642249736) (lf 193520556818464) (lf 193520556818464)) (lf 3350935)) (node (node (lf 10773132750418740527108) (lf 819747501761806366) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026937276495052932) (lf 1130538756467507222) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 972859992816402452) (lf 16040911015) (lf 16040911015)) (lf 3424633))) (node (node (node (lf 13355901063) (lf 117657408552976) (lf 13355901063) (lf 13355901063)) (node (lf 1466419) (lf 819749695013699628) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 1130531063107223622) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 1108016358136594464) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 7895981166252251250712) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 9298113881832055013440) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765570287955020955674) (lf 738671705165299720) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3326217) (lf 9076861041537218084932) (lf 3326217) (lf 3326217))) (node (node (lf 18143619751945) (lf 123157382692916) (lf 18143619751945) (lf 18143619751945)) (node (lf 16980091053) (lf 1062934733606715404) (lf 16980091053) (lf 16980091053)) (node (lf 1925349) (lf 1108015258624950280) (lf 1925349) (lf 1925349)) (lf 3391821)) (node (node (lf 1368103) (lf 819741998432305182) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 134150821412896) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 1071975468502990868) (lf 16040960235) (lf 16040960235)) (lf 3473791)))) (node (node (node (node (lf 1106053) (lf 1597512) (lf 1106053) (lf 1106053)) (node (lf 1044936279962468516) (lf 963864889532268588) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130305886871749) (lf 1130512369261789222) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413930598604) (lf 1153012774138593302) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9887797105876965343236) (lf 7084369458605781860368) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 101716973740181) (lf 9298113870836938735660) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834291348) (lf 1062977065811017832) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 206716105818168) (lf 972885282792177702) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 954846693886673028) (lf 1134990677303492632) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115288703145) (lf 137998238859272) (lf 106115288703145) (lf 106115288703145)) (node (lf 6241820749) (lf 129749620097032) (lf 6241820749) (lf 6241820749)) (node (lf 3277089) (lf 1153056757825585222) (lf 3277089) (lf 3277089))) (node (node (lf 1302559) (lf 13690830920) (lf 1302559) (lf 1302559)) (node (lf 141300197744825) (lf 1130485979774369812) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852564517) (lf 1098997065730392076) (lf 7852564517) (lf 7852564517)) (lf 3490139))) (node (node (node (lf 1409392645) (lf 954870333990141982) (lf 1409392645) (lf 1409392645)) (node (lf 59926403915789) (lf 918839888374759488) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197523471) (lf 138003206307896) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584194665) (lf 118759604289568) (lf 7584194665) (lf 7584194665))) (node (node (lf 43432789811215) (lf 86871619387416) (lf 43432789811215) (lf 43432789811215)) (node (lf 9002857885867424645268) (lf 1008905279020580916) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441649815) (lf 1130538762238869612) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445872513899808129212) (lf 1153029269094957112) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 100615582834835) (lf 12215189558) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564861) (lf 16846094344) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 140748628738056) (lf 6376054815) (lf 6376054815)) (node (lf 3244337) (lf 9076861061328427384936) (lf 3244337) (lf 3244337))) (node (node (lf 35736342700049) (lf 16912449614) (lf 35736342700049) (lf 35736342700049)) (node (lf 1613893) (lf 747682760361295894) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 8560181040999756775438) (lf 7047274535) (lf 7047274535)) (lf 3342697))) (node (node (node (lf 2617319431) (lf 7084234350616960499728) (lf 2617319431) (lf 2617319431)) (node (lf 130854635782310) (lf 1008922876038611028) (lf 130854635782310) (lf 130854635782310)) (node (lf 14295916691) (lf 1062957274601717828) (lf 14295916691) (lf 14295916691)) (node (lf 139104664576213) (lf 129756868476960) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1140973581) (lf 711652309242986520) (lf 1140973581) (lf 1140973581)) (node (lf 105015777091735) (lf 1135007169977581622) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622493337) (lf 828739301008310280) (lf 123709622493337) (lf 123709622493337)) (node (lf 3195139) (lf 8707755023276515573828) (lf 3195139) (lf 3195139))) (node (node (lf 7895918115861830975622) (lf 116559775957036) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548349) (lf 85221546655756) (lf 1548349) (lf 1548349)) (node (lf 17248821471) (lf 1107994367903711240) (lf 17248821471) (lf 17248821471)) (lf 3522881)) (node (node (lf 99517413531813) (lf 1008898686111711262) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630151028807) (lf 91269867290656) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870068535266164902) (lf 891794094777696276) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3219847))) (node (node (node (lf 40133852274697) (lf 6641539514444890226704) (lf 40133852274697) (lf 40133852274697)) (node (lf 12282405043) (lf 7527136367765052981292) (lf 12282405043) (lf 12282405043)) (node (lf 117112149942421) (lf 1130534361642156102) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986667575) (lf 140753998102560) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 7084360455804573614104) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558581) (lf 1135012667536048192) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056413) (lf 118757188075528) (lf 2056413) (lf 2056413)) (node (lf 3260685) (lf 1153056757691367492) (lf 3260685) (lf 3260685))) (node (node (lf 10330428900450345598996) (lf 12214403126) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4362592287) (lf 1130537656284774412) (lf 4362592287) (lf 4362592287)) (node (lf 1925351) (lf 140753998102536) (lf 1925351) (lf 1925351)) (lf 3408207)) (node (node (lf 12282306727) (lf 8265006123018195828766) (lf 12282306727) (lf 12282306727)) (node (lf 5302231115) (lf 138005219033120) (lf 5302231115) (lf 5302231115)) (node (lf 15772246187) (lf 8707908119275567382548) (lf 15772246187) (lf 15772246187)) (lf 10200834072)))) (node (node (node (node (lf 1138823) (lf 14228676692) (lf 1138823) (lf 1138823)) (node (lf 1417387) (lf 864790095776448564) (lf 1417387) (lf 1417387)) (node (lf 15906480325) (lf 1062940781927301158) (lf 15906480325) (lf 15906480325)) (node (lf 9298226494919463764140) (lf 1044953870872936470) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112709673787531) (lf 8265006115321614434320) (lf 112709673787531) (lf 112709673787531)) (node (lf 103916265447589) (lf 1135001672419770412) (lf 103916265447589) (lf 103916265447589)) (node (lf 12617996332616565440534) (lf 1099005862830047336) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2056435) (lf 972886382303821862) (lf 2056435) (lf 2056435))) (node (node (lf 954862087250813060) (lf 100066161770526) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 864792845495992488) (lf 10402136072) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 15101305037) (lf 747687700647411720) (lf 15101305037) (lf 15101305037)) (node (lf 3260709) (lf 1108013066178445416) (lf 3260709) (lf 3260709))) (node (node (lf 86441664369572064459407374) (lf 15033172040) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1153027620231151800) (lf 1130494775867523092) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241477) (lf 9003074034455920082956) (lf 15638241477) (lf 15638241477)) (lf 3408225))) (node (node (node (lf 4630683653) (lf 878301994975412276) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 112161460944968) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322920488879339945998) (lf 1071957876786708536) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443662547) (lf 140749836845088) (lf 16443662547) (lf 16443662547))) (node (node (lf 9961593097067841052678) (lf 100065759117336) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 65424767508519) (lf 1135006070466281524) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164759) (lf 1130537662861443182) (lf 135804116164759) (lf 135804116164759)) (node (lf 210014640521278) (lf 1044953873154637880) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 118208171548823) (lf 1376334) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056381) (lf 138004547862536) (lf 2056381) (lf 2056381)) (node (lf 15101321431) (lf 1044936275599491080) (lf 15101321431) (lf 15101321431)) (node (lf 3359031) (lf 1153056760107286632) (lf 3359031) (lf 3359031))) (node (node (lf 10625756967207516176400) (lf 123159664394326) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 97926681115941660810297348) (lf 1130511268676403222) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798631) (lf 1098997065864609806) (lf 7986798631) (lf 7986798631)) (lf 3162479))) (node (node (node (lf 4764852231) (lf 11275468816) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176328683662) (lf 123156577517664) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1744981) (lf 1130537660042870852) (lf 1744981) (lf 1744981)) (node (lf 139104664461493) (lf 17181638688) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 18143082815497) (lf 819747501359153176) (lf 18143082815497) (lf 18143082815497)) (node (lf 135802102669463) (lf 8265105215404137693238) (lf 135802102669463) (lf 135802102669463)) (node (lf 123159866671256) (lf 1062926485121237000) (lf 123159866671256) (lf 123159866671256)) (node (lf 3482023) (lf 1044953873959944260) (lf 3482023) (lf 3482023))) (node (node (lf 7896026205551422750854) (lf 138550008840236) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074925) (lf 1130504670935449612) (lf 4094074925) (lf 4094074925)) (node (lf 17248821465) (lf 130856380121096) (lf 17248821465) (lf 17248821465)) (lf 3227973)) (node (node (lf 125905424130181) (lf 7084324430306089467934) (lf 125905424130181) (lf 125905424130181)) (node (lf 98531217821735768159698950) (lf 108862053597216) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638249700) (lf 140747420729364) (lf 15638249700) (lf 15638249700)) (lf 3441021))) (node (node (node (lf 9740205143287027277830) (lf 8264852992934283558928) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16308953267) (lf 864785693971841068) (lf 16308953267) (lf 16308953267)) (node (lf 121510599237781) (lf 140750777180230) (lf 121510599237781) (lf 121510599237781)) (node (lf 135805928259798) (lf 1153029267752779812) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 46732801155093) (lf 864774696171208728) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543159) (lf 112157702864972) (lf 4362543159) (lf 4362543159)) (node (lf 2056415) (lf 140747420631048) (lf 2056415) (lf 2056415)) (node (lf 3244303) (lf 1098997069622706246) (lf 3244303) (lf 3244303))) (node (node (lf 119309428007063) (lf 117659958689846) (lf 119309428007063) (lf 119309428007063)) (node (lf 516127) (lf 698139315632504846) (lf 516127) (lf 516127)) (node (lf 1990891) (lf 738667307118886924) (lf 1990891) (lf 1990891)) (lf 3375445)) (node (node (lf 127004935774343) (lf 9298077834343338311710) (lf 127004935774343) (lf 127004935774343)) (node (lf 1053954476615417994) (lf 882795697320525860) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792478765) (lf 1153052356423565332) (lf 68726792478765) (lf 68726792478765)) (lf 13087522846)))) (node (node (node (node (lf 1204363) (lf 15033983072) (lf 1204363) (lf 1204363)) (node (lf 1925291) (lf 1135006073419169844) (lf 1925291) (lf 1925291)) (node (lf 130306960629957) (lf 1107976778201088038) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584211023) (lf 1153049058022850582) (lf 7584211023) (lf 7584211023))) (node (node (lf 112711552835717) (lf 918813496337596432) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702591025301) (lf 864790089333997620) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038389123694614) (lf 140753058881640) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1711436585663037500) (lf 1153030367398641702) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 47832447000599) (lf 10603839518) (lf 47832447000599) (lf 47832447000599)) (node (lf 864792845361676440) (lf 91269867290632) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 16980353229) (lf 1062939679260966920) (lf 16980353229) (lf 16980353229)) (node (lf 3211559) (lf 1108015265201700972) (lf 3211559) (lf 3211559))) (node (node (lf 999903581552459918) (lf 116561923440716) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 565315) (lf 138003206012948) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 1098956382188863502) (lf 15906676901) (lf 15906676901)) (lf 3514795))) (node (node (node (lf 13221601413) (lf 107214598438966) (lf 13221601413) (lf 13221601413)) (node (lf 1062944631225090188) (lf 123156577386568) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1671312) (lf 140754334187576) (lf 1671312) (lf 1671312)) (node (lf 16309182643) (lf 1107993268392067104) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956871) (lf 10201186328) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855654) (lf 7896071254737473241142) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8191327264458147414166) (lf 140754334629998) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249042656) (lf 140751985377336) (lf 17249042656) (lf 17249042656))) (node (node (lf 100615985488019) (lf 1376368) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056383) (lf 138005084798984) (lf 2056383) (lf 2056383)) (node (lf 1843297) (lf 118760409694216) (lf 1843297) (lf 1843297)) (node (lf 3522871) (lf 1153056760375722092) (lf 3522871) (lf 3522871))) (node (node (lf 1368227) (lf 138553498501216) (lf 1368227) (lf 1368227)) (node (lf 125908377182341) (lf 1062934734277804054) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257863) (lf 9076861011850404134926) (lf 15638257863) (lf 15638257863)) (lf 3482023))) (node (node (node (lf 10134610055) (lf 105562780467216) (lf 10134610055) (lf 10134610055)) (node (lf 7583834129) (lf 7896017206044386557996) (lf 7583834129) (lf 7583834129)) (node (lf 64327135043605) (lf 140754334285892) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513980596) (lf 1108013059601661984) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9731956877) (lf 963862689435271192) (lf 9731956877) (lf 9731956877)) (node (lf 135801968320663) (lf 105560633049152) (lf 135801968320663) (lf 135801968320663)) (node (lf 761883) (lf 1044913185854963720) (lf 761883) (lf 761883)) (node (lf 3178761) (lf 140751985475652) (lf 3178761) (lf 3178761))) (node (node (lf 31337759301653) (lf 112162266251316) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953559213) (lf 1130512367516958732) (lf 12953559213) (lf 12953559213)) (node (lf 876647) (lf 1062977062656868360) (lf 876647) (lf 876647)) (lf 3211591)) (node (node (lf 8412526040113757855906) (lf 7895981169550786134046) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 126457193447558) (lf 127553751547936) (lf 126457193447558) (lf 126457193447558)) (node (lf 15638249640) (lf 972886381095862292) (lf 15638249640) (lf 15638249640)) (lf 3359103))) (node (node (node (lf 9597722763) (lf 92368640999440) (lf 9597722763) (lf 9597722763)) (node (lf 31339638464533) (lf 7822338316140471222316) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206597) (lf 129756868862060) (lf 134705007206597) (lf 134705007206597)) (node (lf 135805122822326) (lf 9002902910864219226148) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 99516071190675) (lf 864774698855563288) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825639449) (lf 9298167931624653324364) (lf 3825639449) (lf 3825639449)) (node (lf 1728667) (lf 1044917583901540360) (lf 1728667) (lf 1728667)) (node (lf 3277079) (lf 9076843028238220197958) (lf 3277079) (lf 3277079))) (node (node (lf 972878684850667668) (lf 12885491776) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564855) (lf 882790748645785614) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 1107962482066194444) (lf 1876069) (lf 1876069)) (lf 3408215)) (node (node (lf 8486322021408760414342) (lf 7896161313535881281566) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12249124504285601153092) (lf 1044925283906158628) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68726792233005) (lf 882787994900365334) (lf 68726792233005) (lf 68726792233005)) (lf 13087637548))))))
set_option maxRecDepth 524288 in
private def p33181 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14474c505d8376058415e807120b707b482cc6d90dbd415e07784a508a922a619a8504911b059c422488b91522234323888a9153192432588a8a0ab01cc389c71320a71f3c370472f8f821cba828c5d503d6413e36c87a88e571f34395504d87420f4c3efc0730eba1f3436f47778fbe1f843bb504b8032007c0635049842e0932823c7d70ef71f243bd50458afa1a5c31d8504a087407c43550418b7617627d1c2f906022ae20e6c1b91f4607323e3c7d70d1e1b5636a87c6a07f0e7c1da503d8e2240ee3e6875ca0730adc51150378372072281ac97f1236069445d4dc382ce05840b68dc2a0672f7c5d0816716612e365c68b1302b62c425c6c16702c22e32818c5bb0bad40b634b902ca05f1bb438a502d8c6e1412815c6590d5902ae073810e814f029c00880aa93eb0e044fa5029830e0dcc08d81928c9f1954327857ca04f19ac359502586b617fc35144078f3a1e7c3a6419d83120672201c40309ba101a811c5090a81408624c8fc10e11407e46381a3124d1abe0d881ab115d0e7646281af1311045e28f86ae82230444009811687370e74197839aa03b010c1e146d188a6008400c84c1097e17241ef46cf801a1b44367501b8bda0fda80cc081081a02921f1c06707c5405e2a286b9202b3d5c3ca47058f921c121f1c3a9097617241f150138b2e0f02808c5990406176a807c1bf05a608140ff500d8b0e07227f9c3a91fe5402e225811487c312b41f0447f88da11fc2824ff785be3fda804c5950bb1401e13b834ca00b09bc17143dd87520f72801c3a7037a01140115001889614127ffc21704751be63e786f88f6f1f343db4b8997122e1c2824ffd9ff21eaa7fdc5a5008a0f123acc7930eb13fe63e787129fef18d433e43dd895e0f727fac5bf1fd13fce25783e09fe303a41a64fef81ce1c6e02082a302251b4e369871a810f06340434fed8106031a7f5c3a907b93fa61d483de9fcf17147f2c5cd049d3f861d48fe08db71c342a286db0f413f6e00f81568e0f3f6c3834f6d8c36094a3b9cf6d0ee53f8e2f386269fc317341ef4fdf81da05327eec0e702993f6e3f087949fb3040408380229faf15dc32f4fd5842e094a7e9c51b090d3f461d483e29f873f0c2a24fcf875217341f14fcd889612323abc7570ddb1f0437646fb8f721bea3dac7c10f693f2e31a865c9f931a543574fc78f9e1d527e2c5cd03fd1df63f0877c8daf1b5c3b947298faa1ca27e1c7d30f2d1e163cf87849f831b543c0473d8f0a1e7c39e4fa38eb21e4c38c4f418a3e109272ec35f1f2d2bd63aa87cf0f551cde0c4818d018d182e32483590d410dae2a7843b06d63e8c39b860a913b179c30847379f820e4c17689331e9e0c5418488611322257445d896f0a62068c1ba866d04d2246c35b8189033a1f9408c86d50e760b02305cfa30d7a0dac21d85570a9e145c4998fc107263d3c184860b0ba22664316862f1c9e102c44e8e530e6e39547288aa98b863eec33c489d8b36197c34b86371f762f9428248918b86189a305c60b1f7e2664448859b14f639643158e5a91232f845ef86650cbe11347dd85051cb6102c3158e588c17182c2b485710bae3932305c60b113a2aa472685d703e616ec4488acd842e093a554c6790ade16f42e585c31cb6093c31582170c22396244ecaf515522b34324866d1cba39ac44cc5bd0bad182e2b28a7b0cf2182c4488af515522b34324866d1cd52246448825d1131182e10b860b03a608f244cc89d14b629e453386490c3e19b47a048919132224430f866d1ccd3f061af899910c209744a44fbf8b2a197c2b885d69f7b159433c45e19c9a1a2471745df8bbe15942f04fbb8ae215dc3134a7b8aca159c313489d913a097453d4fb98a623da27dbc5c30cf11eee3ef87e10f753ed62dd85de8f7b1b5c3de4fb38d6e3ec67ab87d09f5f14c430f86b29f5b0d7c1c94fab86be3ea618a83929f4f0c447a64fa586460b027d1c43b1f4325fc7cfcf9b13313e7617582578682095a7cdc25f10c13e660e081c306993e567ca838c9f2f085c1204f959e921ae27c9c71d0f9a1d4a7c8c6851c5d3e3e1f985049f1b0ccc1274f8b8d2a0d9c30686b08e6f1a0c72646dd8dba1cdc1604af386da2bca7c4c74b07193e1e1b18217039e3e0c7c2c41d04793e0e0e7836304753e06062819e9eff03bc0ce47358faa1cd27bec3ab075a14127bdc44909313de61468f709eef09bc7b84f7586aa266a7b8c21706c60d323a5c7d30e952bce13482c095bf0c340c04add8212060a4fac189026a06724f5c5950bad1e8e2d083c68e171c4436cc7cd0e390dae21d8f7110c21e8c1c1825f06d62bcc4fa8187015e14cc0ca870b0db21fa41b586b70cda0dfc56647a38f460dec56f47a38f460dec4f547a3831e0df43d149eb95ba27ac7b9c0af1eb93dc621d837b10c23dc40d4897e9ee33dc44cc474f8db61d3a7b8c43b06f6218412f87a29edf187c298866d0d651e8e1c189ea8d9b1b343d185629edb1efc3f34f6b8a6a1ae27b4c61f0d713d9e07380229ecb06240cf4f63889612223e9c7d50fa53d863a48f5f8fc21c1a7aec533030e187c1bb86b9032a3d6e3f48f598f3e1c2a7abc7e10fbd3d561c98f5386620b8a7a8c4dd086d3d3e1878f4d86ba0e4a7a5c36304793d263ef87e10e913d1e29285448a93061c294836f0325151e2a484d90a8d) (ReplayFast.packedGroup 6 0x1e362969026832b061c0ca41c78372071a0e5c1b903950ece1cf83b287730e7c1dc478985de2bca0cbc187032d064e0c3819283d306ec0f443d587420f523a8c3831f010f5e1d083d68e7f1d4439f470d8ea21c32399c79f0e651dd63cf879c8edb1e7c3ba47478f3e1db2373c7470dcd1d8e3c987628de31e4c378476b8f7e1daa2f2c7d50bc91b2e3ea86ca865b1f5419647678faa1d9a3a1c7e10e851c3e3dc870e84db1f3c13646eb8f9e1baa006c7cd001917963d885e48ac71e9c2b144e78f22139a3c3c78d09cd1d0e3c384e68e671e3c27346cb8f12139a196c743065909b6399826c801b1b2c00650b98d4e166c85c512f8b8a0f6a879c05721e5432e02e90ca855f0ea4157509d837a427283dc69720f507262c581c8a0af0eb482b506f80ba41ba80dc3ab2035045e34a8116a03b0e9c80e501386f63eb21eec06707b940461d390129fe7019c7f946ad8b824042079c18b01e5190634b864087ef0eac1fb4549835a15220f2c1bd03c9078e0de81e283bf06f40ef41e1837a07821e1c3a707850f261d383c88be31a642f846ab8d2a1ab213cc6950d55070e0e1827888ab0eb422a41dd837a07720cdc189033506860c481a0833306240cc46b18d2a1ac21e2c3a707890f061d383c0a01f01948074ffb874e3fea7c5c51f1f1544b620c83c4a2570d0419d82e2a25319b442e5127889612f2121c12d004508fe11f8333048544960869123803e0282828c5c51fd1413e2f3860e884316742104f7786fe3dda089c27b02251c9e3a38726a02f13ac25e4781858e0d323aec5c30ced1d560dd862d20a10f4e82785d4876f149c80b43b5806e0e843d587a90f9e1f343aa875d076a0edc1ea83d308ba116c29583ef09ce1e0424c50d9837e436284fc5c9213d44863cb87798faa1de288fc27b01f54476816850501de115288dc0691f9d426e07585048903120484d5119873e0eda0f6c1bb03d9445e16b867aa19306ec86490f2a22b032c03950d58b3643527e2c1bf1f891f2623d817909a51e2e27387818f021f243c54fc585a63f12889c5af03d544460318fd0a21f1614886c5a90c5a1752885c0d900e5437631a85a121b943662e590d8a213172c33b51078bd21412882c5e70d4e183a3d7c6e70f5e1752881c7af0dcd440631785d4a1ff416403850e189724382874c06721d143f62358504a1f7146c24443df875201a41ef47b38f9e1eca379c7cd0de543ae116858907fa43aa851c05102ba0394851471d8e3a098a851c2bd0926428c865472b83761caa87cc47909a543de2cb90cd88f643323a0c7e10e820cb20f5c1bb03d543d62c98076a1e716c4217906ca1e318d433c448f837e3f12245c48b09d6123a1e3c3a7078d1d8683686f781661bdc3b0472b83d6099438ec72b0e3943be2ee85690ced43b61bc82e106620e4a37ec7cd0df910861d3842085330a7c23e8662851f0a64147834c80f306ec03c50eb8bc61802094c0e5025143a62df8ff2a1cf15cc2ba8022a1cb0b241a650e387420af437290cb217b42f43b14421807e108c1e244118842104428250e1896614121f0c3a90b7a0f8216ec13d03010b6616c82dd06991e963e787a50ac507fe0df81fea1bf165c2ee50dd89060a7c33150db803e02a2839c1bb009e01e62db907280ef179c309400180ee000403c50d985aa07fa86bc39f005a0eda866c3a721991316262860ea1ab18d4353865ca1a7087c1a65053a0a61d52868c1bb0b6e0af40f650cf8c6a19da866c043078d432e0dd85b903d9403e2e0900ea0b706ec0b282b520b601da864c763217a07aa863c03b01554316007801d0b4211e41e350c38eba05943e686df00e9430623d810ea17f3f1c3af50bd8f261c9285dc4ab094a141285cc611098b15dc32e44c3898613cc26250b780d23f8285ac4cb2167112c26050b18c6a16842be47a3874e1e8a857c2bd21491b962da849307a90ba63c986e485cf0b9c19c82e8a15b014c0c88126a14b06ec85247c18e421bde3e086f6a157004c007814ca153003c0a750a7837607ac82c8074a14b16bc02c81ec87b70ea41ed50a382521c8c37fc7b90dfd0abe03183de85570abc19882aa9f8b01a47e250a1826e14ec260509f895a0f6a736c5970bad389e717815582d637420a8c15500320542332ce6d1c4e0a0c6eb466181ce043230cc6650ad2198230ac6190ace1852573c6490c962b9a84ec5a503c9426e2378504a13301fc05050978c6a197a84ac5a10cbd067e19a832f0a72067a849c37f05c1363e6c78da69b17039c0a74d839b16360a6c7cdb30d1236da3d7c7470f5d362e6c786891b1507260dc8031045e0722848c07f014919fe34a86c28cf719ec2b8867ea11f183435f4f7f83123dfc282508d86f63f52843c33b04791abe35790868e8b1fac19687510e89422e16090898fca1cee3e4873aa10f23140d18924a10b19e433b82df097d420e16b84be873b0e740da81b11171420684081af035222ba840c8b90346246283fc07f014541f60c680a2a0f71134320507980fe031a83bc1c10432008a826c051209941d62dd8626a0e70adc0f6507186f60e4a00dc01b0af941be2dc906d87420f4a794c3a7078a00441fb4ebd9e521a2475e506b8b8a189a834c3a100ba0f52833c26f069941960bb814ea0c71a1475b5061866a0d1c11d505f837e171c2be4e99809e)) (q (ReplayFast.packedGroup 6 0x28248d380730dbe1bf436c80e300163cbc83c91af031e124409391130256059475282b11d8a080424751af80c63f442e69140a34f0e1c6b3510d807a28246b3804b1e72002c79785a90c5a034c03986e305d21cbc3d68263214e17541118ee70b0642741518f3c876b3ce40058f2f0b52359c1da80c9221a2824826510d885e037c6df43b59ace014479c800b1e5e16a4655910d004a00fc01d8ee71be616148d385d50f5a0ba41da815d00e9469e0058f2f0c5a3ce28a0d1131d4944366b38f3900163cbc2d4910d1b7e10bc504918d209944366b3910d005a469a886cf391ace01440058f2f0b52398c8a0906d0856109c1ea8089195644346f9816700ea1b847e3918f234f3b9c8a8c41920fd443679c800b1e5e16a46b380511cc645041ea849120da10ac21380891956443478f847d21c63b9c8c7875b0dce01d40ac915109a1463e2c28728a21b3ce46b3805100163cbc2d48e63228241b4215842707aa3c7c0058f2f1e7a160c0448cab221a1eac7e387291dce458620c915b88f64072886c00b1e5e3cf42c1910d1e7145066b380510eca1b9c50480dd00e528266b3802b005a3a34773876b8b4a1efa005cd6700160e1e06e8e628567165c3df400b80163ce46b38caf195a0e1c78380510ed645841f38d991e3e3b9c01390f71be6282437086df1ff21b6405a8ea50b8201841368e8d045245fc0e3858f04fe3cf41598ec4941343dc6f98d671b32009c8cd80708ed73ce41c38f070b62359c028876b1dce165c5048ea503d61c9417487bf00e6009c6cc4a098ed63b9c1c38f071ace01440058caf195a0184504826d808a09b2504c5970f7e36646b38e8d005601cc3708ff9047e08a48bf81c71412163c1028f3d1d8a09fc6f987c18086438a3dfc03f0f7d1dae79c83871e0e16c46b38051195600b48268073084e10ac37086df1f8e3fe436c903b016a0f5475286ad1d1a16448bf8729a23240fc28784490c3b10142aec76b0f0d0e1e8d4800a85670814804427d8b1e45fa136c20322b502d62d981ea80173ce46b38dbf01a6002c762826d0db21bcc0598ea5201e38848a0842f016909b60058ec504da359c069804b1e721b7c374807300e20acc6cc807b04fa37cc8ca815d1e0e38842d8842f201e1f04752427d856636646b383871dce0f9c13e8f06870f09b42cb804304ca0f1474683f904520242159d1611e0e359c13ecf1f21d2463a136cd67004a00ac0148e8d1be60996103859904630a6c0f1400b9ace46cc6cc800b004a00ac0168e8d1dce16643df40b5a3223c1a005d1b31b32359c0698f39009646c436f903b016a002c78340b5a2c243ca059c5b30f4d01f614091a680173ce46558d6701a646cc02591b10dc21b7c371872f235e1bcc05a80b30016002403e82310db218740f591911d4908c67fc826304ca0d4c1c583870a6a1adc3f187e90e520cb47ac823104fa064c0e582b30aba09b28d9cd6701a6012c013807b23621b7c37991af016546c66b3807300e205940b58f1f1c4237cc87490f71e0e0f9c77351af9ace034c0258f39085e46bc7838e211fea059403480711d4a1b7c2d986d90f4d46be2178f07235b019c7fa51ab8b2240fa8d4c5bf055d469e2c781caa34b09bc17247178e2e03ea8b0cd6722c20f9c01f8ee6a3471bec39151a182da398a8cfc5971dcd4676039905903d5466e0b38e62a333035c73151978b7e17728cacd6702ba464e71090e91e3d46460348ff4a31f4624710518d81a2398a8b0cd6707ce45828c5cd672313058473145d98b8217628c3c5df1e5d461603d808ca30740fc57a85d4a3030fe421e5141a282398a8bfc031045240da8bec03704fe072a8bdc5a303c545e6137837f05c945de27484c0a2eb15947f4517386c63e5a8b8c1091ec545be09880f2a2db16640f0516b86f63d3a8b4cff90f5617528b3c7150dda02328b2c05d22c716e40f551619dce165c3df515f81b6398a8aec19110a9456e2e0859903fe078c7bb81e0a2b316940f15157867609028aac5a503c1454e1fc843e8e2f1bec38b51518aae3cfa8a7c6891e79044e01c91190396115c08950fd8b72017436c81ea88ef11dc87e4ff78b963fda8a6c30b0725452e1bc83948def015c37b90f2a0f709dc83d40b7843e15f205ac0b7000e02d28a4c4830791451e2b7860ea283014c8a0514586fa0e623abc58900f600cc11680910eae40fa8a1c4f3090d45060c880b6a27f1bcc058513d8a3209e289dc2c902a544e62e28fd0a26f1454243479f8bce1e7a89ac10301e527ce2c6911893cf279c4f9811b1591279e08f811d13cd44ce0f690bd07a944c619782eaa25b0df40cc50ef8b7a43ba867c5bd219d44762ad903ea20342fc1ea50eb8a72066a871c4830f452fee5fc8bfb0a093e761bf8f9ca193429c2c280370f563f1c88c50b180aa444a853c5850ba9421685e90caa0c7164c2eb46f58b3a0f12047c08f0dd61bd282eca7b206140ae7dd875ca04f14e47b2470f8b763f8a0dbc07b005e023c0db870f0ddd1f0605987c103d540362df8fd09f033df488e4af38b9642123f0c04d20b91f5602790a68eab16bc3aa47cf8b0244023e6c5b1219117862f08e528f7f0e9c89647b98096444a3d8c62b21d51e9e02781ea8f3f0e9c858479d80ba438a372c3a10dc91e4e34190628f2306e4806415582da05523c7c6952055) (ReplayFast.packedGroup 6 0x282601580d920aa46d2150c1c50542002400589f38496083243fc00b0b8a0abc00443df81b20002150d18707be0a84746858710fe0324221843f06d63cfa43fc3df1ace0a84746802b001600241258ea5009e21fc03980df0dc228246cc43df8012002c6b385db1e0e0fa41ef8f2e8bb7018c82843df801616ec2ed42a18016359c1ef82a120a23c1c1f489f285430f7c00582a120a23c1a150c00b054227ce8e48f2e8fab117c4f9478789220ac489942a19ace002c004824b1d4a013c15087870faa37cc0208cab05363cf40f185830b4a3b9c01680750dc23f1c78f911902f2192c46a47d58542002c004824b1d4a16e43ea8d668f0f002c004824b1d4a16e47628d6705421e1c6f987d580521f523c3ccab229d0a866b382a123423b12150cd6705420a6c8cd8df2854305648c58e21054244346f942a187be06f4004804101ce0a840f181dd0ad6008c83b807f04810f7e6b3800900be38848c483de8dfb10dc36b878687bf002c004824b1d4a018c78385b91ace013c8e38f2f07d20f7c39281ea87bf359c1748075022700b401391bb1dcd002637e9195237e00246b38dbf0096438c773802d239a01cc36f86d907be3a940f586fd0012359c6df804b21c63b9c01691cd00e61b847fc8fc7232a0f7c752855b0b7216bc7838f2f04ca3a348bf8d990076044c00c8ff48dfb3b140048d671b7e012c8718ee7005a473403986df0db20f7c75290b123263cba004cdbf1ace46340058d6721c63b9c1f58f2f0b760f9c78383db09223c7c8748e211b7e012c79486df0de61bf47318161032242b400480b09e53438c7738d6707ce3c1c78f83eb1e5e43a4710802d1b7e012c79450e3a32a438c6cc91611e3d1ee636f86d90f71438e78f91d51e5e465402190e31e7a160c1ef8ea50b5e359c23d83c70b4a3a348ec871f0f4d47666b380271ff201f40e58ec504f6475e0bc8110a3ab46548e9d0f71e3d474603384c0a39709fc0e3519387be3a946b38dbf0096464a8cacdf31ace4654762816b07be3a940148dbf0096034c8e580711e5e1b7c36c919383d607a42dc82b523263c1a8cacdf3232a472c79751cda39a36fa8d3c5a5234d1cf6160873d0931472e1ef8ea51ace00a46df804b0016034c858872505d201c4039815d07d2388478f8f070b8a3fca8cacd6700520f7c7528dbf0096002c2dd91cb232a3c1c2dc80d303d61c941748073239f0f9c7368ee6a397359c8e58e8d005236fc02580d323623cf42ca9031001547368c68d66a397081c8e3c5992082002a8d8c58f050601c438981ca84cb010413243df87be3cbc8d88ec5238708142ef51b187be3cbc6b391c31d1a00ac6df804b01a646c43708ff900fa471c79e41138b22044a8e1c3df1e5e470c00551c98b32410286dd0db0229471e2ca800b0b8e175a8e2c6390385470e2cc82032081470601d8114a37f05e478f51bd80ca0b4c0ff42a180820a843304cab8082168c15181e287bf002c2e38cab07bd46e601f83c299573c7c65591b91dcd46ee3b58d98a3733cfc2ab843d088610640704cab9e3e16b46b383e91b7e034c0258cab005a1614039904d0dc21b7c214842d1f8e40ec81f83d507f2463c0448f3f236f155c0708440a36b161c8bf51af8102406a8cfcfd1095e3c7a8ccc72f04c53ce62d683e9005632b62c38cae8bb7359c1f3919f0bb50f7e1ef8f068e2f00b403a40e38aee159c331400b9e72002c79780e31b321c5c6568e8d22bf161c2d4862d22d245fa88ac02700964452656cf3900163cbc3168f1f195a0ba43d691ae9f8b08047e24cad995a38846b3915f009e014475291991e0d46ce2578fcea33317347f98f1ea2bf1c5c6b380e31b32009c8cc8072995b1c5c6b380e31b32009c026915f1e3e0ba43d68cad1d1a002c7978f390c5a46be38b8f3900163cbc2d485d5214e15fc2c18ee71e7a11e48d3c045078d457e8c48074995f1ebc0394cad9ace038c6cc919900163cbc2c38d67009a1c5c0718d99004e01cc3708a099ff245fa38bc00b1e5e469c7108a091d1a161c38b4a099ace469c710804d01c636640058f2f07d23c1c78f83eb1dce457c0138caf195a16947fd8045081210541e383b508f637cc0ae80711fd61b7c36c8a08a34f002c7978d6707d23c1c1ee8f1e8e2f038c6cc8d6722be009c02687171e53462403847179ace002c79783eb1dce3c7c1f48f0701c636640138caf195a1b8436f8ff90db2072c5048717234e0ed42048fe90aca15bc79451a7882a11cc1e0901d0b4237cc1418f3c9413002c797806922811c5e6b3800b1e5e0fa47f58f06876b129c250850481c7002c7978d6701c60fa41f58f071e3e3b9c01f84190f7e3fec1e1857f0aca1684746845708f63fcc79e802b1be63884141815d01ca049e38b81ca81c73ce40058f2f0b52359c0718e8d0b0e049c31685d50f5a0ba41c3800082570fe481f4127876a3c1c6b38e6302c23c7c1ee8e2081c728246b380e31b7e012c093918d00e5049e79c800b1e5e16a417487ad0c5a429c2ea8ee70afe1efa071c12b1be600f40de8a09076a3c1c1d4800b1e5e359c03f80630046038c06f9079031e44348d380750dbe1b6437e91af092205040938e20a34f359c026804f1c423a940a08fcea21b466c6b3412ba21a36fc06f8d67007a0ed478383a9037a44346df806300fe008c0738e21009a))) (q (q (ReplayFast.packedGroup 6 0x19ac35b87e30d960fbc4c8473d886e1cf44ae836315e224ca914c1cf0549489e2e085d69017202c4078933039e085c0c1818104123e0c08280ff00ca489604a802295e3073c10982090b82085c2eb859304791cf65689205206a10dc39e82fd1326133c4c8835106de24cc0c180f5133214cc30f86b90fc61cd41448269242225ba39ecad1240a40d421b8af105fa1cf44b7921112651cf6134873ca423085c1bf81ef0412084412781d320612bc622b835104f606a44308ad1240a40d41b7843724220d9c4cd8183030210ec08c80e723820384056899913222bc429987d11ebe065a908c43715a240d40d4886104f6115c908818101ce0454911c09900823ffa908cad1206a10dc0c152098b3a0f1a0fac1f505c110de568920515a240d49049211086d487e29a91baa42309a44ae83131265462e288868f23161a8221bd20905da484421d898f086e266239ec373099a133c4ca89930a5e049433784490e7910de4c883ef0a660dcc336861f0d6e1f943f3873b0dae0b040c88436a423484490f52218f7618c290fcad112fd48760f382bea4370dcc29781250cde065c16092198e761c22805c00f003214dc26684bf201605f290bc5a1078948560308252a42719b435b91c90d1948460d48860a4132b449049034a41f113c079520d83f2482e05f824ca41325bc1868932a40f19ac35b520592fe06b44cb52038b3e078a900c315030147fe3f286d50d2147f60e782a6a3f7112c25f5089a1120afa8fcc64b0d1d47de335866d159147d68f7839aa3e714dc8f8c4cd0ab12b46568901323df0c5449951ed87de10da8f5c43b131d47a6351869f0a22190c324899312ba479e08482a8a3cb01840114f3d8ad23cf28f0c0dd19c12bc634f86a10bf214445784ad195a222ea7d2c7db0eea1502568c159034e2b4456a8fa52069477e17c866d2376191c8e951d9813a09027d2cfa50876265a8d0c99b228b14443054fa5931e265c4cc8fb30a6a0ddc35c87e30fca1f4c39d914507360e4c35e8379133625bc28985f902360be43368fa50d4545161bb82ed15ee1af44cd85130bf2182c351895d06463cbc4b7811b0cda0b027d9c61f13213c1e0338fdc95ab068c4304ad186be40d24fac53913e92ac61c191a0953b0ddc35b89fd9eb606524f4c5c907b50c963b98430844f089c1af832506f60e6435e89c08e8714c4283c3ef1e3d0c96113835f1e0e0c942838555228a249c3a1897b0a6a477a3a1c3250aaa4762192c2271e0e10ec19291e50aae153c3a189fd13d20df48d049fda3c20dd433691e70a622ac44fe82690c160bcc1be819d0fa2046436e4743a3c2061c1bb85350e86479c54e8ad90c1619ac7d94743a3c2479c56a8ad1153a0fbc30587d11eae1d0c35c86b7088e186c33384c1097a0dec10b824f00ce3fa40f9848ea3cf47848efd1df2375479611391e386be2bda8f0c5131349477e4b491dd8fc6471e3e9860a864b4764783832512f53c7e35c8773086d0c9678f822706be10ec78385570a9e0c944d683ef0a2614c48dd87e30ece1de48e3899913660ec432383ff08c217cc2238401188e3114044850504820214843c5ef07ed0c9619289ac990f0ab41a0823c864b25ec1f7851306be14c433691bb0fc61d9c3e991c7190e190c34e86a10be60c943658447090e0a7c15190870725471e1d791c70be60ffa643c485088e112c365867b190d471e1d78ffb0802022411f42279e0e10ec11386bd1382471c4d251db8a22191c35051c78a26255481287d11eae471c4d64227844e47661cd830f127d47567d886a0a3a71a3c8e4c6d50fc91d1e3a387e88e671ccc3f44227844e2c0635e836115ef0dec1cc4a8386f6094a26fc4690a090cb61e6849c844f3c1c21d8a8323922b4457b8aab160214c41ba835704d20bcc32491bb0fc61cd43e982870d421a7c26f8227065947268e489c0a39f19c435b51cd8cda047c16051c9935a2a0c4b4835b0bfe144c78386490d4a1f447ab91c792f646fe29891bb86ea19b435b51938a6e464a8d0c0c1204d467e267919b8a2a15628cac3150735464e264855895073c1c21d8a8314d62a2454b8a610a2614c41ba866d1f66182a8c6c0c104a5462e36a87d6a31317fc4e051878f0a1fa28a7c7470fb545063eb91338daa1a4a70bcdb31c9a064470b510d87ee1412871c23b0436183a856c489090a3d9e02186f49b3301046cc4f3f8b36197c79ec5770c1d3c1e783893f061207bc1084f2f86f20c0c7a64f2988fa186278fc43b1349077602081dc9e0f0de421d8ea507360e4c2ab86bd06ba0d7c4d28fbf0c2a25544e089690bfe192478e4ee78232199c1724ec583de0932752c3090bbd38862cc81de9be7019c7f54d6786f20c2c1cb43878b2245fa150c04b01a601c2089c16b22fa1c4c000400b89d611c47c04009801600242ed8f0702261b7c36c8e208227044c6f982a1070d044e00580090bb63c1c08985bb239e359a746c599206137ce0898d67005a00a477391d31be5398e02f8f669c430a84004800b0496458c7524dbfa2fe036482a487f81ce0452150c00b0012359c02885db1e0d044e0058d6702260124026804f00a238847528f070b8e467a089c11310fe3c1a089c2a11d1a359c0898dbe8e3711f438d4dbf9e5e359c1f483870dbe1b648a080090496002a1c3cd67070e01ca6ccc0eb0219) (ReplayFast.packedGroup 6 0x39b42128c4107fa0ee43238a8494ff16ec73647578dc616ec3fe87570f6716642eb4757845a0cd41a3824109e21ec43588c050eae16ec28184f10f6639b421247b3950a39b43248647008e29740858a7e8f63165481847578b760ff47368bf68e630ff43ab46e3868e0cf412987fd031a0624371873116722c24315822d04c61cb43d98ff90f620724534cb25008a2c6a371c347067a093c12987fd004a1b8c9438b930b1640dc38a872f14d2098c317862b19262da42e091a918da01446df83e71cda314a534c347067a4a0c12946e3868e0cf412782530ffa0cd41208503031613c40c681892006109437187318192031a371c041031a062c801802503124a34534862b0dc6432411682630e5a1cc43d982e90f6201c45cc815902ba05ac5da8c2725330b4c85550c996b20f9c94c46e38c5606340c5900300e61b8436f86e31f8e40ec3978263045a2d645a485890faa2db48648b63040617048044a6996d2314c11683fd141607540f7820114ba29a41798c36a51b06340c5900300a24a649468bf518d94a665fa8b5ca51b18ac11682630e5a1ecc3d88c4117eb17341574b93804a140c27c84f109fe4a1c5a88c0301b218ac94682630e5a1cc43d982e90f622fdc0218b9317ea01c4028929897eb062c0c4815902d605745fa8bad05a6053294dc52924c54a661578bfaa51b169c2e685c117f22ffc028858107d232ba945d10300e504a6026815d02514a2606782628ffb0cd41a3824103160cf40c687fd251a06f40e290032516008c94c9289049d4a661d48347067a2d9c6518c4f18d2093c2d8803304062cd464780d907ce0144039862d2206429a946c7fd066a0d1c120818b067a063412781bf00461ffc943d28d250e2d9a948c1bf049d4a36114822d18014a2e0c5818d25211ff6946928b031606343fe822b045a2d440de8023045a0ea45ae818d031608ac5a8900316b22d4c94a929780ba16e4584802d07ce4a4a94ac347067a0932949c73701924672948c1e1037a15ac01147fd866a0d1c12087fca51f0dbc1c647fd831606343fe87ff00454a360c5818d16ce4a3401181bd180208a419a834704821ff2946d28b16ce305c1d48c6900ba16e41d38c4f00662cd406c83e723394a2e0c5818d037e171c01185798af2189a8b4d1690f214a262b583a9074e4a2411687fea513062c5ac8b5d16a216240f0820104062d545848b63005a0fac028862f0b5a17543d587ad1f8e0ba488c807508ae05640b5810f16914a1e1158b50a19306340c5900316b216a40df90c900460ea45ae83e521e617545a38b090f5a00b402882e900e64a0e0648736a19306340c5900316b200940208b0916920fac86485d508be1eb45b682e90b464a140b58b5504024a0a942c18d0312000415080c9018e2d1a3c7c51d06ca1e3a0d5c1b503554a0e14e81dea50307bc1868210a4ff16742cd8484a4fb1a642f68504a4f707040df824ca4f306cc42252778282051c011527585464092939c21d04a5194632886570af949c62939035202a150a937c3810a7605240ce526d8ae21594331526b870204d40cc52698a7604dc0cd52678a7604dc0ce5265870205140cc47078e0e151a27ac4fb09ea1302931c6db032906ae0d58918a08f144432686a5208e4952930c5e907ed49562248464a4870ddc921520b86660cbc0f8920aa04b168c0f2425583e20822128c255067609427b4c50b1f4a4092563c52f1ed110de563843724a92a6e17e82f71535497e1fe8eaea4bb0dfc92dc1ef225744ac12752598b3207928fcc6b723920bf48fc52578cd63dea92ac94912fe096c4cc47338cd611241f7850f0e661ada563cac71331490628c9240a4a71434305525188a603ca927c37b1f51359e1b086bd1acd47be1b08fc895ab0d8435e8398958f2b5448d8437158e25228f4c4cf15b92b1e9278af7249e47bc56386bd0fc61f4c92885fb06b624cc18a8393067247a2928d071062a290a563d251061614d439e91bb158d3f3e1f18fcf05c549469279070a46f48dc3eb524f86620cbc1a7836106ba24cc18a899b0bf6257432483770a6a1a7c3e88f570d6e46ec333866b12de265409e82e49ed70ddc7b551efa49e47bc1b086bf0735493e8f79070a49b167c0f0524986f63e9a920c6bd1f911d1628986a2850b19b413487450d6d0896112828495ab266448d84372482252456a8b0113352b569208ad506b617ec92487e30fa61a8c28991eaa4973d5c924c73d1321491e1ae8396a48b1a3c8e486b6a4873d6c0cb4f6d815a3db2920c8bb034e265a56acad51175464e28a9192a47f07bc127523d83be168c2cf86b0a477144c8124287865608941435239864e0a22202c3ef080948de3bd8464a46b07e4849523386e2481e2969206a46319ac917c3710d6d10de21b891aa29b0de48a6522da30e1262915c309072548963ba87caa423073c13882a4a40b3d5c81ac52723752b46336868e886f2b4421b897e8eef112433584650eee1ada7b4c377240d2bc604c922490173d5c39ec53306ee3da221bc43715a20dbc0d49035240a218439e864315e2202c4ae864913360d9c28c843b12661ac44cc85f3132214d430f864b03061ae44c98f670fce12143de844b242218c433d86831d79202e0d48861240a202c578c64306de061c26684cf132a264c29784490c8e266c7c5898f0a1e)) (q (ReplayFast.packedGroup 6 0x31b411491b50c5a2f968cc8714967b0cd41a387b904760fec1e7834316122ce458d862d045246d438a872f25122c342d58b2907ca2cb4592859d1962105c02183c1162211e459e82ad050629823dcc3fb068e062c19e818d20061ee459283e516521f7e2d582528f7306340c5900307d60fa46208757a54a16ae1a3833d1fca0aba1fdc18b031a4a7c5fe90030b56009c06c83fb0f721d5c028807305d21eb43ef4bb5a21e43cc5bf47df831210dc5f2910f17a51ee61fd92a08eaf0364013818d0316400c0c48c6d1882443c2c287ab0f5a3f1c174911907be01cc22b8159009e013465e8c0d17722e740a6816b25390fee5fe83fb253e16ac06c8027079e41447f185a70b8e3034027929300e61ee45c046fda0a231021fdd29f17fa16ac06c8027031a062c80185ad00a201cc36f903b199212441fd8c45031606248158c590d0e1b94613906517690fee94f8bfd0b56036401385ad209a014403986df2076332429586e10dd63f1c1e785e70c36167c2c29119207e143c22483f907f6184c1119185030a1bf22d5c18d0316400c1e785f316c22d6401685ab16d24144942875716ba16b402887df199116ae1e7862d250a16aa3abc02d20a24a143ab8b5c97fb4a7c1e785f3068e0cd411d8bfd0c5a30145a88b69005641445ae85ad00a24a1403986df207633243ab8fe1a20a2d623abc0510b5a061482680730a561b843ab8fc7168e10a48c74c0597fa18b494f8c05255e0144504928a980b0624828843717c92ff694f85d1079e440c01380d917fa4abc5208fe104192ff62d680511e7201cc5fe82e90f5a1754853857f0b062fdc60292a9882e4a9e23c83c0a2072d845a885870056440c954928581921cdc9515103a0a22da495385a9019217548819284a55f140c27c84f109fe2fec504915f009e012c5428c6ca55b310479c8bf6a517062421b8bcca50b4a140398159009a4aaa2d5d28b0752062c0c681bd0b3e400c0118b59004a01045a485ab250a1cb40ac92aba1ce2d322d5c6e105d23f1c3d687d5221e429c5b68b690b5616bc2f38b7116a618d482f528b831606345ae92a90b5a01448018b59005a4a2c85352a996a22d7479cc0511e714a9e39b92a5868e0cf412952a381a603645a352a1868e0cf47f28fe8a53f062494bc437162d4a3602e8754a50f01ec06786f7885e1bda941c5c70c4d46de2e18fe28ec3015c3b051058bce167420b8612a1ab17147f14c1fa1aa171c2e18c1ea1ab32e42e58c18999301441ea4cbd831601040874cb580820452611cc231fc632d2611c59b184632e48828cc89847166c31a90d5197a308c8d9c5e720bd459e16a8678a2c715bc30950e783160624257814ea193076411d4cb18b3a105c1e24ca3831606348734c3583160cf41a18189029e055c0bb82e28bb3165c2ec46e38e2601c21e7c3cf0dc62cd2534c1890ffb10dc5f146e3879e1ff43718c4f16ce009406c8a691802010461a8c8f07d632c48b18c692192328c88782af0f52173436c80b3182d432612590c9182d458e1f580510b5a01cc17492930f5a305c887824b194532c61e787fd0dc613c4281842518fe46dc6584c35989e30d41f38ff518d130d66278a69180216645d291670dbe1b648d98c3518d2458c60b82030bb130d62cc85bf18fe0f842ee80090406081c60b8079186946ce028804d18d22efc8748c7ea2cf0364396807318fe2efc02890e918d129a606c83870e320ba45348c8f1fea31a402883e700e529a61c3871905d203641f5911500e6457c5c2804f1946092c60b46e396ce00940228043250e300459a8ba501b21b8c63f872d177e29a464787910e221b648b383df00e20fa40278c692366305a8b3c18b031205640b590ab029e30d415884af05a631a48658c1694d300943968bbf21d231a4028807102ce2f8a396c04d02ba01c2371cb670dc23fe481b81c7236a163c13d8c8f194e31fc23c926d1cd90f4603d80cf01210f3e3968335068e0904584822d0a0613c41e783af07fa10944a543cf866a0d1c12087fd0dc61cb4584822d14d22c5c06d885920a22ca41168189086e03844a6824b07a20f3c58f8caf83d61c2c0e4473197ae0f945ef472d8dc61cb4398905116b91cc639686e30ffa00943988b4701a61ebc5b185bb195e0f9c7368b58995f009406987af16c6014403986e10dbe3f1c7fc86d9195e459c101916316a532be5a8858b195d459e012818b031a400c0208b5916921f548048b6c995f4a1c81b8b508eaf01441258b530b724a4a398d28300a200941258b53169e16e40f592970e4a2d64174804300e2059c5a4472d8dc61ff401280d90eae1cb402887310f5e2e0c1258c130b7207ac949871f07ce3fe462581c9008a2ffa3d7c0510c5e16041f485ad195d1cc606c822d004a01ec3d78731189601145ff916703911cc606c83e70e611ebe317858107d216b43d791148e5b009482880d9045a3194317928d0e5a098a94ec2d318554a362c08503031613e427884ff031a3f1c7fc81c917f6400c62083fd07d640fa864c04f0b5e4a4a3d8c28312851d5e3ab858b22fe1c6417486e30ffa00947fa87b11b7e4454028804f150b2e041258c0c8f631ec42dd8a8507ce43247368c44a19313c42dd85031cda109462e8b938aae10f2542c4f1066a1ac42c5917f0e321d641168025068e0904638850309e2) (q (ReplayFast.packedGroup 6 0x3c5f18b5d17020f3c63684290c830fac6008c4088530f3c88a82e90f5a443c6588c4082470f3c00683fb0092003c942812307d216b494a80650852009c039904d0dc21b7c1748fc720761eb43798641170e32c45da464180ca2de430d86408de70fec03283cf085e19045f18bc08c8316b402483d509221b9432081e7183e003c1e78cb11fc6314a320c1e7183e0f3c2cf800f003a0d0c27f8585207e44641fc845710661bcc10081e3053a2d1c32091b319712d1e8158bbe9067307c1e7868918451bce7f18c36885316b41f483cf030a2d1c5a786e10dbe3f1c81d906d07aa10a42168cb124ea463c5ac46cf87f217762c2903e82470fec024800f250a0f3c5b1802718fe01cc36f86d902462eec0328c130b721e9a091cb8316c60fec627811900d60f3c0078c7f250e324c2e38fe3079d003662783fb00924a141e78347067a06248308b6117fa01cc37086df1ff240ec64783a1049a07e4129806503e200345ff8b6317062eec0dc8dbf045201ec367855b1386048c1ea400d87424a141fd804916c201cc36f86f3207641842d683d50bba2dec5a88bad00f602c40918125106600322eed28507f601242c385ad079e06145048b470bba3f82647cc6521fe1e445fc479f8f3e325a5fed06107f6003c63f8c6516ba0fac620910517f931fe1f483e71962312a634c42f2099313e19e83fb00c60d1c034824c9833304c60c910f18112d3e0009115169d305e7e186a29803105c7fd4be38b8e3f8a5b3c03d16cd2efe1a3833d242a4362589c04316252e960d389aa969f2d3c0b08b4c970b31941f38c4a96cf167c11b81e0966b20240d6881e94d3107483e47fda10221123f0c18b031a46122eec051005a01cc82686e10dbe10b42148fc720761ca466443cf879e003c3f08c4f14d217745c2806300be31a459a8bbf07d2323c63f82b30b2e43dc8628b67078e2e9465387fd004e115c072815d1802049e2c78283024d1ff687b82b3068e0cd43fe824122a91ff61a383350686081c12082a921391776056929514d21f8462783cf009201840348065170a31a459a8bbf07d2323c63f82b30b2e170487b90c516ce2e946538027019605742ee8203236230023f0c1890ffa2cd41f3802d18d231fc1e78063170a034c1e78067177e0074007915d182e427c5f180090b6e1f8290dc207232d400e0b282b5054241640f443cfa0060f3a860c5a1254d400e90d8c8f068e062c19a818d03122cd45f1843707d6313c801803f08324302949c03f083241f2944c347066a063405180a7007a08f290dcb351fea31a40c483fb0566313c1f387fca2bb062c0c681bf00d2008a860c23d015141562c8803920aa40da2b0c165000104860dd86f30db207ac0f480b10ac20484006500b899a0f6a657c53503292ca62c085d496473d841c64b1383164302584d28510ad220629a921f1eb640a238ecbe5236909861fd915d161a018458f805f162609848058b29040e2c8c15a8b090e3a2cd41168335068e09041a1833d05c24a1405f888096530fec8ae8b0d00c21c740248b351612018c5948b1f0b7232bc58d500b8bbe0982397c62b04c51c761fd915d161a01841a3833d049e1c3c13042638e3a02d2130c3fb22ba4a145848b0d00c22cc49448211017e2c349448061163e01240318b290b7207ac390872f04c62cd438f8ff9236a2c6c2cf805f1626003c130822303ca0c4c14d8b11162e056c4224261961a018458f804900c62ca42dc81eb0e421cbc02f818904c22c5c42c81cf10aa0bb40d281ad108a21a4186885b20162174134921b10cd4a2605f885684c708b43178262a2bb0fec9448065162602b4942818901c2457458b528b967a2cc2944c0ad25294a1694280dd01b62c22942cb4f01b22c5a8e5cc4518f60f9463051858ad615b401147318e622f4a823c0f7208d43fe28184f909e213fc5ae822917f5023637191ca800f001c0464cbd862608223dcd05307651ec6039905901691d5e02790ff01690fee1fd87b90ead0fee1fd918516c61ee41e7834703160cd419e818d049e06fc3d88c651662312c1f3818919791ec61d3859d2006105c011823b00861ec49538c7a8f632e845ff8229066a0d0c64b82ad0f6149d6013802d16b146163dc83cf0b260d1c19e9227049d45fe5e983e717ad440e19a833d0725419610385de9faf3f5c308480b9e8e202c3ca502fa2fe40bc0484fe5868e0cf41274c058e1607aa3dccc050f712d86015802716a11ee61e78b61220a0fec5b18b311896009c06c87b917fe0e1c2c8871905d23a646df9115009e2e0c1258c129d330f9c8288c648f732cc42cf87b91fc6169c2e285c71d3246746094c59808249d25b0c3cf07f60d1c19a823b16c230145b1859f0f72316463d4cbd886e2f7a62cc0d9004e414463280511fc6169c65185c30b8e010464d8c131742428c0398bbb0dbe30d481d84911991309e3978260980b1c3c1e74b6187f60f3c3878b308f7306340c5900320a21ee48188b308f731ee41f3903118c91ee68188c4a87f70f3c1a3818b066a06341fd87b90dfa400c11d91048dfb414459e83eb07d21bf259ecb2907ca2c923dcc3fb079e1ee459e83eb07d230145b08b5116b22d74015859d082e3d9c1e085ab169211e49518b4716da012c8d8815902ba4aaa602c347067a1f7c5fec0d90a0613e427884ff17f6) (ReplayFast.packedGroup 6 0x1c2e1f483eb188113e614181ca87a71674954426187a607aa006c00d079e13e4130812316610986385800d04c20f3c2108b2509f20ea40c6841d01be2c34387915d01522c7c111823721622c6c38f80391ff21e42387c00d0e16098406f84f9068e0cf4007905104a51c2e0068261079e13e40918b31083a29a40538b17001e009401e822320a216ac58d879116722c3438a862d01aa466227cc00d079e062427c826108422cf494b44f989f2003459846fd80ba1f3227cc3cf0b26489c1e78593206213e40078049001a0f3c0c6826116722c7c21080b5164a1c7c20e8ff90152088c11b8b1b0de700e42c8903689f30f3c27c83cf0b26328c2eb400d879e003437983cf001a1c3c7f2401b803a006a320c5b10c811bde0d688ae8de71704831464181a631a227cc00f07f6164c20e90630ade184c04c841d087d06162c8917c8257216c07b8844824716fc8314113840a465a006c3cf068e0cf400681130842048c1f483eb083a3104095800f0dfa1f7a095c3a9079e06348ae80a91812088c11b85af17ee1e9c015870b0f21048e089800d079e10841a3833d18960f9c63283a90246457453480df0499048e1f38c65068e0cf40078e990fbd044e0068123030a312c0168113182604ac63286410b7210a6027919c8257048c0898c13009e00340c28c4b005a0f3c0c68429001e13e4095807317fe1b8436f82371f8e1b6405481eb07f24472214c3a9024600340c5818d08522ffc2adc1bd007a008a214c113038a08344994113824600340c28c4b031210a41d4915d00d200ec01e8ba117fe164437981130ab630c40268bbb253205dc63d46f38192034c39b8b828ab7048c0068185189610a41d4915d007a2ffc2c8803b174201a401683cf00e6415437082231f8e40fc3ea83f9192e166c03b92a088530f3c0c68c650ab610a45ff455b80a20614625812b00762e842ad864181ba2f7a2adc59100a200b41e7818900e6044c37086df18623f1c7fc903b22321f540e58457192e31ec13d859b0cc618d464d86e5177605dc94c412b830a312c2c8802d079e063427c807320aa1b841118fc7025602a20c2c3cf031606341d3803f084602a483e8223046e03245ff802b030a304c0df915d00463194024806100ca01cc5c18bbb0dc21b7c7fc903b206e43cc372858f1926326c60f879e830b00ac064804f00e61b8436f8ff90db240dc2ad87a68247048c1a3833d030a1904031824c8c8306140068347067a1bcc126442781a601ca0c2c123001a01a48288069068e0cf43798252824700340918185004a00b401583cf031a107405482370c8106161e78427030a13e60648a68830b109c1e784f9083a014403986e11ff23f1c1e78089031a02a411182370f220614320ccb117ed13e61e7818d083a29a406f80a91702088c11b804b17f201cc3898790884f0f3c2f384f9083a109a27cc03d007600fc00780890a0613e427884ff044602643208fc71ff21e445fd8bf7030a03745e646418c82062c0c486e10ebe01cc03a80d301ba05645eb85ad07aa124439b814f16ee05745bc464180a2013c0258a84884f00f401d803f0112062405380c9084e1b84039800100a2013c026815918822e745fc8c0d1772161408992991855109e1e78ff9084e2e645fb85870396184c141859b18a9109e7e383cf030a2e743ea8c710b36184a0c2c18500a216b4039904d0dbe40ec39483d48247003409180c9079e140c27c84f109fe034c3208427171229a4215c00f0e6d109e2d683cf0c5a109c20e907d014e009401f803d04462fdc2c39168884f16b40288089030a00b488787ab0f523f1c81d906d07aa10ac213918e8c830f3c636841d14d24a4c0538025007a31041118bf9221e3ff43c84123801a062c0c48fe5037e048c37b8c6d0b5218b4320910f0b0a1eac3d68fc705d24464039800108ae01240268159177205341698c2b02d6431c5ce4641879e062c0c68c41074e00fc0118641009232b237bc089079e06140c680510b5a413403986e10dbe0ba47e38ff920761eb41ea86f70f3a1ca462987b108461e4411180a88e5314ac2c28729207d1e762958089030a00fc01e8c53180616148d5872987de1ca237bc3cf0c5a10bc8878f390dee00fc01e92ac8def10740c6879d01be028a091c1bf079e062c0c68025000600b401587b10c5a190437b879d00c2008c1d392ad046e048a320c50309f213c427f818d17f6190462047b1831a314c3208c028f3b06345bf864116f51bce06f87368c83108c11b80a8885308dc01e8123883a02a2006c3cf07f64a140078049189e003403084290c82048c5a9802700e60ba43d68cb11831048e1fd800d00c210a41e78c4f0c821bcc02f8049250a16bc3ce9275004e00a45ae8b4d02462da45a4928d20b6160c5aa90dd16d91e761fd8049250a1e72379c3fb00924a145b18c131926009c3d8464187f6003c3204429989e0fec00783cf085219065fe8c7f0c823192214c00d07f601846278049250a10a43798b5d181a009c3cec0730dbe1b6488946f3a50a0fec0248c4f001a018402f83cf08521bcc8db81228de7009c03986df0db240ec3799113175d1bce37291130c360f3c60f8fe2885331945b18c13004e16e48ce412396c62d345a98b7107d21e72006cc4f001a048c6328b8116ba0f3c32091150dbe1b648588c0d07f6))))) (q (q (q (ReplayFast.packedGroup 6 0x2a4e57e8a92822f0d9c08b52d183a24b42970c61b25914b7e1b3834ca5bb08ec2f392db8b3e183a96cc4d9238d4b5e17882c0a5ab159c32f52d38c72197a968c09f04754b3e31f845303854b361b3860d239e3e2a965c1ef06fe3ce2964c1ef06fe2b327cac3711f294b1e0648442a58b007c00980a2a5873d7c7ab8c7ea5831afc8f152bf86a24ac2915c3792455452629691489e3f137426c8f1ea57b132c24452bb86b21d1295cc1d104254ade0e8809f047d3ea61be8fa8a56b047c94852b386fa0d7c1cc52b186e24a82957c749255b3d5c903521d8cda48727cec1190cce186c7ce521d86ea0bcc13481870a6a2d7454e82850fca02b410a873b243a0932955c37906120e52954c5bf0af9431e1c090c6a54f18d49368678a54b07bc7ce512b86fe07bc18492a51eb21fa45ae8f6b0cce186c89552a586120ddc29a8caf032602b408c92a3964a0d045ac52a185fa0e32892c03b22494a7e13a8b58a53b113c22681c2a5330c241cd5297849e0ccc1c94f5583de0df47aa529580764262948c3750ce2422c5aa4fd78b363f5a943c1f9049949e613a834ca4eb085c7cb823d007a49062cc81e2a46b166411f521986da0e3263fc37718fd2eee1b98bbaa42b159432f5213825a070a8acc04522b147f6092852f058248640c951e58b2a197a8e7c241047a45ee01e917aa38b00f401d82a4a3330e0c1c950038cda400a7adc3711f7102968cc8f5b014946de2c381caa363003c08751ab85520104153519d84a6093c0309078a333005c00780a4a32f14d41bb8192a31f0d9432c851d0d6132be1bb8cae9fa70ef40858fd2a3170d748384afd8bfe2bf28c2c4db093145f62cc8595055545a630d80ad04a119f62e5867c8383070494849fd9ed60ddc29a89fca2bb167c308515583e609428a4c6710d75434e34c90d2a2773d5c89d861b1ed544ee1b981871ebe3d5c65782bb015a1d0410a8252a23b41f41284145828a04fc0115115a1fe019412642bb86ea14d45ae82bb0325444e2258152981b1a5c60650ff84a609342e381fea003146c80050f38c6a3ef432e4709a30e1252382c4530a0905be384870502dd439e296867116aa112408f922c991f14d41bb8f5f1eae323a86ec2a50b460aa20fac38103e91a9628985f90d492fe61bb8bf8a1b71fa47ac8b48a1b3017c0a641a18a760682863c53b0292068284fc5c90cf142763378449024a126283ec5cb0cf11de627e84ef090d1196270877908c941b6363878e969f14bc5a750618d8e3f2282dc5311e3d415609c923485270d04149823ca08f1a541b18be3047a13c414e86b08af315cc2bc439786fa0e5a64bc6670232325a810c66b1539324e1bb853519263daa801c66b15ad3ce61bb8f389ffb09bc1704ff7833a017c7b24fe58d7e0e627f0c66d15393de62de86789ee33d643f48b5c9edb14bc1bb8b55024a324a79cc217049a2b34056861b1e7232ba7adc01302a53ce67ad8f6a83eb05140fa4ee787063dc2762c11b05813af61b682f507193aee1aa86a09d33199c5ae4cad807e121a653c05f02f9326e0bb819c97832f043f540fda16e130a07cc48f0985001607e800501f1325e5ae8c939eb6064a647cb5d1dce064a634c37118d131fe7b58f6d195d31b634c821b069931a63e887dd16a72d4c5e042438266090a219c3cd0865082e0e7820a98cb1f4c3514c55831609c47b84c2b818a30aa629c6472315313e17b8978989719741544c418076043a61bc34106660d1c05b4c3186820ccc1534c2b8186008a611c19d1efe054a540c5fb1501307e13880229833093c6098252816f3e6405b834c982701840ff4c0d84e60d32604c5690aca19f25f1c36317c5300e591902897fb007c0a94bfb842e0d8c0068f7904752fe6057853303292fde0ec823e97c708f4146c28d06992f36226848497831d3c1c64bbf8a5e06525ddc1250a5e064a3a2c5f90e892ee610e8b24976b085c11e400b89f6002a5d7c375242506de06681b69153147c4544b29809e400a387c5af16510a1e1ab82868b1f068c38744f98b1e13e25d6c359208d2cf60da92788e5b00a4396470b8e162cf254ec53515392e761b191fc973303b489d405580aa07aa5aec53516b92d561ba8b54971300e48d54b8780ce439a3eac0370fa92e0e2588ff697030ea484f46e580b61b925bfc37d204d1896217862b0b62178c31247519d7a1a0c3438eba883f06243a842958b3e107a074c29501d11ec62d087b096f701148aa4b7986c249025bbc045213922a634a8417081222a47e44b6d86ee3d7c7ab8b6c96e30df49334b6d8a6a2d740c98667023213025b4c50b0a892d8e29c84cf0ab12d867fd842104752d761bb86b696b307bc8494b558a5a473a5a9c5351ebe3d5c0c982b90d6d2d462938542969f40840c94b4d86760cbc11e4b498a5e04740c94b478366151a59cc5290a8a0edc3ca861b1ebe423405681949663150c80a86b6964b0dfc7624b1f89b613641b8866b245a1ada58dcf65086d2c361a08331039e08f2542c24f04a601fc8f24a6986aa476a08bc60d022d107e01e823703c9103e207841f0a090b162cd91b285870b1419382c290670e0c0ce47df8076436a074c0e923891f3602791128f63010c8a447a78072164488c455b831606342ad479f895a19ea262c59b09891e7635387298aae1afa387c1a710d1) (ReplayFast.packedGroup 6 0x13dc19f834509fa06f42cc92a90f6616f4171884111ee12f441d8395153623cc34b83370d2a0d142658175189523de41d88f715922a7e3358cca91ef19b466548f39f4623cc17b88f695372a6c55c82f3153d21060de8599255221048d3883b008a0d2419b8345191a43dc23c8cb105660aa41208b76a48714d492153a38cd6421684290688f0f16e402e86970cee1e1c33c52a98d321a5c1d492a8a743039c0ba8152a73f05ac38b539d8d3214041a584f709de316c62183a920894e6e3448c849697009c0148b4aa733169434b8695271d4e5e2e18b3aa6fb16fc1084c3b8d2a1a0c9be8c3b08f2498a9cac83b187d4e4e34a872926f94e463428c9918fa4e3e23c865ca71b1a64835471787d61c5a9c5c3e907d6310a610cc7d07d22cba15ac211056a16ec5e3c349067e093a420c83b18f220f662f83e716890ad60de8345067e0b8410885991ef21a6434b93770afa13dc27e83a9098e0d1419f82e1056a210441e8b4118ea0f9c62d483d907a0adc15e8bb290832c8460783e7181520f6335883c90770cdc19f869507261b0215ac4f709fa0ea42638345067e0b8441d88410ce230f461082b5178d3de634b8f78a71312fc33d538788fa197237bc6f7118a24940d28988a70b30fc3438ccaa707172415753818d0e31d29bfc5db049d4df63438c2ea6f7159433b53778d321a5c0de83a70b4a15f260ec699183a30a4887906b187130761d486990a021a5c1a584f709de06f460e90450afa17149bb93798d0e316a9bbd10f0d0e32ea9bacca5221e314260ec59f0b464dd42d7868918394dd63e7868919511e763ce8c5ea6e7319c62683e716654dc62c2858318ad49fe1b0927ea6df08ac81b4d81845636029b6c551076922b62d08f62914317e460b489f914222b42ff889e914317f42fd88a0a6d716ec2e3820c84c316bc1304ebb86e2143475d536986b617ec60b5367833a10da90cc2f724314d9629c837d03394d8e0168589223107362c881cca2f70a748bd535fa6be3bea25cc4b913d14d86064843e8e4301541e886ed0e414d7e6ae83e71dbd442e013910aa6bb013c03950698b7241a29adc5b10d994d6675583e71a692bee30f8906951b2a342ff8afaa6af14dc8fd53558a3612120e6c1cd077146c600c91b0a6a7027411f4a158bfa28529a8c11b06e60a5a93fc6bd0d553d8e28a84c91ec5441e93f860f0d32441a95ac26925693aee1aa8b5116621e5c3d087d30e9e3aec342838ca3cf09bc18391e6a69f1f1c75d534d86be45329a5c38d080e151a9a4c53f08851f2e17f885a8f0b1e143e553478a7e1b1a9a2c5bf07b54d0e2a384072561195680a85468c0f181c32a86b0a5430d4495053418a7e1b1c08b533f8a46150a91bd1450c9a48da0cbc377032d4a7e335849c9eab0c247aa509d8a5e42722d5c5db0b552d260d28b4896c70c3494f4b398a2a2d8a27cc03509f12a161a3800d0be60cd412041c186ee2ce2090c1c11509014e02981208eef14b43bb428586ea0a1260bc50d182d3f3e0338fcea3f30dc48fc533d8fee069c3f8533b81de12f299cc911266f069c4585335854e1f0415246a186b61a82632c35518c94cce00b800f015145be07f916e966b2cd43fb4d8b8a1624d25a4c36f169135c60328d8a99b7005c00780a0999b17342be45f1999a336c06c8d70844308842f84eb39a620f946994ead9d5a0f9c75953239d9634fc9918d52a6274c4c24644ed89f613b4244533186ca1ac2997c339065e0a9a996c0eb021d4cae1b883b6a6530d041378c188b1f14fc2c74271889e09c2993c44f02ad3b5e1d6857b0ae619e42634ecb9d963b5c1f38ef0a64b3b2c69f932387ca3522765c3e907d63b2a853c59f0c2d2bd68538af50bb945be229916ea64304f47fe42ab9ff60f0480e85a105554c7e2ca8599054d4c762cb83c6a6370c3c36153198a1614244cf458f8d5e163c29f86af10a9163e2c78844a62f19b44bb429386c60a4a598c52716614c568c38496a6273fec155531183aa011a89ac09b004509c61389134a2df09c48b744df8a1a142c4d3447588ea137a987c931035a2442986c981035a2472643c363190d1bde37b930d12321bde0d986f6a61b069c45c530b9c9a16b472153098b3a0f02983c27105594c164e482f7138d333606980cf19994c0e1fd8504a6030d4c1aa8956852f14a436d8192851b0a5c14652ff82fa0a6c0c052fd91ae0bdc46c4b3d8a7e2cf41ce885ea5f715c422a4f9980be01847fe41ab8356217c0d68854983f3e6460f834c84170c4c10552638ae2159432e4cbd839e32f27c4ca6906aa3e2286ec52906de498a625d0dd18954be617b884ca5ef0be44474bfd802e2ff263fcf571ebe085c1bf8c7ea5eb00640078114a30b461430552f39f621a8a978c5a30cbd4bbe184830f03854bae02f814e85b70b6c97540c78022003c06352eb81da4baa976c31303aa0822975c63d038547f61b991fca53f04bc94f45078a62187c28352e986160e6a973c1252521491e1879246a2930dd48a452e58a7642ca86dc5fb21b54b8e1aa86a281e7114c07983450a0941162e49044a4ab03dc92a4ec58e7619b476250db8c921a7a762c26905e23b127cec37721b6481a64bc7d30e892bfe0568f9c95fb0dfc0f783770a6a2d6464b82e2952729ec8274a8195022bfc54a85fd160d2a0654985f91501)) (q (ReplayFast.packedGroup 6 0x1214ac5570125098e027862b01ba098a049c6950d7d00161cf829500024dcc5998c6716f645647fd91a7044609ec1fc845718421dac23d8b6517462d2c5f080d702ce024c00286fb0ddd1abe9c58b2b07ca2c9a1efc6af0b1e21a21cfc39f07d20f941ef439f852a2cac1f5839f18850ad600085de852b0a540eb879f189a075c00082b516f51e7e14a839f0d2e311c394884118b51ca6343868318524e9462b45638d0632da2b0c5e30c5218021efc39f164d0ece3418b3e873f00041cac8f316f50a560de82950f9e1a5c34c83a90afa17145e3429582ea0fac2d1859f0b0a0e7c8ba804900ce01a458a8b21165e2cdc59f85af15362cec2f182950e1e2d0214ac1bb0c660af42b1872703d905d60ba81d7837a1664954417580020d2419f8c7d07ba05d42478c4a82eb1c3c19f8345216e0baa000c175216e000414a817504062cac63383eb18c60ecc6214001872a1e7c0ba8203052a075c6338201185a1ca43408c6f0002443a1cac1d7052a23dc39441d78e5205d41008203037a1f3c2d181d7072a03745f4868917a1075e0de81750f9e075c0e985a30b9a1e7c394820104062d5c1ef8175040608040de87cf0b4617345ab84f7067e4d9c5f043df80d215845d9804d07be443c8288c388ac31a245e2856105d21eb48879051196d2d5e7f98c7d273630ba3cfcb57052a05d41008203037a310c6148c4d0f9e168c3cf4b57852a05d41008203037a16949bb87cf0b9630b49c08c6691ef03745ec40018f5a0ba4000816d17b11f3e34c8697075233323cfc68918ad0a5614a872982ea080441d8b44876705d41008337068a1ca48d34295879605d41008203066e0d1414a83b326e6469c63e872988f211ec15493a68cff0cdc19f8557072619fa340c69925050ece0ba8203052a1a5c1d985a70b6a32740f78678876705d41018201052a30cc02883b30b46169464c8c4d0d0a00b464e8c7d0eaa12442588cc921862ef21d9c1750406080414a8c3300a20f2c34b84f709fa1a04626802d076632643428c9d0eaa124466487650dce01d457984b102ca2ef21d9c02d02ea080c1008c330d321a5c34a92f10cba073c1518457174605ac03a86e11f8e4d8c1d98c9107f2185a340c1750406080461986970d2a4ddc2e5939119390a560ba829526ee172c34086890d0e32249cc8cc28d0305d414a93770b96080461d8c3c852b05d4100829527290f7e01687ab0f5a3f1c17485dd00e60fe406480d901a62d5c8488b7c852b1ca40ba8201052a0f7c41d8cc687bf01440ba86970d2a168c1ef82a30d021c5c3708fc70cba115c7d1468182d605945cf8b8f17061a1c5d343df8d2e1a5497842958e52315c14a815902d605946238b9b176e11f47f742958e52315c1f485ad00a20a543408cc8852b1d943b186e70f5a01d41ef87cf00522d6c6288b9b05460a52340c49102ea0fa43cf8bb726f21a5c2e582df0d011e7e24886970dca442462d472982ea080439447558d2e4422394c689272905d60ba8c110d2a1ca4612470f8d2e21022e7c697213d07a61f287d482eb1c3c3d486d902ea173c0f493a5167e1a0c5a08b2f0eaa0ac416b90a516291d563cf916516551c3e0ba85cf0d2a1c3c5938b2f168a155c98d93a68e1f05d42e781e90e1e2cfc59786970d062d045a2875507ca2cac420c5c9095a19da3aac6970d2a443c59d86c106123eda387d3a502e9173e0ba93a503d2210436c87a911ee0fa42e7870f0e4a0ba4027910b0d321a549b887550d062dbc8ae8ca88eab07a442086d90f5223dc1f4804f02ea173c3aa870f0e4a0ba4885876320d2124464a8b730cf6170c1829375052a2daa5b9c6990d2a00245b9915d846e457264ac6990c4e1e1c65d45cf83d2210439282e90db21ea447b83e90ec641a4248804f22161c3c9d39377079607a40ba8207060a073c64a867b0d06173c882800891ef210436c87a903d205d49d488f7188e0fac887870f1906318c86a8c809f4716141f590d691ef1a5c34a88f7180216941a4833709de13f48d387bf091209047d153a983d205d49d293ab26ee2f1c54d85c327514eb63418008a75705d49d288410e4a0ba438f8fc7009e07a49b893ab005a0fac86b871700e6115c0ac84d70aae03745f953ab8d2a310c62b868318be316c2ab879f06121b0a9d4cc730d0631d29d3cb7711e701141a4833711e54e9634b869511ed32562d286990d2a0a740e78ca916de108c30b48f7853a4bc2420c7cd03d11c3e317870e83d305d41038b33182a23dc64a8841274a1c940f453a5809e4e92420c175040e2ccc626802d192a23dc60a81e90e4a0ba442041e9809e07a464e85b703d507a634b8fb7056207a264ac8f702ea081c5998c15009e325405a872505d24e9c626802d10814e9e60a804f192a02d439293a585d2442c3b58b649f470a6c5bb48f782ea081c1a4833f11ee4dcc625c24f15370d2419f85db049923de0ba820716660d2419b85a5234e23dc63e817708f61efc6008ba316ca3244120822d17c2059c45948f7a6ee05d41038c1506920cfc5de88f718ce171412748f7a34e01141038b3306921a5c19b8c7d0ed632c423d8b6504822e8c5a580d916ee057485183050eae32747db8c9491e71dac658824090834d741cac0dd17c10ad62d282b50f7e2d9215ac349066e0224600824082eb08449ca82b5066e) (q (ReplayFast.packedGroup 6 0x325260ecc73003a1afc959426186f209825c7c303200900861bd801d06be0e4c2bc87ff042e00842bd92ef040a208e5f0834c8fff0dec56647f186be493a3f6cb9b2069007600e8c9d0fd900763fd8c73103e1fc499e837d18863214060853b00391fc6639881f0ff61fc460e8823101e1ffc29393690a8e20943cd879906c21ef436a85d3194a17cc5c78630994b14748c786b11002190c17f8692983b31cc3fd8c1d101d098618191a4803b31cc010801d0a7a0df489682610612054a64ec7ff04ba208a64cd015204532566399349103d1fee64a87fb18fa465264ac7fb19230d84927483fa06a20fa644c50d1f4a0e52642c37d0af215cc0608253225a094419991bd072531f635f8c7396ce155c6394bd986922f62639cb670aa231ca63bc0af204131ce5b3854b173d31be7d8923a98d7144422480f7246d319e1c0819c8f171e2c7bd4c5d8182431a62dd38705492ef61ae8bbc98af0f347874c5183ca084a61ccd4718723542626c35f1f51311e2c28039230529260608a48988703047b24c3da5e63daa61dcc3b187a3cdc3428ec0987b1a0c3448ec898773b1c7a286871e6930e61f28d6297c32f840064b97972e1fda5c2c70b17092f863178bde97b3000411e4bd587520e9c5f08bd507ca2f625c2cb85251530ce0008349066e08f2617c3550e8930b65a48f61251d28661d38a191c81205e284881698530f342184c1d89ae2a6a203c4070719306e0d987f0982b471c3cb4c118f2a151a416c5250a5220b2607cfa50c15302e28d848c97d3142c4084bd1a44a1a4a5e2c3a90a7604dc9378ed69787043424643ad82120eb25dbcbb71d5a34da3a5c74b251d2e761b88b9c977b0c0c8a54bb79d660fa41f58ea8875b0e9c1d686590a3a12325d9c3e71a192e761a892af25610eae1d583a70c1a02747a04b0d961a2e725d8c3551d792e9e137830306f20b8250cc3a91c9628641f28e60973f2e7c7be8bf1074e31741d48c77031215cc2b5843707ca175c64f4ba38cee2a7a5cfc80f075231e41d3883c973740542a04b97901206943f84b578a321a541d583ad16ad2e3e30f88149707037406d8cd696fb14dc25e4b5783122d5a5b9c3ef0c3e0ddc057905a96df09a49734b6b8a6e12fa5b3ca9b101d2d96313825096bf0dec8244b5b84561bca5abc5390a092d2e1c1926696674cf440f4b158452363254dc3a707522a6c50c8eca839b00e40e64a9b874e0ea42b9856b264a175c6a94a579c76390c1f38d0a94930e0c7b24a418a9a154c2824a198ae615ac2eb484384de0d8c9144841860e4c823e7c7bd0c611e761ae83988f03149429188428ef3069c46342cd859a1e02394c5e70bd6094a375c56522c519fe07b89388197032c038404d809a19fa367c5870ba919fe015816500e9197613d865e8b1714e42ac45638a02342c0698d9c8a03037406a8cdc873f19648f3439586b617ec28686a28697121c90b8488856b162c9b7426187360e4c1b086be83d3295c2e98a3e82eb00e488c40058a3249fa000c001072a0012003c36b0ab1001600281e9073e318a002c175000e00140008a40800f18bc00341d7809e0982003c1e903ae310c0038c6a80671a0c6394007965600045b38b5f00660ad463380050d320364003910f18de197494183f9181e1774829935c800f00045b38b5f006600143d587ad1f8e1bac174856300e6088c00341d7800a000434c8697037a0ea40eb834b189a32445b3859f16ca1f3c2be8033182a169c599842981b210a21a5c69920d60d2c2804563800a0004926867f004a1b3a280c1e9037a31442cf872927390d2e1d480050d3214041a584f709de06f43bc9375221e167c3e79045183a32ec9d285628ef31ea436c83a90d3214041a584f709de06f43bc8ca50b3e1f3c8228c1b197642bc5e183dd19051de600280010c5a290233fc6990d2a429a32ec6990d2a4b6a2c0c66b149107a60f48581108219743448c2e8cbb21042c081e90cba07a433f465d8d1230fa2c0c8410cba16142c09371188e1e7462846ef80a200a40b580748cbb1bbc0f4800500021a5c34a87790b4632ac14a865d08ae317c61f8ba9006e44643ad86e714322d1251dd36717e52866028939e83d328ec9d281e90ef30a5466341e994761de40f48295199507b634b85cb22cd07a651d82b5000a1a5c14a8a9b143216b40f486770cf2124425882b105aa07b46058b9717621f5402d910083d328ec14a85cb184a28ec9d28005056a0a5454d8a1903da0ac433d849103d241a20f6ca3b274a0a5458a81ec83d307a43af4b1583d21c7a0f6c05d0b5a07b20f4cfc703d128666268ba30faa1d4c36c903b162a169c2e58c1500ba286258ac6970cee19e424882d520d2305254dc005000208c414d81790aca0c6c16a8787184928ee3bc82b507960014000869709ee13f463e8c47191216b49d28c8514762e7c11885650cee420c33c4a3b87961a5c27e84f715e6304402e87d50ea61b6481d8a19a0d2124433d82b103d923de5218a3b0c9a2862479c013001e0b4c0a946ef990a168c3774779908223dc3bc8683052a23ca3bcc779108123de15a8ca10cce1bec9d2938483d3331c62f81e9175108c6020823091e74e946424841856a1e7e63e829519411de6333939327091bee6508683198d1bbe00086970d2a32ac3bc865c873f0a5463c4005856a) (ReplayFast.packedGroup 6 0x5463c8079147a044e1028c250b72017483487650e4e07aa00dcc8d168a01e400d81ed184a005463c85ad0002301c27b833f00560fa43c385650b8632fc0898cc9092219ec16b8a3a8227000460386990d2a1d7c3b18ff90f5a1e4436782230c521844659401b802a31e42d68001180e332c5a2802b00a20fa400d8bcb0dca1d7c3b287631ff21b9c3d6879100e60974367401b802a31e45a283e907c2332c00d8c2502260ac49d14113802a31e41f48001180e00ac2d6858702264e8c33781f7199240f481b41f78446174437d83e90002301c01585ad0b0e0e840dc86950cde19a4664875f1ff21e940e585f704f63f5c65941138d2a19b456740a58cda299a00dc01518f201e4169801d07d216b40008c070ba21a5c00d86cf0df618b43178cbf058a32ca00dc3e90002301c0288a0916ea00ac2d687ab0f521eb47fc903b05d21e446648073044608ac24880c919662ff420e80a4802b00740fb8ccb00f21a6434b833f068a323413f83d1194216fc874859721ee2f2c089801b0afa2ea461282eb201a00545a282bd078e057426587f287a3323413f8001180e161c1e88ba90d121c543da81f719964e3465f86ed083215845ba46ed8ba2430437d45618002301c2c383f9082e32cc117856087a30004603827f191a433423d85650b3a407465983f90dfa2dd4018822f03920abc38a8b8b0dda0f4237ec27f22c23232344c001180e00d434b8695039613e413d9095198d0f8603c84f7067e05dc51d427f991a09fc1f083dd17950f8627b833f023228ea13fcc5f04fe32841f58b448573033c38e427f8002301c62f8039191a16fc8748bcb168a46a48318b8b19662d6c38c82e9054205845f941f78e1e323203cc079187e07dc7bc8ccb0d0a331c40b8c8c83ef30fc0008697066e1a541a28ca10d124e146468cc70cf243cc2b2881480f307dc13f8c79223601e46509385095a323203cc1f704fe31e42e68079067e0d1464683e11fe60b9213fc01d03ee06fc61f8001180e1a641a48697066e0d1413f8ca10b8215f42ca85970b264c7c663883d196608f4140822b14b509fe1e581f7187e00046038b4500561a5c27b833f068a13f41f4858705722f2c172804d0dc23fe4579827f03950ae60fb82df270907de1588c3f0002301c5a2802b067e0d1461282e305c20f8c63c90cb0e3e3fe403e8cc7191a09fc25881cb219e161c6504079987e00046038b4500560cfc1a28079056207dc15c8c2505c2052c0338c7921961c7c7fc807d198e3234867827f236e328215cc1f900f107de19f834505c601941724079987e2d1434c869709ee13f403c806900ca31e45e586fd1996131c15c849314522b240fb883d07d2006c2cb8ca08dfb1a5c83e407980f2332c37e85cf18f11bf661286fd0e4a459237ecc2500f2332c61f8001180e2d140158759191a1bf4663807d102343f438846fd8d2a43cc8628f7908ae317c7d18ca080f330940248c3f0002301c5a2802b0d3201e438f8ff900fa331c40f805f00ce2e2c63c881b0dfa204465f9075041d207e61f8001180e2d140158c25009201e438f8ff900fa331c39282e9179601340b28071103631e403180d31715206e41e90c51919205e0008697066e1a541a2859518b6479240ad09708fa0a9213fc001180e1a5413d828104fe331c7948ba890230cfc1a2866705c640e2402c44b09921212400c01d06fe085c1378f7718aa063454291c500463e64943471d84521c721d4c3a912a51ee600e809722691e063c08dfd1a0a05746e647819b8633ac0ad8cfa8eef1ddc46c82fd11a91dde17f8301142d19fe33f892c8ec300742cf91b28ab700742ad83fa80071d84001904c8af700b43dc80728af3004c85442c983060b240be43ada61a268a1d4c913035a251a010c323071900761d686670af600743bb8c73103e0ea42bc881706e20a5c08c80210cda202440245798f0200842658b66875b1ddc639881f075a20b400e88008753199c1d4866d102220da1d4c7810752008409e84c3099615ec3bb8c73103e00742bc88111072142486e80ad254a20c2408cc73103e1ddc00e880e8af71e043bb837118e6207c1d6801d004220ac54d84cb105e142459886670af604f44048827101f0d449a14809860e45e23c0c77718e6207c1d6882d003a1e04400c655245d1e06335881a8af70eb43368828875b00842bd83ad103e133c5b343ad8af6062400e877700423aec41286950a3a3df429d881b173a0eb4400457b98e6207c40b801d00422f145a887951eae1e043bb9231103515ce33591f8803b31cc010801d0ae60ea42bd8b35178a203c40d88150d8e19dc3358c568ff7030493547f78ef61da23bbc01d10111cc632385110eed15ae06083831fa90eae1a882fb07190e9e1c1918c838314ec5244021901e008440f8b670ae615ac2eb83a9074e07045ea87310aa2152c7be41c18042207c00e81c10042207c63e8b670756134c29b8b670aa22e7a1d5c021103e007436083ab0a722e5a1d5c515173d008629f880f004200743638a1883832d5c5cb4021803a306c404401d8042325400e8c730af2423406087fb166500861d58c73103e008400e81c10fed0eae64a801d18e6207c286850b10220eac412402198e6207c64a852706fa00741af8393183a1a541d58be90a8a1e547ab8c850612008441f4c85990a)))) (q (q (ReplayFast.packedGroup 6 0x10a668985b900561b7c2148d7e8dbf00ac3d482b31c7e164487e86df0e221d4c21390371712368411183f915e51ea672f87a91cbe0fa468947a98b720174689807380e61b643e640738056161c36f87110f5201cc81b825d0ba92bce06f80a695e3003c7f54acf8102103480d47c78a1a19243e3860a959316542c982788d730c2c33d4681878a0f1c20ac4150812119c28242a78026003c0a9427783160ecc54241f981c20dfc7ea821724f609340fc82770d020ecc0c5834d06be0274153861b156e2c944a08931126a24b449b83710a2614c48ee86b88ddb22c448881a512611a061bf8217049a1a047ea427786fe0cc413a827707661bb255bc37f042e09340fc869506ce2adc1d9818b24f12ade1b3869506fe085c54290070dd90a9e1b182a69477362c1c28a3a955b14b494f4233800208ca40fc4cb103d2aae2939230953f06247734a9b809e442a533c2f12569002e279800a84db000413645cf8992173a402c379171d181e28a8804873f0d941cf45b18a3e181a0cbc535032d158619d85608827104c2d84a6385e6474a530cff71845297e19c932894bb06b486e4a5b86ae436a521c2f9239910ce2958432947b00c46df400b89fe002a146c001051915861a4856094774d1c50c8117147528b63168a2c947724ac49f825b126128662868940880f101c2a14a1786ce18348ec457585e615d2442c69525bd1fe6442928e8aeb09a4948456d806240ba0dec7f90aea15b40df81bd0bae083246ac4552219227e90287489137052497248878a720672442c7491ebe3d5c41d48838a22191c9a7474b8a1a06b41aa82fd0e96182a414c8291af620fe116822b1aed20f6337868e907732bc8b48f6a9073357470e815d1bd920de3e99252906b14a4418c50d0a8520be1ab8284905b05a4671415582aa34d40b48cee82ab05540b38dd8905720ac0b081671b8d20ae677815b19f918760c3853307de1872414c22d0452388a170c32f05c1209e13492d6904b0744104481f8cb245c240dc5bf2221205e75c86851e39205644f8883110a17e444342c584a613bc12642a784de200434b800117b20b1415340a3802e003c05147f386fa2b523e4cb2303251bf600b800f0df91eb6137830705511e7e1b58feb0f0f0f3477c47658706409a3b0c52b079a10e2393c38301820662387cb6d0e911bf629c8243017a066a37dd3650c9e2dfa373c2170dcd1bb610b8fd50dcf09347cb87610475107e29c841e8d9f14642ac416f82de064a357c1a518591a261b286aa8cd3111c244423586e22cc2119c233046a0d3232ec04b01a205b40384651845a0242327c07f00760072213c04b084d185e0318fea8c2342c482c82a08197012c01380ca8bef14242a145cf8a6e449a2e1c0df212116d62d086b08b6317a404083f6803b007473145a9803a307a0a2c01d0289090e00e82428afb007461540b7803a02da2b0c01d186d048600e812089df00748d942c5803a0b12263c01d24ed0f8600e8fd887a3007432843b3803a2bc21a2c01d20ed0cfe00e905e852b0074327427f803a15f2011c01d004507b61d0935a838f3fa42b783f6822708c42f040a58a2248da02dc4f709fa173c9c440338d2e13bc34a84fd0cbe18642d084868037006c0198a5d0bf22982019c5ff0bf62aaa00dcaad14c617f455b4015802a20ec019801b0f3d00ce00a86950066016c05282950d7e0dac21f84f7067e310c21b8bdc814b0a541f48349067e312c631405b80b600cc9c68bc680b7005402d8b2b00360a54610405b8066016c5908b2b0cd619b4842405b80022c8458e8b411656161c3c3928d272d00ce0f690b700662d0413f81ed1682000458e84f7067e2c649b38b1b05a6092c59d862d22be2c2c052805b08422c9a052c00106920cdc11e8113014900ce85b81ed0066071c19f84f71636092c06e80150d2a1afc34a8557190618b436082271135071e00a829517b900ce1f486af18c631d40e3803284ff1abc59781c7076507de2ab84d4838f1a5c34a85a1271d05d62d686ce8227000458e822b166d01e60008349066e08ec2108bd880b72cec0008b1d0072161434c86950b52443c62387ab07f23f1c7fc81750de6072c11186170b36192c59f401ba3861a6483a8bc6802b006c650801518f201e427b84fd038e07b47bc8113184a0b5c2dc805b097d071e00d8ca1002a31e403c84f709fa332c2da81f704fe12f4612805b802a31e402e805b003632840008c07168a20f4015859721ee1efc5d48b75045230140008c070d2e1a5427c81c70cba331a0fbcccb00b6006c650801518f201e40fb8bcb191a0d141028c25168a20f485187c917510d1600d85df194107de0fb805b0036328400a8c7900f200046038349066e0d1441e8597191a05dc87c87c90f7e331c5d482ad16ea08ec141822914bd07de00d8ca109222a7c089c6970b7a19da02dc05b0922044c6128755153d044e00d8ca100b6044c65f85bb09221a5c5d141138c36079c5e3405b8036328400a8c7900f207dc0898cbf0b62016c3b2872704fe4594612427f89ee13f41e8405ba0d20f54612805b201e2f2a089c01d03ee006c650801518f201e40008c070d321a5c27b869509fa16ec0898835148640242be8cc70afe165c62f827f0ebe41a461283d1a01e07b4263427f80723f1c7fc81750c9a072a0fbc01b1942) (ReplayFast.packedGroup 6 0xd041768afc8b5b16b477283e71e0116b61f583e91da9169e26d84d90b4b19ac24a458d85ee0be417988ee8b071464358457d882e4c222b6c50d23ba40d22afc37f0612496a12bc33904ad131e0608250894f3d6c30f922088e7257445d80f7132506f60de8ab684ef06f413b4459837a193a214c1bd0df9109e0de86fa884706f4400441b837a1ee200ec1bd003905160de8144848706f412143e1837a15f21eac1bd098d0f460de83e0876706f41e84387837a0eca14ac1bd052909fe0de827e804706f40114233834e4d42091c23303c1016602c90d0806b00d409142b98a1a149460742a186ca198a13eccd9045e35a2136c50d1e8d08a63368002840714347d2914483a719ac00141bf94d21f440c2cf57246505d68ea8ac6824f112c26484c081f70e0c44240e583a62ed2067c51f0d61023633591ff240d013685f86e4800700bc72f80031c7e01341f58d1280eb00f483f4073a16e0842026c02f1cbe000c71f8d13005a01347e385dd07f239545c98e6e80a71a9c262404d8f561d7c37080031c7e344c016802f1cbe443c2138e671b42176c72480510b5a39541ea87170922056426a85571cdd00be689804d1c56000c71f80731c6a00bc1f38e4900a638942cc921a805f01cc71a804d1c5601d40178e250b32081c05990411ccd01d60268e2b019e1c94174871f1f8e013471580731c6a000c71f8265040e37543ea8e6b22f62a6c6bf4073809a38ac02780031c7e00b45f5802f1c4a0234039871f0e4a3f1c174876300ea39540ac816b02ca375470480e721d21c6c7248e6b20d241bc2c6852b207e435c1f7850f08b21e2a046c0031c7e00b40268e2b07ce392472a90e923520234704407380e6392407291ad1c1103960398e49009a38ac0018e3f005a46a4046cb291b4101ce02691651c5500be017804d800638fc2e085df040608146898e251c6a00b402683e71c92395487491a91c1236840b282a10dc23fe403e89eb1cd501360728dd5000638fc2ef82031c4a164468982051c6a06fc0398e4900a228f46bf804d0dc23fe407d404d800638fc0168427009a023207dc0031c7e177c1018e250b22344c0398e4900a228f46bf802d056a1bcc0048223083a43d45798e670c823682039c0031c7e177c689802d040a38d41018e2501f61b847e38ff90f4e0ad4379807d08ae002411180731cd503ee0018e3f1a2600b4213838681cb000c71f85df1a2600b41028e35040638940b581850e320ba41508da108360f9c3774073a17239ba001c00300e6397c87b8e54819f014c712408d9c12193c6d04073800601cc71291a708f63952039c0030f8239ac2c1804300e6344c0158e5508f6407490483f900120ad4317822b0e2a3fe43da87ab0c02157c2ea4073805e344c1f4808c805f014c7154003805e38940018da117da2fbc0398e49234e3fec72a847308120ed430b40739a2601cc72f8dd5005200bc7128c0100121ebc06c876b1afd00be0018da100e6397c6ea8035019e002401787ab1ff246d43c88d7f044600fc21185c2805f344c0298e2b1cbe0394724802f0c5a092c73340e580a62fd471540cf9a26014c7158e5f006a18bc15a8ff90f5600bc5fa8e48805f0fa40ba4003800638940398e5f1baa00d4689804b01a6033c00484211afe0ae4504802f0c5a0fa40078e6720a23922067c62f016b0ad41158be4811b42dc724402f8b0e033c03d82b9045215b431783f90dea0022001cdd50b4a000c01787bf1afd000e68985a5008a01cc72f8dd517da2fbc069808d02d6057471a8e091caa000c71590b10e4a0ba49ae83e90d0239242538df280070b4c1008fc500ca07fc72485a70b8e0fa4001842f1ccd02363088e2b01a63fec85b8e490f5e105c00440739baa01cc6d0808d1c92344c01480d3232238ac0298e25008a3fd48d3806708ae38240ae80e516521cb471a86e1040e1be488f9240811b01cc6d08dd5056635fc01780b51c5603ec7fd808d1c4903ee05a8e2b056635fc03d80cf0b2e0fe420b80090ca21ba437887b70e32189473390410406072471240b5856635fc2dc80531c4a30047fd800907f208b439040739baa049c02f80611c12344c71580531c4a00a4072815d0092003c8d3845700e638d410390df248216ec13d8e6701f6468c05a41279baa2fb40938e2504da38ac13e82071a2638d4039c02900e60acc6bf80d90eae16ca13ec1271c4a01145f6826d1c563fd4724805d22da088c13e8e67056632c46bf80091a260364397427d8b76437a093cdd500a638ac15991a91afe3924046c229006a344c06c80510bb2081471a80730119048e072812680e705ac72a90f71ba9014e689827d1c9200ac2148e3f00e6397c2df8e551fe646a47048da10246034c0298d7e80e710a40398e3e8853013c13e8e490852397c2d780b52162399c2ed8da08b5f00ac38f8ff9236a0ad46bf84210011106e8d48e48870f46a46d0412384fa39241c382b5001201cc0918e5e80e7013c2d783eb00e5048e13e81231c910e1e0278bed17de1c4436c80b503d6399c2d38e55159e0f6c1da936d083610f2029c039070e01ec0298710885309f472491a91b420acc6898d7f01c200ac11484290b6729fc73344298b66454c390427d80ba1ea42148d1307ce38fc72a82b31afe08a406c8a7f1cce02d4397871f00123fe41e9827d1cd5)) (q (ReplayFast.packedGroup 6 0x108a1d9c36507661aaa625c5f925c5311e1a88f948437142c48e42198432086c1fb4c4386024d2a1fac3871f0508861fa8220987f19642464c05a5a2301260ec00d183a2a1261cc5bf097930de3a88f14986304446eb4c2d86be48aa339cffb16c208f2165c6730cea0b2a615c52523d930961a2823a9847166c15643d78b720f5a34bc3790d2d308618a821080eb085c1af80748d531aa4302910c983f017c7ef4c1d8be64a2260dc3d103052ea6146823a85970b2c5d44c158b2648d2603c08324c130161be8b7124de0c6c1c94c038ad23ef2600c01f02192fd62e490f097df1bd43e086b097db42dc9be87b384221ecc1044beb84223a3410440d39b3e034c6884be9898611447db40759cba01d411e4be583a23ffa5eec16519c92f667138d0a97ab15948a34bb189fe2ec25e3c18b1fe12f16871823e90630dec1af908d16be20c47dd8a7b21a60cfa418c37b042e43fc846801910612ece120859f04752ec627e92cf06992ea6636827e974723ec7b988ca903f147440f4b9fa15602aa593c0830a09196e32d8b269733112c25e806721652e5e2df84c297270bf45c7c371080d2e2e286898c971314244c246fba34e08fa29dc1370a761bec85040fb842e03ea5bac319029638da5b3c3d109112d5e5ab8b6707ca2eca5b3ce4507d634225abce391c7a0fa4683470583161c125a9c04302f904ae095886496a30dbc9504b458c9222225a0d2f9109d2b9e18092f6954b0c640a58e2e9533168c10648ed8bda163604183f68297052c2c68a988297163447641438296050c01148ed86020bf44764a9991e20bfc54c4aa395ce2a943238aa2967f30c411d4a2185f2288259dc3710f2a2d4c3d04b3589d645da599c4d71cad2cae1b883aa965312d40e385048b5b16b461c4b2787764d52591d0b70bb62b32590c01f08a6443258ec13d1011095618981cf04a92c6e3d0874f25412bce09d8af284eb09d4442467987ee15dc2b78678828314ec1c18f65033a05041f04b1982764802585c56d10b92bf62e9843695e704c40114af1a06a19b45314ad980c6008a55fc66d211640d23f6c8670fda1e9c13686bd136e085c3d3826d0d7a0d8455f9249249e2b6255fcabf0f4e09b435e8f2f042e404c1848ad9a59a110255fc8670cf6230c98b81b100052ade0e78f83047e1a9c6184a9b8826141252ac5bb04a128f6485861f120928a618f8c8e941f192c34947838f060932017d0cf005d18ee31d80ef08a9282628589a093f31824302827e84db219c13687ec91df19b455f426d84da1e9c1af924f127520c67dd81c2904319b456c47f7941e097452a47ed8fee26e233ec66d145118f629387ec85b30b6431e867c8f4f219c3d38986901b145c2a787168fab3cfc8e7440187621002136c9bb1186203413687d510cd20762988f94901b09b443381af101920667ab8f5b13511a5e34b900690273d6c4fc480d86aa26a449d8531060219447ca92e112ed1e9e12f89b88f4b1e9c1e340bd817a1e92366c0bd0d9909b6461826d130d201e891814e9007174c348480186f60d7c10b90e520251fde12e895084db26e4433826d1246068c7b989a884db09b44dc886703120df45bf936500be09744a8835f042e404c5cc801506991fd630f853107de47b4308876f0642325a3dcce41073b155c71d426d936e230c4dd87b910ce0e743fa850d130e26a4136932b0f42186c3a7893b17624b244bb47f5930e1f5612c89508f7326dc46189bb10ce06c428685270f7249c479789768f8f0bfc3e347b98a1a3f0c3dc42f585ea300a3e6c37b1fc91ee630589648f6b02b408c912c84c309846b888048f5f3d5c74c47ab87061d940ce812d07c11ea68ed8fb120691e9e00984548f23134472b478381da1e0a3c5c301080d1e0e03281528ed718ac99547418c3e4caa378c79510610aee1bb81871ebe3d5c15d87408dbf09bc1828afc8ca30d548dd8f492431193e35e91e2851719ec11441c5838a0a2a320c5a10781169e14e8f4a886702e47b243a386a24862194cc150a850c9632a873c817b204c19488191042194432786d706ee1f9c05e87f524de19b440140bd864a207429386b716ba0dd43fa926f100502e605e80b900450e8605e926486530e8419485a71f821f941d143a58cd61e2a1d1c8210cd63ebc4094329874a0ca436f432587460c9440c87f506ee1b7a1d1c6f10ed60c945bf9365015a046440c86410f061b5c1928819101a0e8c21988128f170bfc347476b864a14b440c45a58ba61a2a1d2c3a507420e8c29685a48ec71af408b475f8afa430413c46f18de2201a3abc5190d7a1562192c8210eae0c9440947578fea49bc401881306ea1942003c517000d049e29b81268e5f0f44011872d877a121a390c6591f151c6e63287e28e2f0054282470987b63fac2b2800f07891bf61e286068df74e0c25f46f987860f0400791748de31bc441043ff87fe1fdc23046f186e2194440946ef95e20f0a36fc3a507421b7a372c66b0e12481a36fc66b240e14b438446519f721dcc327c53107420e8c30f84308c830e941d0866b093d184630f905a864b14d41d083a30e7a187c192455d8aba1002300c1a31ee5177618085d986aa4a3a2eac5d50b4d169636585a48bab3f043f28ac68b4b1dfc2d245c78a7647ea2e1c35d20cd16ce32186928b5f0dfc0f7824f0ff2) (q (ReplayFast.packedGroup 6 0x186c1ad88ae858f404c3ff908d058e037c5d947478be617e47cb890711a62424044873d0e8e10021adcba31ed509ae58088eb086e1fbc1ad87450fb21ef445f861f04d51fbe466890711a61cf43ddc7bb04d50d6e1ad88b28fbb015446287dd1562231c580901305da22f445788c311921fbc191884b25ce3cbc45b47ef8bf2144c3a28c3d0fa2187c7ab87ee90970d6445a47dd918a2ac402a88c5117a2c04425890b11a21f74487484b915e23ac42588e7121a28f41ad88cb8a2630f2425c7dd11911fbe4678ac712091f761bb88b318de481a2f2c5ad086d0cae0c3873280ab22f4462805310960cac2f288ff00aa23ec30f85310eca02b43a191ed06ea1b5c47887e724de1e343d345e5918a014c4258ab100a90cae02988c51096231c02a838306e20cac2c2c61f117d0cae3ee902680ab1ff446388b900aa22f41aa87450fa23d5c7ad88be80ab015445c426b8ba618c202ac8c9117a085c45787ef117e0dbc29983ef1eb6187c82d87e30fca1f9c05681910ece1cec36b81bd086222dc17b866d05820b0c3c4832b04d6079c2dc88b5049a0154458871f039e3e0c5a680890be6100c25385e50b0a02f2425c8c51196231c558884b117123963219132919722f446588c68803143c1f784009197014c3fa88e50bfa23ec30f88cb06ee3ee45d1c7e70f7a2bf431842858a560fbc6144225850a09a41124b75916e19c44614afb8cf6000c552c66b1185240e28a848891fb0e1c11f40218a6a0dbc33682f7153a48bc05687e50fd6094439d874f03ce008415f48d792060f6a427cbc1245d014e02988c483f309bc156405383f22c040298cab118d212e12d825f10951fd612d88b289872e8c4274053918e22f40fc80530fe912fe25f84c308a23edc88e462786ce1ac48c791ce84eb0a4c8e741fd86ce18242ca86b080a7014c21f411386ce044a029c55700a5044e30480e480a7189c0fe862702260d9c10b867300a622ec5ab85c516e9014e5f08367042e1a547cb823b00a62bec7c181d1154a06f413a8c968c4f044c1b382170ce61a5446b85f30c121814029800d0bae189c57d88fd047622ec5bac0df04a242dc5ab4afb8bc2240618f8ca1063923f60e792c90632178246bc11306ce085c28c86950d623e5c11e89eb012a2f8447e91cf22f6328446c88d705ee38ba47ec5a3039e198c07183f70a9e40b2089c367042e19cc480811303fb177c2e085bb2592094406f82171f062a92089c9010aca2ac410b83670a3223f4353860709161214227890315f6044c11d838701be07f403581bd02a12bee10b81f315f62d8611b820c95f708ec7c18d989207185c47a490186ce146448086b113d6146448088fd8a3223f2480c6a7179a27e247ec21706ce463c3588f97239e037c5928319029638cc3178e3091f3097c46c4275842e0dfc13a47f583f210fc28c821706ce3f2430285f30d562d847208e570fea152c47c47f591760ec447e87f5120523e65f886950f1e11d45ba83f7017606f247ac5c511d342dc12847f58ba6129a114c5d3175d07e646288bd03f2231c46482290c2a23a42fc87f491d322cc1ad923b0fa20dec55888af227632a23fac0a71af6211404588b2845322f446388c9045222bc5bf80ad0fea22fa114c22911911f7645f80ad0e8508a610b837b0bf200341af8f3925861f4495d88b51e5e303445b907d045119465e2834118450e367b9890683f3194446388c911ea22e445e835506e21d1412d87dd0e9e0e3417681f9115e32ac96588b083f32ac406081f911d1194632888c711eb22e412f88448ca3194455888c48ca3194445788b71192231c45c851306aa31a462548cd95f6243a328c90111f223d446685350ca135de29383750ce2338c26d8b308cab19ac32a8fae969f0dcc3378b4e99c72d5408f8ce2957b1f947e08f7a84fb09f46924ab9957a0f3455c4d71823e19c47bd4d1384b6249a3c8c53f0f212a365468b029a0b259407b89b099fb08049014cfb843a3282672c74112c1338e338922c99bb047c3378498999b2e6c5aa4b5f85ae074a277c0c106fa0d7c10b9013211a2d7c6658fbb14f613bc1008bb48f8f19ac3e34ccb818244543934cc98cf6074a663c61f1925227e44f9218988706cc6214cc38fa60e5241bc8370f2d1ea61ad87a8997f3f541c383671f761b9a65dc3ef06ea1842577c5fd15dd29c65328f6f14e1170e2e18245174d32de31e885c993b23b464e83f6996714fc9604bb3a0260d7c10b8ba9176639745e2831b0c1e08042f387fe995722cc12d88b8995322dc652d12b116103e67ab8f5f232e20ec08c80f899430dfc8334c9d843e093a64bc0bb017e008a64ac25b128932364a1825b12d1321618e93051c6d320e5bb820c98fb0c7c3bb8e3698f33dbc4e34bfb98aa411c2f98609001a2fec6068387017e0b1263ac9451e5e250a639d1410c1531b605681968d67149c5cd86b298cb17f48c4416f82360be40b745ef8bde0fda631d33301c123ae2fc85fd11d5278e2fc85fd13c529b62fc85fd14d92fbe29f843c8bdf17bc1a64bd980862fba079c18b01e52afe1ba8abe8247167c091415582aa2f6262fc3632421316e29293688b870de42e14835834e20d2595c1b31655315e10b8b24801713f40054ba9a026085c1bd8a8506be2ea23e4c36f0f912f8e6198be2907b0be441e442386c6) (ReplayFast.packedGroup 6 0x273240dd04b25d51e46263826c8f07274456089c28e57272c63c89d083e317e4202406b83e201aa361cfe72221170e12c8a1282bf057c5ee45618a7e134479644c789223322220d06d0d85031688d856104a102ae05587910922242a055c53f0d8e45ac29f80c50156030422040ab8a7e1b1c1ae86bf018a024c3c88491070606242638303225a1e0c8698a9f0156463c37591bd16c902ae29f809307061e4424886c7098e0c0c8968783153e03140558440898f14fc5a786c6818b14fc06286c6848f091c217c62b0c5a3c42123cf1b0c5e3c4a062d16b031214fc0498247085e170c1c180c50a3609c41f0810b077a06742798c3f0d7d03163c884910a7e134421780c5048e19ec70180030926390c88d9139103638a47288e4d057a28b2217d12d048f091c0609348848f14fc9a486e70d7e02ac0f0d18f0163107407040ab87061e442488f2f0f060a9c7a78ccb23161c6c583853f09a202ac721930b1c9a367402b80b1048e3944217862d149502c672683831e9e03241ae8385098e38a453d872b03c218bc15690b91c9d023e04780b0969f0d748cc478386821e0a3c8c79107064d240e08f4f1e5e19ec527c67d00051e469a48791038214fc5274b0781820e0c88d84c70ac309347dd8a7b0b8a1582373c0c10706062410b83630ad6027460686e6960b085c1b190c88f234d240e0879095b7112c7e94ad78a1a2322383c70717752b4e29f906c8f2314fc363878f0f212b4693889448f53244c49489210f52245a565d27112e1116622c818095830e544e94ab38c7a245a557c50d12512a9e2848920952b3aec4e04a878a1226ca450c52711412a0659d854494ab04945a74a5397362b1a527c6c9121528f62b892148c7f18fc0e14a33916a06c442d48ef8cd623ba3b6c7750eda3d442a04a2b85f22b4250ed1bb12e514962928540940b0c3c5bd488385ee220a207c51f081d280e285863c904319ac410478b8a121e2a207c659231e112c2078fcc93f704fc13848838cde220a4f7c50d12d5273e28f860d0ee5243e99f92ad0f29242e29f84d51cad1df67d28c4a8e5f198401d80e08d1f132c60d46238c921a3c3e187c50efa1f4c8c246218a361cba05ec6210c4602f2144c2ff051124261bf8c8e920f0cc489849058026003c0ab436986d20d3247fc043078923ee04e860d1f2d23c66f38d5702ce394205cc0b901c117b62f69187229123ae04c8bf691cf1a540de8f77017e09da468c00f0219086610c8504919b060414f817c825f04e40978386804310f401088918c1a02741b38f96905f159453d8c188e7f082491382128c4f147431345ed8a5a35c219fc5ed067d0b8699982e08dbb23d47f442e181520f4465642c186620b82143c37b243900864de802112a5089632180ce80431b741b0907105da00848a6924f06f6492450e8a2b0e7e0d5c336837511221f8c3f287350e760b0408c8727139e20bc0c3853525ce0854143822514a62ec4321864b01ea293c28e92bc91232d545ae8a5316e2273a417c9cf143a28ac0c38535105d1cfe50e826914551c6e7da900f098d008601086dd22d624f2010c0210dba0d8483882ed1492070439385210232224433d84d511ae400c38d83750d6e1fac39f82c104d22abc5598787154d224639380c1087a1ebe1d0813f0421008601086dd06c2259c49e922b118a1ebc49283771ed625e476287e48f5f187c5d289fa8c0703043938133025a084620d80e08043008436e836103822344915893c8043254c01088cd11221ebc92489ee8043233444887af249228cc18981592492008428f87af0d8e1dcc36f860315820ecc33681f3153a08440568a548caf084c1048657244d234633d90030005233644887af119a27bc1b0924f139d233644886dd06c20dec927914d12ce0d5c90e8a2a9123249444888c5110225e2448c6dd225624f236ec7af13110db619186dc85eb0db40d282f4904b087c448477386ca41823a3c6671639166e2cd87290c250a168a48773050914ee29d926884e70ce41a0827305891c6e5698acb0f0e2b5a12ac3f502f500864d189890042014c12a8747160e280c2898b4b0ff622f45828adb15021c6c5aa4747904a22f4502851318961d1c3e84825904a144c62587d11eae3d6c12d8a86904b096c54a4255804209544de40ff862603fa12ac9bf0a2617e41aa8c3d0c3e26aa07fc25501fe317a161c09515e60602010c989127a014c01087af058626f23a1c26905de4b9a161c825124a1fbc1b88c4f12f219b45ae87e50e7626ac30f874303220b0c3c481e7197a259a010c0530f5e008441289248e8f3d5c7ad89fa804314d40c787ef0e8e25e417b8021119e186c62389668f5f23344de40f98f5e03e2467d16f04a9233612d8952917b1c9c060812d02660e1c07047ef83de2d8c62b830d0fdd20963938383018204b40998cbe8fdf02fc05d88250045095610b825487eb03fc082802284ab09541fa47dd861a4a8a3ecc4cb224d1d1e49289b712f214bc17b81250cde47f419187c880a7014c21f435b8bbe16b2163d1e30c2905d6324835902e909ae4578125116d015630f8f1e80a7231c4628ab1117a23143ee805500a62c04135835f06f6478c80982170aaa155c00a8673058e112c2428487053e2f1c79f810d00763e5a163c43706be1d1c00a821706f60d7c006834d058e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x192c17e872a880f101c2848a8704b6253a3bec21104b6244a395c437123e174c5e885248e37084455383510a4e2e4a203c36f0a520d4414b840702320bbc30146b3811e3232350c25b12851a4e04789148ac315842a346038cfa1f7464a897a8a83149c5c485410ac31e547ab844089bf137c4ad453b822a062c84d451b924606b44c344df835a2452220c98313161cf448c440f882e011a09ac13524250e5628d850507e61882108c4a9269107864ad813385e609a455f412d8e4e04b40998440836b280c4af41ab8996112c29d40f99992219a04dc61f0d65024e585886c811f03e40498bef011e14fc3c186f6811f4d2404981ab0136023c28684db09b2070479781b515ae26ec671897c836b03040f041ab81f2024c047850d03562b5c0d9898c83572b4c04dc09301f2023c28484db09b223040d993491712070479789b119c625d2049d34901f2023c04984df2632207c504850b24922604986872702322c7a049c0f9011e492430185090a1a14fc04981ad171241b45c54093925241b4490408f8126023c0d58b3d01f1023e5f781ab0a7e03e404986f701821c9c0e0809707f2032435081b5028a009404d84d51be61b1c6dd8d911df601ec02b808e836b06ac07c853f01261bdc0e085270d8e08448368395036a15021cac1b31166096c46342118cf6158447781b316e906d63ca87971eae1f4c1ca8a7114ed06ae0da81ab0e4e04b409980c1042206d40d587fb0706499c52484e90a4e0304049853f081e1cac3498f690e36096c4d246938efa1a4c4a5477d8c7a2992395c6150cf6255c4dd866b001231944d3471b8c7a2aea349c77d12a9089634985f3044906d60d580f9012606d4395930e84ab24149998fdb015106d63508ab2835703e404981ab04aa024c07c81ab0706499c3d380f90126148c666896d036a2172049d24901263cbc8b587db03821c9c33d835d20e214fc38d84d510fa19ac420893e90fb19ec4dc931710833c5c31686b2812703e49248f2f012606c465b47dba49203e43c1d16b26711dce33686908e8f1afc8ca46f18c3e24da350c6a10a7e063c07c81ad0dee1bc4383c7e90eea14944c146f1a43e2b1c5ae896d0e8e261a350c0f9249245ac99b45a78a52294a1cac98d072a262a2c4c509127115ee48784db0a1229544ba417f824a217207cc17f0af603e42c4891306a6169c75d89288b4f01341cf889f122d16260bf804d01f2492448c417f8b1205fc33e45898b4e01342bd92490d420e7c5c58589267e261a2c4c04d0b121a862d3804d249225b438389868b4f05fc2d3867d9256096c49f45a7809a15ec924881f1716112c2658109128e26342d387db0eea013492487728b4f1a8491d83950c8643ec572417f809a15ec9a492490a7e05fc378872b0cfa1e0c12d89c10a1a169a395c31304de07bc5b1905525da008c05d8bb88cfb2e2c294872b0a8a1e543cb867d1ebe1f4c420839515862eec574484195d60494562472b94ca1c1c53946f1a49241b20bfc04d062615ec29481090996207c395817f023221042a48f5f10fa096c37889c090fb3d7c378895690830134924857b103e19f43b9c5291716151233ec5290f2a3d7c2a4819306e625b22c4c7730f2915ee29380f90af619f44ee8aa7009a17dc938879513aa3d5c2c489df155649244eb458986fe16244e1478392a21c1c4a2467d8af6253c284804d06ee2cc44878ad10cce2c744a8457b81f219f4493857b04b6246233ec7830cfa096c4d947838f0615ec4c248099016260a3c1c509009a49240268377166249c414b866712da0464404477384de0c1c484472b86fe162233ec5090b4f0dbc1a985290a86297420382970f42096c05682ed02321d3c49f92a3243225ea2cdc80b135d16260f788408af7492402644ab831a33ea07cc04d01f212a63938133025a14fc220c0c101c2106c21e440f86ca1b1c3b9859b0d5503e602680f904ab09bc09a830720aa49ac061825481f303e41c1804d24ce09c666487a68467096c43e40f987063e9c026cbef046603e402693490156085c04e8f8311b23aec4714233809a4d2410b8a1717dd03e602693491966462c1bd8363042e1a545fd40aba69202ac29f804d17de03e435f91e306c6085c04e8a851f0608ec0008ca1120238dc1808b8b046625b2055c53f009a2fbc07c86bf269202ac02691e306c6085c04e8a851f0608ec0008ca1190903e610b89cf1f1618342d3918a81630edc598929b15fe0a5a049c63d116d01365f793490126242c72b853f01562ccc02680bf015a34545f9878f0a36115c5f8809701920fe405888dd04e20f7485d8e4b0812014472083e70af502c62a387970fa61e547af8caf0f05013668a851b08ae2fc45f980b101c239942068419200242ec1da8e410952382c725802d0b12000c1f3804d2231024e29f872b01f214fc049840e812f087405d83f3012e021a207c67d0881024e29f809301f24d2405584410d7e0dec8c5918f0be600342078271139a042c147821d0956008a4e6c659231e146c20b8fcc881f463c2f9800d081e3f74255c0bf0161103e32c844b081e12ac87d48dd8836008c1de810b262103e629f80f90e573cbc36340f981f214fc363867d8cf645ac263c003098e19f207cc53f0d8e3cbc8b580ab0a7e135c29388dd0bee1e547ab80f90e55237651388dd1102) (ReplayFast.packedGroup 6 0x192c14446219286316c4b0459b84b2097c4f045238a4627022bdc7971986250a29ec8b5034e2452291c927106e20d216cc31b0735095e16c82568a3b1704173450b8cd64c5a1d6c3ad119106667f58df300c60662121c2430335139607b898489b73fac254c06301c11266272843088830dc41d5874d0eea2d1a211c001043622d4203cbef0dce023a10dc001080e1a6c286821a880f101c29184910002231c45c8aa5117e026c30f8faf09b61f943f48fc10eda1ed424c440797de00044648385118e14fc36381170fe90eb60d389288747148c2fb85090c96448492a4373813a2ea2177cc0f1191086e10d88c88593085c1bf81bd110a02ec05f83d10591086e2918c0e840714742448bd9090907861af877c836b0c1c2114195976e0e2c5ab40018a7e0784000835f0f9a080c0f08001269a085c809837b032a06d450b82ed0a520ddc9618f390f2a079c5b489710cda40d4134908884070784000820304364d344bd90350fce1b5c3f2873b0cda0dcc10b90132492285c1768969134a09a409982bf0322079c3ff861b185626b210dc0010406078410b8a17031e4d3429f82ef2632086a177c217142e0dec1af924f23c649249a6851d0c4e17cc353800d110a20c42b680bb017e0eb41e892bd0a79086e29483770c7a25cc4ba8c991f7106d60f08217142e49249a681b512b1080e0f08001032b4d341af84ef0e35000600084a91232262c101819503c2085c50b83a3130106565c58808800300040ca84a9124e1cac0ca84a9124e000410181e106ce101c28588fb134906560f082030002065420384410436143429483510c3e3e5451d82ef259625f2220c2030002065420381e1042e285c2858529133a085c50b83511eba187c0568f95037a0bbc4b8421b888226ba0cac20303c2085c45e81950436285c557419583c222f431040018002080c54a896903c206544d2850b03c2239c938897a832b0d8c47d400184061a8c2bd80010a522da43cb87d3185e142c2cd40018af6080c35181e1000225ac294836f0a1a1b6c0ca80ad042e25847a387a10e9e24b42ec8b2505ee2562220c3550a1a14a43b58c16800315ec10186a30406078410b8363088202747c18a85047600046508a190a521d044d7897306aa2a022bdc2030d4614a43838b690f2a3d5c2858a5d015a07840de857b206a25622bdc1e10a16297405681bd04060dbc29f86c70f1e15ec2948b690f2a3d5c28581e10d66233c40589368e0f0784448895f03c2239c4b88f6d1342207c98c8aca8d47078445e8927122a0784351892906aa1c1c450891c8e0f085c04e8f8312211a8e0f08217142e086c310c741123d080e1018bee8c17025410b85a715e64bfc7a542118e961882101c3f9042212a4286870707f2084425481ad124e247c1b88fb90fc61f4c1aa850d0d4617cc0f0809d22e6182c10147478ef2249a378c82b1ba10cb6295832c8d530bfc5074275868209d216cc75505b118fe0d68b3a80d702fc03545d58a5a495a2d3c099160903ee0c480fa81570564055456d81e218fa26fc4910f3d0eb634a86a885970b4416542d986820b6215cc18b1641084629f821109520eb2108c1e1042226340d688bd125108469a081e0840722f426f41e1840607844ab808f12860ae44a641e183c2080c4aa82111226151c3fd879483c3080c0f0895506c2253410181e10422244c294808f12861cf430f87e90eda06448a681331289080e0f0853f04061d1c1018c9103c1080e101856d011e24b41ab893f143225042fd86f11879080e0f0856d0406023c1b0851d247a177c2d3893f126624dc2e9861f0e7a3a0c3f3822b0f9d169e2658933126e24ec2d383cd0ba91a4e40b80088adb1ea40f0853f0e8e1ea429f86bf03c24ba4349821113a615b44e347a983c20d84108871ba49e2442101c71b129e1c6c420887d0f5214a438d820312ad21f638d884103c20d840f0871b0c962bc44a2922b1255210604789428ff73d5c39e894c8fbb1f448d047838f0608b61168d808f072c54742445988b2060a38dc71b03c214fc35f91950f5214a43c147a983c21c6c29f86bf04224ba43d447db9ebe065a3c1c93f1912250238dc71b03c20d843c1924f12711e0e0f08361229a192c57881e106c21df6927892e8e370784047896912c60d84284871b229a256238dc66d01362582301c5ff15dd16be09e8ade8a8b149c5c743a990fe06020f0c3a91306262c108891903c202b42a284dd0a930ddc30845458752084438343a983c20ea438d8529015a0dbc0ca8f5f0e92023c2a292a112851516294836f032a3d7c3a4808f254214a41b781951ebe1d241a98f590fd224b42a48f6b0c3616ba2a0cf731305146e7b9894c88833aec4d344078a52180c2a243a38a1620220f0c3a303c208442b041e18a820e8c1bb898b0a52101c108808f0a7e1c1c4c1844109ba187c3f3843720b61b5c0c88431079a146c26586c703c2387409e896c8a830e8c2a0474b831a0e52395c74b13811ace39e89a887470ea438d86b30746151a38dc2110efa249a1d4c1ad0422249c29f825b075115061088918880f101c10885408e0f1c1c220460386de2c6a2a4d21912b1101e38d872b080d0e8e3ca87a11ebe1d3c2a483a30232180a203c4070d651c6e395871b0d270844349472b835a08444938211035a2484553808f09be)) (q (ReplayFast.packedGroup 6 0x14bc5b78573136625ec267893f061a07bc94081830412041c92c41a7932610dc7c441339366220c4bd40b7816e04cc0d381b3137606cc0e288190fa1071600089b7257610ec4d041b385fa0d441b8866b240e1f8c3f287d30daa200c4cd81b18c921a7c317868c834f00044b380b7026625941b892070fc61f4c4b583550e8a069a099c133035b00044de41a18002259a099c969016e26e417e86c106e219ac29685731366133c9228f2d1d7e192433d830d14b102de09980b712ca00044b48021035a10ec0d0896112be256430f828512b906b64b288bd0a5a0dc4448896112c62454195895e834f10ec4af41a18002008426781a0816f22f4000802108760dc41a882fd016e26e449185350d6626a44d087e50c3e141c39d8f95127606443f78977262e1e220a2cc7f0e9102de17e814506e219ac5ce92070fca1b5405b800105fa0084267892716de25ec0d0c1bd017e09dc1644145834226540d089b90ba6069c0a2861f1351051617e81451ed5069e2e982fd13fe204c8e48a0e83430bf41b8866b0a5a2e7490385730fca1b5405b89b2828b1f9436a8a0f136104ce4a1800100422ac41b8813313be2784335920705fa1f9436a880313b104ce4a882fd0cd62e7456384370fca255436a8802816315cc4a840ab986e190c3c987511e2d02961798aa0813710648dc4097812e29443248a1a812f191c3258a1e812714e43d5408f8bf617e4537404d88920292000c04d000206cc37381ad115e4d240fd93490dce013400081b3070a14fc21186f680030134000850d0dce026c0498097011e14f44b080ab12d215ec292408f97de0dcc04740978a4e1434607409386f6013429f858f0312024c519808f042e404c8f18be3211e2fba049c04d0b1e09ec04985270a1a1a6c1774093809a06c434d809324de025a04dc6e70002013429f8b3d0dee22e4203895b03821f1c4c340978f8e09b2049c09310b50006383800080ab0e943e187c51eae1cd491c86b68003013402a886d00022fbc46483ad080e25ac39380c1038226ec53387af12f9015604b836126922fbc448808f00aa1c9c0e0811901362594099814512ed026e9a4800100aa03040268bef1122023c393872f038214fc211809b0cf619ac26a8deb02ce356a04dc05501821c9c3d78bee80ab2fbc448808f009a0d8400087470a7a02c49158055034e245c81a91c90341015602688b7115e22fc1ba866d0266026c0c88054816302c402641a185e2013433680b795fa1a42058c0012671025e026853f10be000445c86f7080e256c04b896d14ce07044c34097809a14fc00086f724de0e844c3898312fe3fac1e6853f0d8e135477d404d812e1b9c02640ab8e4e292427b81890341025e04b80ab12d64d244b480b712b602c448a81891492188427b87270343200427740b7812e02ac4f78ce48157025c4b480972692000445a80ab12b60dec1b080b70382259439383931aee2d7c4ac40b7812e2454058c097064a2582055c09726922fbc44886a0812f02ac04b9349016e086c10a8d770342070405841a18db626ea05bc21b03420d840e281c1016d07161458917038233244bb41a1843607141348d7705e2089411a83830182068408c8abe846b2fbc448891312320d5c44f42258e82261a0e2c21b088225b2055c097269202ac0e28881042b1b6c4be41c586ee14a400088b715ae23242a183b725360d643ca863f0c3602b415d88b9042a2a0a055d349012e02ac440897b064a25ca055cbef1122000445b88b306ae203c14388b8812f4d2404b80ab0389086e00088af043607ee0e088c2838b000429f80b103821afc48540b18db624a2055d349012e063c293800101561c6c192852281572b5c19488c8812f4d2428480b106c2025c05580b703820516915893a816f2fbc49382ff123e187c2a3879b0f321ef436a891b0ba6089431840ab81562fbc05883610b62149c60883770d2a0dfc7af8f5725861adc41d8341068e087c33381fb016e0a5483d4097a69202ac5f7851f012e000429f8491038a0304524872709e61354397872d028907162848f9d124e0bfc33585470f321b54401891a816302c4284934917de22440e28c5d12a2261c1ab8371188507169a480010a7e14245f788910d8e31f40f7856106a20bec3fc8d13122502c65ce898b0caa260a055c50926922fbc44880010a7e04441d180ab016207140e08d0509a237420e2c527154e2484489854301ee0d5c17f864b0f2e1cd40e28910816302ac9a483a3225624ec2c48377000214fc59882970162199c08c84d701f902ae1d185090a4e4d240558c5d130e0dc42a240aba692000408885090d2a02ac9a48001154e08d448c40ab86ee0bfc3958377130a2e2427280ab01622e446e6833106820b322a2c9b10d46261a1d1d34900020444284853f09220e8c1b084d1245619fc6e843a38a12151c3d0874f16560e8a284d349000214244618c5d115e203c2a245098002108c45785090a8b329445c45098002231c5f788910fe907160e28508846b0dc41a882350a8a0edc33382ed05f622c430d925c87470e8c4c24509861207bc10440ab86ee0dfc29380ab02b214242fb80b10f2a07bc514474186a2227a1c6c38d11a51cae1a88c428e371b6c4d7470781924d22373c00126911b6e286852706511a8e1a8878a8c7b3d643f492068513) (q (ReplayFast.packedGroup 6 0xca6495832b128e255419489510896101c1ef88b30a6e133c1b788591632493c1988335066e0e241ca894b16e625321c4c13102024942195c32912a20cac05b83850d810cae22584070a6e0f7c45984cf06de216405b86bd103e251c4a181a906550ca61bb8955129a0ca44a4436f92aa02dc2038389128e1af44ab836f07be22cc1ac924912850e261b7832106a2250c20087e50daa0e22200c3df11662d7490386670cda254458e894487130dbc4a485d3080e4c0428c834f129a129c2f983890b661ac21b7c3df1166101c05b83770a6a0dbc4a589490856155c4a6861f0e7a0ca41f785070fc61f943f38951015a1d9c3e9873b0dae1d14218895707961af44a3892b01c216bc0448945097e10043368119129e1e2440f894286df10ec20340b787be22cc20380b70a6e133436783df1166101c05b84cd12aa123c4a3836f10b2108e0d4851a86df255c4aa84070876252c30a85f91e4102de1ef88b312a213bc42c848f128e02dc297895506de061c90384230fc6252c3e98c2f12ae1e3c4a78733129913be4aa848f04be251a247c3df116646544954423880e25344a48517065210ac8f889508837461c2ea43df929a106c1ef894712aa25242e9853506ee101c30f873d06521f943f389510daa1ef431885f316f2255c264894f0d52477c63a441b87be251c4aa8377129210ac20d81a308462162215c4070a6e25344a883298cd60ca2211c9551292174c20387570876255c30a894b0bf23c444a6861f20ba3c6a20dc3df128e25542038f9d12a214dc20d843b0eae252c4ab86150bf2393a20dc3df128e255444089451292174c42c806f2256177c6a943df834a0f7c4a18881128a1b7c49543df8a6a0bec1a881a506de0eac17a87c91f2a1d244a281190c363d7c7ab8caf16ba02b433392a512550e861b7863d16910dae4ab85f9129505ae3c0816b105a33e20b5c16b1b8637021abc94b0bf6269a0f4c9e313b617ec4fb41d792aa31944d24029815a06240c6818b03d200342f981d7045a10ac011806100524a14542836b102a2de41ef84ef0a1a3d741ab436b86f60d1c127916b150a00342f9850309e2109453f8c82805307a40eb822d0856062c0c6802319b600342f98347066a08f40e7810d01460184031800d0be60d1c19a823d06f6404c1cc820708320fe40c4802907be155c991836a80532e4458b8bcf17a62f5c8bf8be117be00a42dc8af4845b075c0f4818b066a062464b80bf07f648ac01d841b21b2076c02941d78a4a075a0edcb8d17222c5c0ae8baa83af0cd41bd8393001a17cc0f4834703160cd41bd822d183a2a1411e809f22f6156c090806100c6075c0ed8419208222c442b893300de4a2a0ebca85013e00342f98347066a08f40c584ff24ea45640f1810d181615fc0eb867f1161075e0068b9517422c44317870b03ad08b639b8cdb161107a61169103062a0c2c1a3837b03d2093c60c8061091e328c2e083fb007e2e141d041e9866a00342f9822d22060c5418883470312176c29384370bbe07a45c29159047a2ffc11584228a4f177c0f48bde845b440c18a85df045a2f8449f422d868e06241bd84370a4e4dfc0c4843722060c5419a85df06160c441a38b8522b214a405f853d2526003411d9285045a21ea29ec00f066a133426790c5078e48242c18c09012e09b46608c71079a1602294d103062a177c0c48437170a062c0c68023007e0fea293d103062a0cd42ef830b031606341bd8061091e008c1fd8399007e155c8e54525817e037c1fd4523a2821a7228fc67b1a710ffe1ed911b26f9008628783fe8003000401040538002014a0f4c00103d106de00081b68a1b000445545098002225a27bc001124913be000887689a30004576449580022312220c00114e9108e0008a10880f00044a943b78002265a1d6c00113450e9600088688747000449e43a1800228fa1b9c00113550d5e00088a48683300c44c41e1a4c627aa0d5c00112f214dc26481ab12da07843ab897c83c300040d5896d12f2078448b91930312112c1a0885d04ba25141ab880d0816103472e4357800206ac4b6897903c2245c5bf84c90682217412e894503121a6c22585370a2a441c03a434180022ac44bc41e1800225e40f0843b12e625c42fc896f0e7a187c3dd41e192e621740d5896d068222dc12e81e112890d06300885c835700041ab897d035622dc225897909920dcc1a0891686e700041b889790a6e06945b687490fa2096c1d58c2f125e097c4a2895912e2073c42e8363013a3ffa1abc001035622dc2258979099214dc1b883010682245c0d28b6d0e924a3c12d83ab069e25144ac86590e42080a1a0c00112f2097c558885c835700044bc825f10ba25cc2648537087625c41f781ab122e14cc1b7825b1eb6187c28389450fce02b407086d7012a02642188af3079647ea195c70f16a10ca630f83cd052d0c964c581a5124d0bc668a815d1bad0bbe4c681a512510b2610b92dd1f2d0aee1bb861f0cd60a5e29586bb0fca1f9c7e086d70932125214acf2720563cb2145c7b30bbd0a1e1979156850b00044bc4235800226fa112c001131106560ca8436843737cc7f58215a5ea05f20fdc1fb016e096c4dc41fb83660004010837103420bf44df86490cd614b492241b3956202dc12d80b7036625a20e2c67b0f0d06ce17e8223124e) (ReplayFast.packedGroup 6 0xd5e63283568ae7192432589b48ad711cc21b8dd68ac305846794547822211dc8cd42e58ad24dea165c2e50596089a2a2c11102a90b8e324864b16050b2e1bd82e515aa0b2c2a382e30cce2ac41bd839306660cc44948b5d0fd23d644a0854516b1151e165837b05ca2b54184894085970b9421d82ca8a530934412825085970dec16581ef061248ac1998beb247d0b2e171837b0a8e0d7c10b90130a520b5413b824f0ac229ec165454785ca0b8c3338ab10a8e15ac5ae8faf139515ae1ac87e30fa61d1452d8a0a8ac30dec12786970eb9151e1728ab105c6199c797891516ba1fa47ac892d03de0c2491590ed0666151608c8c6d16490b961d1807b25310b8e17182e4874f19ac55a42e385c60c241d3837b15aa2502163c37b15aa10ec2ab82c68a871464000453f8d364b021d3c2e305ca10ec113830905da3cbc4968933126a19242e985f90a26148a172c2e306120e8a171cf2f06fe0b8c2af907120260cc4199836105ca0e9c5418119015a013429f83a3044e150c48a852f12c1150e52d87d10fb6244229fc9c1149a274c297d2430e790b8e1bf907106620b8c0f7852f08760e8a297d07106620d7c1b0834f0c3610f41bf82e303de14bc29ec53d0a7e2854522453f8bf617e4505453d934a284c2ff8a588a5f2ac41bf82e303de14bc4d28a5911962742297cab106fe0b8c0f789111ed61f8c3e989410e8a24d2294c37f2419142628486fc8a4f059c0b08dca8a4b33dc0ad8d028a3719b44b644e589ca256a286cf8910d9142630380431ec5141e6b486291ad5140e1e093090b6913c62a890ba89df405c2ac44c78c320444095888b1bb505967098eb102ca352225fc4c90b9e0b6c8fd408b81160132253c027258e14220ecc36311d60764328823a891f0c1442144319c3e358c0ae8df08857155c730436f86de2472214c91f034a260a211c36b086d0e26376838888370c0451041f986c607e2203c2ad04de0c72200c77718fa37740b38d3a873f381c1cf8d0e87432e1c0ed439f82ba374a046c1a5011a248a1c4c67b098d0dbe0d28980854b0c7415242c590561bc4685815d1c0508662b887a4838b0d1c10c41bf83f62a8a0d9c4cd024b262c09289b88267112c0a690ab1fba0ae42438567078904960e281ad0266133c0928491124e26b44fa842912f63fac0df8998824b0b140998491070a063c09281ad099e06cc1cf8109231e1964245843b0dea24140be41c5858a231a099c9b313320dc4296813303890cb620d9206838b112437241bf8cde0712099c3cd135904964e081ad09220e1446381fb024a0bb40994125870a12440fd8125060e04ce8f481bf136504961c2849103f614bc0c3897b0266049433785150212133c21d89ad13322694196851307de1dfc9a786cb0c8619a2162c2c50742249a1b6c96901ee26ca162c1ad06da0e0444382c502320dc4903918715590db64bd8371023e19ac90387e513323f0419689ac858b26b41e6899884d30dc4427422385fe09a20e0c537099a1d5a060c749089613245b640918a321a22013c02706fa07040cc80c1000204b41b580e1087a106435f836c80f7000435f405784560132013c0010d8a0e0c060840714f63eec2008217049a0b1485b843d04460dac0c780c907f202749a986ad06de36f47808d951ac6015c03d802707120242203c56b080308941efc25b00990e5635f879c871344fc374436f8c5e3c2431783e91ad10db626a935e825b2ac4096436b95620eda16cc79d05b10ca651b8a23197628e2179c4b70cf2141216ed3090df50ac606f80471c42081c1cd855702a908a621d805282a719ac2ea91871f5d02c617c836a809b054c203804d016e244c29c8229128e1d5c4ab9365023202c445982dd0c9209a44a8926f128a0dd4336882714c61adc96c873884d314b43358622845302dc489840715620ac44aa40b1816e244c5a5895102a602dc489840713ea2514134853905ba4a4408c8832809b101c2ab8153080e2554026919312a2252416e85d3065202341b88946809b054c13d80b71226101c4a7804d24de13344a288b3022219b432580f71bf64a9c6fc404d929e25540a989510a5a08a445980f712a214b40a980b71226101c058804d128e1fcc4ab422982a602dc489840713ea25144a482f30c9608a2194c0b71226101c9b2811902a6464c4a887f305ba14b4335862312ad0ac612f885882a702dc489840702a62ac442c42a98992226a0a9c153128e097c4aa42678a5a2af491741539286054c797894482a7101c05b891312860ca44a8866b0a5a2dfc9b2805f02320df41ba8b550fca1cec7e086d51ef6253c28a81531f4e22ca0a9c2b106ba056466e8a43107a054c22382670c86040c15682a9140a1232194c0b71226101c5bf80ad0a720624937894506ea0ca44a78515089600544aa850507da18444a64329816e244c937894516e222cc1be83290f390dae336832b86ea191c5158c5306da1f0a194c4070d7a255c8ef853112990b7605b8913080e0bfc17988b313ea251205bc0b707be22cc2038329129e255419589470d7a255c323851105ba251490f866d0fc61f943e98fc10daa1a7484e836b12a214dc26685a5000d0b76194894f016e101c19589470d7a255c28883df11660c2c1b7894302ea254426682dc86df0cac797894686570dbc42c842312a9)))) (q (q (ReplayFast.packedGroup 6 0x4a3c06081a6816f07ec4b783b7016e133409e8adf126502de1db81fb12de27d448d899912de27d421b81b5016d07ee4cc869b1eea0edc1b58437123631a461791ea816f096c05b41b592de095400a83851f3606d40fd4255923622ec2ee87491ebe2d244ca4253834a2152118c3c5115a0f0a116c67b23ee000a10fc20100021afc8ca83a284034b1c1d241f185c625a20f4c51303e2453c61741dd899a05f20cbc66d05090536042834c82670e140fd40f1894e1342043c21d24e6021c1268a7b1f760cfa00ec0ed018a03cc1bd8ad515620b2c070843b0aaa089c2ab854f015a08b405d80bf0c2a00742ef819701e249241008053002a02b40a68133058905360a8814d05e64cea078c5df002a0c6c0ee817d043e07a45bd80f083d3177c30a81e926460f0453d8246843f2ca410d41dd8bbe18540ee901d03d24c8c100d051048d07a621b891b10523d7453c419786f6462c1c981210666060c2188133a03a03c69918328803b005430a80ad22d6186407881210306060408c801d120a0bcc34981e90a6a065c2978f590fd22872090c54500a503c68b5837b07220c540298111058a05440a68fdf21a60ae2076c37b15aa0d7c10b9013024203b411d820108760b2412740ed802a0dec1658ad501e60d7c090916b20260c540628111013a03c410f85690be600340298217069a15b497780ed0be6003407982c50a9a154c54d40f1a026048418a809d00a60264062916b0222085c1af80f315620b2c1bd823d18660804127824d11da08b405f8c97069a3f7c0788132843f014c55885f30c1e003434c87290bd2434c60f856d02672904162412181e60054090924906f60b2c10b882f20260d7c0628ab1026608b405f8b23069a15b42ab821f02fa03b416d8b7d02ad087e5e38231238208ea099c21721fe445497a855702f904861bd82cb042e20bc80980c515aa0c6c62a85a71752043c64b809d02424454029904f03b62f8a062c0f30aae04cc809821706be14541bd8ad515620b2c0628537089610ec3398487090a0a7c51e90f10faa049c5cc83151fb9031628a821f002a04cc10b835f06f62b5455882cb018a0a3c0a8825322d601ac13b834d253a10ec12a86731f7e1212129c28f043e04cc809821706be0b2c18d85df17520274129428f843e04cc10b835f06f63eac2ef82558876094e3399322843f0dec0998217043e3eac56a835f24920b2c41782530cf6133c28a8ab1002a10dc2ef800310422f841a68831253a4b4c05d80bf16cd094e21d87d50a11087e0999013042e0d7c28a80f306f62b5455882cb002a10dc10f84c9089610ec1138673090e121414f80e91f7e208a062c6c30189087e5588151042e145400a843715f6279c5d5834d0876155c33982c5051e03a494e848482671454099834701e6153c1a4821f043a10ec1fb850508960b2c1bd8ad50c2a15ec11341338a2a03cc1bd8ad515620b2c129843b0aae153c00a825500a60b1c8b582c50a2a05447b18133147a43c45cc42c780a60b140a89115017e04ca12ac0f3002a153c2ab8ab105960dec924825502fa060c88a8391045a02fc1a6843101da12fc0ab4255862a060a129c43b04a6095405f80e084ab094c1bd82cb04aa2ac47ee8ad501e6185411385570a9e10c48fd857a84ab04040838c9701c1094e1bd8ad515620b2c01d93330152007c05d927321fe45ac0868315099e060453d8fbb04aa197c28440f385960dec8f1839b07320ccc07983150876094c1638101020e325c63190fe858f478c1bd8ad507360e64079843b04a6185418a85df0f3a07741998ab1203a4bd43ef84310b5a10dc158c8290099094e1cd837b073203cc21d8333062a1e7456a8ab10596094c88a8177017e10c42ef82b10b5a10dc163861911ee394a163c5152286467a158cab10562464c482882f0789094e1cd837b073203cc21d8333062a0b2c2ef817d099a133c46b82530b5a0ac641783c084a747d4079c43b06f60e6419982cb05b2482c21891e304a60b1c19b83350f3a0e6c55880f302a242ac0a69193003e02a407082b10b5a15aa158d193040a3274278935f086e11cc6e840f3a3c60dec56a861500a60b2c16c82c707320ccc198839b058a15442a5842b040a0ac4127824d192e23b490780f309a510ae1bd839906660b2c16c920b0862094c1638ab10bca10aa218cfe71fd110ae1628227073e18bc21542b184a60b2c1bd82d9058e0e64199879d0736478c10282b10499094e21d843105960dec163839906660cc455883c50786464c0a8920f192e29ec129443185960dec16c82c707320cdc19a839b23c62b545588011215600fc070843b044e014c30a82c50aa2152c241919308ce235c28288ed193a0814218847d086e279c705448385960dec16c803f058e2ac4855843b00a6478c56a8615044e03843ce8b772022083412590b7086215ac23ec50707d211f40b0815d1b9d11f670081671b890b1e16382cb06f60b641cc920b15621e74088919315aa28f4241847d1fa23efc2f28e56858f0b2c1bd82d90f3a04448c9851507320cdc19a83330736478c55885810876151c2ac83ed11ae456c11382c70b1202b405d80df193a080410285e510522d5c53c854913b116261298acf01c1160627982cb06f61e7408891930a2a478c56a854b044e121421d8f670af719ec285804d0012) (ReplayFast.packedGroup 6 0xd9c34a801f0896080c0e2829d0cb219cc0718bed06b6473a071c007097a2264991401f8a8600041b3843b0a0614dc003869501c6007c00c82b90e0a159c2b781c70bae4c8a071c0010a6e150c2ac804706ce1a540b581830302038c911813b15e60b0c13b8b2701c105ae023800108760d9c029812102aa043c04c804111d61a9c59f40e3800214dc2a1855906ce10ec2818047000e060c0c09223096a04541619323156e177a023c001000e10ec2a183670d2a038c35886ab0be61814304854f0aae0034209850502d6140c07781bd08a227e4023824102fa12d409d9323070e177c1038be5184909060039223022a0c4c14d85df26460f641d840478aae10ec07781bd00a6011c08885a7021d011e00382c5096a4c8c2ef90310b82081c12080e10476011c02f83448483037c12841bda5f609d2077c0eb01de057a0b5c00106ce150c07186ab0a9e1ac42f9800d0d2a10ec30284130a0a155c304841b0a12113c22689f9042e19cc245816b037a08ec06f838705c6240447a836a837b0a6c6cc416b8ce6099417583d081c700042a18367037a05ac14e80e30cb2090410b854f0a6e001c21d8673090e488c1e68537087619cc132810d00460bae46b8173000e4c8c03585de84cb001c00b80951fd608ec1329322848305ac14e80e30cb206f4000843b0a860d9c34a81c50ce6121c12085f30c0a1a9c006919f0a0a0fdc0088c00848305ac2a181bd053a038c000843b06ce1a540e28673090e19640038627048208f4103809501324c8c46b82eb0ade0f6415c802285d73fa400c8b99021a16bc878429d800210ec2a183670d2a18242d18fc9047a153c0e240e38a8600041b3843b0a0606f407185370a7209d4936829f05d6001c9918a570bbe0c4c247805302a220aa13ac0070bae0f6c99140e38a86000421d816b037a1a540e282750a0a1564000843b06ce1a9c120823d012a0a7407183f684eb000421d85430d2a07141b38503000e0cf413b8a85001a17cc11e904722f6081c936866323960f6c31a91d082d7000421d869509e613ec27f816b08fe19020b5c16b06ce10ac0de80072646177c1038bb482d710c4000854306ce10ac31b81bd083610ec34a90b70676198c071827502d50cee225847105d737cc0afc17d02bd09d62a181fd153105ae85b863709fe13cc18b831f04ea473c19d82eb02d637cc238817c85d713fc27d90e1096a0baa218c36708560a745da442b89e606f4000854306b71a9c2ac41bd88360004003843b0a860d9c34a85570a9643047e485f30c0a1824006841308ea40b4331829913f2085c14e823b01be23d40de831306b5104e20983f701060382211c475205a415a20dc0ed00010f3600c8feb26bd0ede2e9800687630e1c61242a5a4da3fa2139c1cf0e7d06f63048367037a09cc152936b22a90eae18685de86d7315c0a8806a869f0004100433f8a8614641004331879a001a194c37f252d0c8e33588668637106c97e42fd95ce2d02171cab105b7009c0d642d9a646001a164c3b1000d0b1e24e84e109350afe0418ad8851f052486385c727064b9202ac2ff0cd614b402a420b86ea082a134d263036909562259106845b19ac3d3420b85f219b451592450f8a136423241b59e563c640d3c6831e59061e6fc8dfb0d0637c20b7c53506ee3d7c7ab91970d6e2b1c08c8667024e1e9a045c85b0116257a0b5cfeb002e006446a415f858a014a05bc78102d6058c0af4007876e001c4cd80b7086e246c0b786bd12fe266429a818712ba0d4417e8fb31f29061e0c380b712360edc003899b02de0ddc29a86bd12fe10dc0d3896f05ee19b4001922f04d20d043f2832306a61cec15f894903ce082c49941a7816e246c21b81a6830f02dc48d89991176061c9258748830f02dc48d83b7000e266c0b784370d7a25fc440896f06ee0eac0da416f816e246c21b83b7000e266c12a897f02de359c45d81871f3a26520c3c25512fe0edc003899b02de359c5de80b7086e0a3a0b7c0b71236001c4cd83b704aa25fc1bb85350a3247bc0c384370d2a25bc116866d0a6e07048c980030ab222ec2be89930962128c814811b02de37fc5d585050e1a116c22e83ed09cd095605b891b086e0edc003899b0a320b1c12a896f045a22048f988ba858f02dc21b83b7000e266c28c895d173a26548f9828fa32611cc6184255816e10dc12a8e37060a24ca12ac0b7123610dc17b82fd036a25ba05bc3b7000e266c1b587f31f41001e05b897f04aa246c1be800712ba3d3c4994007816e25fc1db825512364d9408c8007132a0a3c45d89f50aea25ba147c0b712fe0edc12a891b26ca04640038223132909560038995031e10dc12a8f6d12dd09560c78437000e265405b897f076e0ddc5638f9d0fc61fa47ab88bb0fa63d641859197023209544c984cf0301095600389950cd6000c172869b08ae1cc43ee91db1f9603d44ae834f0f5903068d39334800f001c0608861123610dc4cc8f731321030605b897f076e089c05b897f076e10ec4c780071236492c3e8923b01da2522003c0c106d6001a060c0b712fe0edc937896f16e222ec9b28119099202c44c94007876e14dc003843e816f3e7c21180c1132a02dc45d869b1eea07ee296866b060209a20dac95d034f1b7c49940c183f625bc1db926f123610dc29b80b711760dc434d8f750602)) (q (ReplayFast.packedGroup 6 0xdac6d98ff51b5900ce043803301b6037402b80c900be024c83c85df00da335202fc05f012700cc10f850080bf021c10f80c900be060418881d500c2003c84c80a306be1ffc0508a7b03c63e12043c087062a087c22c81d4810f4b1c18a91030066036c06a80dd043e015c0648d73012606040c18b0f00ca039c01d81570fe245ac04381148127024c963803301aa087c18a839b06821af46d38da31b721a1415b850b1b6e25ec0d581e081271fc418a821f0126060c0208c590156300c8b581e481270c5410940338066087c04980d2810f041c28a837b0a6e2c64225850507a24064041808681a7178406983410005034e7c88e5281274b1c019837b15aa3e9c10f8a3d21e23efc0018e2f0d0e393202dcf63264e240a019d2c706f62b547d3821f062a00cc30c80971ca500ce019835f042e4b1c1bd8fa715aa0c541de8bb1043e03240498173081e016a049c21702fa44dc88a9159057e08ea019d2c706f62b547d3821f0192024c06980d9006628f487883690a6e084421f4369a58e2b541de40d99ec60ef2069c093258e0dec56a8fa70c320da410f80570192344406980d9194e41e46be4093a58e0dec56a8fa7019205cc207805b0c32344406980d9252a35f202dc173258e0dec56a8fa7043e040408383bd0a6e049c601805b212e2f9c04980d2881f4b1c1bd8ad5043e190c1b483bd0a6e049c30391fb180617243df82af0be10ef6064879086d30c549638ad51f4e025a10fc135043e04d424284cd06d204d41de86b903a50ef606487ed04da0e6c35c8d67062a293a1b4c0dd06d2177c03685571ac50da609a831509090d364c581a9124d04d69638135099a0d342ab805701ba03243d3821d0c2e0cc46a8434d81aa03742ab8ce084e3020422d40a5814a09c209ac465258e133409a830d03de4a0414585bd0b76497215fc03f22a109c66838d0d06863422124c25d04be110210ec91f0352260a050c21d042e02820eac0f11a1603646bc40f181ba036c66940938a2a112c8fd82bf0a09015e02b81ad04be087c07840578706499c06481d500ae313404981d10a7206743b289f5026a037406d824919364ae439f8593256e10fa124c1d108fa10fc0b9809f081e4ada02bc38324ce27d402b867b000619ac2394245848a097412f8a06848b170c51a41d588ca0e0c04985390192075406e80db00ae404c64d843f013e334a0eac0c90706499c56a826d012614e40cc85df03aa085c809835f19360f94339803f077a105c37d41d583aa097449f41d58bbe284c50683b70662391209ac0c904e102960528e3d06d63912052c389075238e202bc41f169614e49b08feb0a2e0e0c0ce80930eca27d406d80dd08e60924232805702ee4e840528557026902960ea803d19a2333c198838b014a2ae209ac01507060624104873f042609142b48ac922fa04d41b4405781264d8406d80dd19a600f420e8d1d00ae3552124cb4b26c2145c4fa85390706067406e80db0906122c2c58fa70eca062423e839119a6005433d85df081a1074406856d069a092412388211ab5122e0bb84858aae0e6a241c765062a46542ab847d88b2334a239c0c90f4e1fb48ca87f688cb24c412f893e88bb0c4c2ef445b881a0fda21cc537200110de18486c6886b01ec22144318bf60132215c00f078d05be0b7874886ff0584730412384de0d8c54282170b4e45cc1bf81230475106e2bc8cdb100d0aee19882ba87ff14dc2a78294852f187c14b43eb899a04ca1f4c3b710d50f9e59a91f287cb393472183431c750ece1d98910879b261449081a910c90ece42b81a912610d2e28a834a87630edc092406d876e24fa003c06d000d0ea61f5800687130fa4003436b87ce001a1a1c3e5000d095e1a182568423132c10843498a4e14920e2c34903890d6e27288b884a706bc12942dda3720b72196c37106590d1619f83b2867712dc31d409181220d3a013cab1004d0bae580800085870cfc99842a181320b0a14ec01911a10a6e2bc866084ef10e4271843484eb28d42fc8a2e84e725a45868a7684cb3f24150827884831fb43d391ef04d908462258b99216604c4108420380a6133c80841fd842e0d7c1bd834c82cb17bc28240b78a6e13ba037c06f000d011e3b08006803f4204129885e8017000405b801f008e106c00583ff216e185c6f989e921d6060417383888017150c1b380010876011c05b816b17b2002c20d8007264607f444c85df0bae09cc39f85c10b7607440bd80530cc20594173814b26b105ee0808121992e0942005c0b7003e011c00080070876150c1b385030016153c7e486ab0c1205ac911817b2646080c1d4812084070a8c39f85de82f73fac6f981812361002e2a1800106ce10ec28180b7003e1a5400586b10be61814304800d0826141407781bc801702dc02380010876002c0b5c18302aa014a005c17b0d4e00042a183670876140c05b801f008e1a540b581810016071414e823d04ea0a8c936416b82f61a9c00080b7008e10ec2a183670d2a04840b582a301d6071411e417b8a8600042ac80b7803e011c000843b0a860d9c34a85570a963f2435585f30c0a0034209850508ea40b482b845501d605ec05b8052803f011c000843b0a860d9c34a8537003e155c26684c91f92014c2f98605001a0ae420984f1016e488c087401f800214dc023843b0a86) (q (ReplayFast.packedGroup 6 0x2cc82e8ef4806f05746a4859902ba346c2c98d4b16b61c643ac8039006e05e404685571aa102362bf808c82bb00dc10285990b2615fc0ae90fd1a4e345c694817900722d6c38c8759011a08142ab8d2e811b135c22b8443011a0ee20aec7530e2200dc2cc85930afe0574141803916b6072c1dc8d5504f6115c8eb42839a3e3474141905d1a410a0e31581ad0aae349201bc2050b32164c2ca83d7006e0a0c2418d4d1a5a0e9c6b243d799da33a46738cf300720e9e40882b485070e9c22f85990b26346c6a58283045605740e643a788be00dc10285990afe05741dc87530eb61b6436984f922ca345a0aec3f9011a10fa02ec05d07ad00d622f815d00690cce89e80c508850b962ab843485b746a4102905d04a1033e00080cf0889098e87089e881cb08ac131408da302023418785950b260b0c23e82c906661b042c9859505860c142cb85d114f60b6c1b180e485b717f42fc83f9151e29b416d86070c3e19b41724333a3020fe4046830f002a16542c982c30d82164c1e785970ace159417d93451fd2005c79083f726d9023604683f90aca0ccc8d48459087a0e9a22dc5550e2d10f62c98c33182a10f42c983cf0b2e16542b385650c0e3fa48d6827125ea4db40ad817d00a511661fc833308b6023422c847c88b746a42b2800b074f318c7f44333840a164c2ca83a70002160c197833314f6093a1d3c47d07f202341d384598bf20b242cb8595087a181c4da43a78b2e164c24b843c818b00042ab913c811b11f410285930b2a15940468001227a03142ab83db055503162b285690cee17f42fa80c50b2a164c000913d0aae29ec3158f24818b16542c98001227a166431580c5074e155c53d8e86874f16dc000857f03721bcc38886cd0c66155c53d8f22818b15941ed8a7b091d023623e85970b260314360849b0bf22634360820505da17443158027093a0e9c1a8866b08b20dc422d808d0ff112762e8905d05c9126e9a282fa892f0aac24ac55705f50aae1558d54818b0fe421e831508fa009c184815107f2014c06284d302220b12247cd2b06d63a7223ec1ad044e0b2423e448b8c9231ca23ec12508fa06b2242c313026511f62cb859508f9120e73f836b1a4511f630389b288e734642398d3084e708ac1394473871608ac140827312d24cbc7a7445b931a04cc486445985c62802220c987034a248a16dc2db15f217f4545441f91fe120420dc5650516005c7f4440f86de17f40264407880e0c7a1e8c36b1e010b967998f4305ca22621dec66b1e6d0eee6f9817c875b0b6437a83528747281c51a85fd145d0e7e6d58cdf06d636ba1cacdf305b10e36335920706e7472434543698afa1a9c8564357a0b2032a1a9cf111de60e246aa434f9a9e0ea476943419a2a3904194c36b1c950bee6b48f0906d63ba217bcd5505bf3b641d48f1085b717ec2fc8a7c829b053428242cb9aaa0afe76c82ab86d63bca146ceff1dc60dac6b040e3980612dc25d80e28417191c105428b8ace0eec1fb41d783ae0d5c026408f931a023c1458a7682b70e7c146816702b63402146c5611b910a2e2fd860313490a161a9804c84d303dc48a4235a102217a112c921034a26120d0c09d0a2a145c0d083c123720aac2b280e1055e03fa0d0c225013a145c0d880531e5e0cfc93781a105de0dbc2aa83251e323b7c2fc862d06863c8479390d51df506860d0809c844b089418285de844b027428b81b100a6145427484eb02aa46c47fa8b6b097a19d416f828a83630274266813d060e06020d0c5551cad065e5d383e3100903fe27484eb01fd05167fa82691fd1048e1b58d3a81ff420c25e409d84020afc026814506c603fc0d6809d0246073c7ff4145840203fc0a282bf009a1fbc1d14145859606841468225092a1bdc17d80ff059613dc1008001046a0afc026828d044a05142ec40ff851a08941008001046a0d541428373059613dc29982f5092a0e8c15f804d01fe068414682250402000411a8355050a0dcc17b8197237e1f8c3f287d30daa06c40d6409d86e608040008235057e01341468225011202740f483ac85970b6c10042c786620b1a15fc28d044a096c0d6417180de05c2146c2cb057e1f447ab828d050a46fc1b942cb869e08d215fc2bf0a7e013215fc69b06f606b452d839503410ade1a18d32851b0b2c100426b8446056c02a4229876e1a420bac8bf118e12540ba81f71186028c9b2825d0576211a0fbc229092905d624a805308760134422849501464d94029876304da231c45780af0a9214bc13588c909ba05d41bc88b11e9e22d2051c8c3014622fa0dbc5170b15028e1988df3014607dc463861f1dea40ac5528ef881470cc46f98efb023237cc198828d02a237cc1c2805307f2135421d881b01462ef47258db108360a6c6c481b71bc50a364638027040214ac4638b7f015a187c13b87711f82125c2238f0b00a6145c29c87f3118e062453d8fbb24fa478c44e827f0b763c243178f0084770dec10b835f211a1ffc8ce8029018e3e5c11d828d19f9028e029811723c61ff446385850986028c1c688528147028c12f884681470d5429a89fd19263e54056811905da028c12f92a305f9078620484808147028c42440d9861207bc19440d380ae028c0d78930814723e447040a1930a0b244c040939392097c4e84087850e2b3202fcda90752) (ReplayFast.packedGroup 6 0xd9e4fa809c844f089c04e4361a1d602720cfc19f01390ca629b809c85b7153404e42d58a960272168c4c901390afe267809c8557145404e42838a720272140c6bd013909ce21d809c84af156404e424d8aaa0272124c551013909162a7809c8467145c04e4179813a10ec16c83ad0afa3d9c2108013058a05ac070857902f24362117c6eb00162f52115c5e9082508162b283c682bb052c0ae42018b8a07c62548fe883d70de47a9914c83bb342c721836b1c7506e66818d1502c634ea0d6d02b04ad06860318fec82f30b5c2e74055938a274c1ac864900a903fe18586c081fb0d3443540e5848a0134119886a818f027407f8555099a005409e81810b5e0c1c2ef8179018e13340be853716d60b6427d8b530a75031e07f84cd027a05f40c0830701ca05e497a85550a6e27d400a8fe90cea13d429d80c70db9039607f84cd027a10ec07e812701ca4d5a07ec4cd087604f40be901d027a06c426680ff087606b40c0817d05b20c1c18580fd25ea3fa433a86c1120e160c00586ea81ff04f407f81b1013a13348c9843b23e60f9c0ee901d034219d497a81b88363177c186800103d503fe07f9193040103fe09e809d099a47cc1f381dd030203fc0d8867525ea3fa207ec2d501f907b6266809c83d7073428e85d683cf40741e2828b090107362ef8001113106b60d6809d099a04f40be85af119a177c3e092f524da06e67f482d8835b02740bcc4cd0a6e04f409391fb270642dc0c082d10a5103960d68675270601c67f480e1009f1b040059332806b0bfc245402d899e354401681b91da900b60ac83a9005a00d47808eb50bbe000444c85d71e1e170474f804f20e61c94174821f00e100d60bc8de302ee385426783a91e0241942ef8e8101ca0c4c01a85d724da3c320b6c16d1aa106e604d857d234e3a046c48f09045e08fc026416f82de4afa0d6c4c9027a0c2c0c041978002177a0b2c5a3212d05767608eaf06863ad2091c21716460932059ceb502463aba046cedf03ce357203ec51508f6119c23c931280c3446c0cb405f829a0592028cee507a2358a024c5df0002175a01cc2e51dd100de76c8f1106863bca015ceeb1e160dac6b54001813a023485b8061000216642cb85950056155c024805f006e42dc06a862b007202cc1b5824b1e1500e669d8d250072345201bc7b91d5e39dc6a3816d006e014476a405f8aae164c85b859705f501260158557011a164c85b859705f60184435843b134a00ac2ab808d00020e6c2ca8593066642dc2cc859701aa01241fe805f1a76349468a838b050209ca02fc0b306d6037c6c44049887626942ab839b0f7211cc757804902da133c029404987f207c45868a8d059201241158603071639c2024c647152d00ae04690b700c200042cc85970b261654141804900be21ac125815d057e00ac31580511de9017e2cc859301be3054025c783009901262cb808d216e0a0c03080010b32164c024843b216e07ac0258d3f1a3a355401cc38b0071012e85b81eb057e05b4029818100ca017c025803700f901262ca85930b2e0a0c2cc81ad00560124025805e835b21ac53d815d9aaa18ac6ab402b835a07ac0b6802b00fb39d41b58e78805700ac371807c81ab09246b640b3805a0dac6d88eb51d02392c03e87130cb901862cb80b300c205740648443037242dc10280d523c106e66978da501a238b20aec0610192110c2ab856280c302cc0648443087e0fe400085990b2e164c2ca85650afe0abc16d80610aae06b40f582ab0506057412580dd1a3a35246ab81b9050208ac5ad85e3039a1c4432281ec82bb3a5c1b58d2680c30b6c2b282af0166018474f836b1a5d018606484430b26165c21f85170aca0abc2b380610e6e057429c838303de005402b85591066081406d80dd19b209c42788a6085b7165c16d80c90886351c06e87b885b7032422185970aae0e7406e8d3e8507342c3dc836b1c850926776836b1e19081668a83290f7107ae69a8eab06d63ac20f3c36b1df506b676e8ef706d635620aed0791fda109209ad05d0d82160c1978f8c819f0dec1c9905d1f1902ce0f3808d80021664104407b80a610ec423403996b608ac6138714806f00ac37182b480030b6c0008597006e34f42c9859900723b3c739802b056a1c4436c80b320ba3b42000c59701ca01ec2ab8001006e34fa03dc5930b2e00dc0008d41035a18ac82e8d428003039401b85970b26000476c8557088603942ab807a800303942c985970b3200dc01c80010aae023473a40018b2616540d68135019e00041b0836704920e9209ac6bf01cb00dc2cb8d471daa164c2cb80371dd200dc2cc85971cee164c2cb80370072023601583a6807308147488e95040a3a3c2ab81ad0c5641747494037840a164c01b836b0072023474d80e520ba3a72072c62b035a155c74f408d807200dc1b58599011a417409a85571d023c2c0728e4a811b00dc0278039005a0dac2c98569050604d42218f0902ba000400486c90b6e0c540f58f9301190a0e2c980390b2e125209ac037009e00e4016836b0b32164c0d683b90dc21c7c0598f0305061c643ac808d02b20c5409a8070877306b401c8037005a0dac2cc85930b2a3f1c7fc82831e0a39ec04684f902f23782141cb5b0c5639f20aec4371f6d00e601b836b040a16642c982ab1d2e39e45ad87110db2))))) (q (q (q (ReplayFast.packedGroup 6 0x62c1728fc9067a0e6400382dd03ee043c09f81db059e419419784d30286052c059432f839e177a16ec335067a0b941cc845905ba073c2ef8c9f05d70cd419e839907610b861d48e4085bb06fc30c8cc4859f1c5c19a833d05ca0e640c4800704e607dc09f9033014a0b74192403f886e2f0a003c2730f7e46e47fd803f0842159c1558271000e0b542338717066a0d1c16787e085bb18bc006871685a706241924007856609cc8dc82d3058607dc3df856704e200fc1d6800704ea18bc15a82dd002a0e240b38c610902377a16ec7bf04e646e415582b305a60b0c0fb803f075a001c13a856704e218bc15a8227165e2cb4282844b02490ad611382830649001e01f827305660b4c1d691b90f7e0b0c0fb8ffb01be354c0038db31d063bc415a87110f6e189453d8f1285a71efc2b382710aca10847fd91b91fd21c2419483830896116c19a8347059f08f499942c384e60afc01242879ac60dac772422b823e046c491411d823e047448b413f8742014a038c01124c101a61c0813f0865013e172843f045601c41408bd500921854034804e845701c41408bd5009208ac16c4071887e0954117822b05b20abc038422b8be63fec9848f670dea0a1c0af8013001e10fc0278255045e08340068fe905a608ac01291128543356c78b83891df10a1e7b3816a8457093417282450afa0da48834069855e42dc5b080e0809f0b9412285f30bbe0a1c21f822f004a00341158fe907b6116c03384a9089601a40c08311009d0a1e14382e3087d051e11782af07b63fa40a38360850f10fc02985df05ca09142f9822f045605e4006845b07b612cc7f484b5173246c40af42759a160e247214255845e012200fc01f0ff9093e1b58d5684434aac1bc8f52843b078c30f80fc843720440e4421581ae21120f9c86d10ca217442a86470cda0dcc90f41e597d2122a0f1c21d10c5077e1948af3096e05920ecc383089610fc0e8c409088907160b2843e836b0edc07e417b847e0ac20b9d27d04410596119818d1f1d055e0f686a70c2a307405ac329016904c61948049039a30e2097c44b0905040602481cd172d02d61558254810714bc431406b897602aa034c1ed0276085201ec1ed004a0ca40638fe9045e01a425a803d07061b7405d85ab038e116a01ec131004a0f8c033806b216e3fa42b2822f00ca078c0ef803d050e048a035c2a5065242dc7f4820d0aca08bc1e088fd00d60c5c055406b85ee083421e853c80d3020c012806502fa06040358fe90b9201a401d801d062d020e09d817d00d64bd203cc2f702e64bfc14f82c303ae182c11f407380d600940be818113d201cc188829f05861b040da4073a5ea3faa035c02500ca05f40c0806b021201cc8978317048e089a039c12717ea0ff2035d01d11fe1c24601812680cb01ac032817c80d70094039817307c6019c1898015216e3fa46f9820d0aca0ca409884b51ff6156c17b848324da01ac0f28011038e141419f81d680d7156c0e8838700460384041845b036901960128181062601942e285c90b9a0834020817b00d3086c08a832901de1302032c0251fd206041898025002e006400784a900d208347fd83db022a0ca4155844b05c20ff485a800b02c9009616c8ffb00f2084c189830d062a00540e28353004a40740b9812f0202123c099808f047e01ac1c3402585b23fec03c8213061a00540e2831302fa0b8c16c8ffb041a019402d81f30049016e4828157078603bc1a5402580ca0d4c16c8ffb019208c4012803f01c2092c02d8641048e25a405a89b30c963a2202dc05b21e210d20e2c5f30dea15f47b3822b001a004c0078b5305c6016c0ab832908fd01e603c82eb00f20b6400581c5075a0d4c5a98043045e15f42ce9105030646f430985eb03b20c5c167824e83b30c1c40f812d1209071616c8079001617cc0978183038a463c32082c2838b0c5c0638133074504be19f8695203a1f045ec804308de125419a824503ce1414041808101c101e616c8ffb00f205ac80e8f6715ba0d4c29e823f169a0a847d6813304ea263203cc2d91ff6125c16e81d9048a126c03c83ad06a62d4c1df803f209e2f548de860f178a17ac197824e80f30b7415580791ff617cc11f87bf012a1684145812f02fa11bc24081c5066a19ca097c5f3047e05cc0978c87062d126e076849683b3125c24d82d905ba10dc27982ab075a0d4c083803f215a076479f449b85b2125c7fd85f3047e2d3406f87bf14f63f5224bc61503ae0d4a1c5c7a3015505be1c5925f1b0902760b7809c85530aa404e402d805a027203dc07b0139116e22d809c892b44f404e4135826a027203ec07d01390ffe1ff809c87d70fac04e448fa6ae0272245cb6b01390d2e1a5809c890744dc04e44398872027202dc05b013906de0db809c88fb1d8c04e420384060272239c903013902de05b809c81db03b404e42318462027200ec01d013903ce079809c88bf1fcc04e41c1838202720d9c1b3013911668f9809c88af193c04e4445901a0272221c7b9013910f63ab809c8877160c04e4127824e027221bd19f013910d62e7809c884f137c04e4425884e0272209c76501390ff6303809c87cf3d8c04e43d7a6ca0272002c00501390f469b6809c878f2b5404e43b996fe02721d3cb3901390e96805809c873b2de404e4393a04e02721c1d1930139) (ReplayFast.packedGroup 6 0x2784142820d03de14cc17a8a6a817f001c1398ffb056201cc0fb82731ff602fa00bc0170086004c03981f704e63fec2d388fd12d202fe2f9804f02f20f4c33240b984e603147fd80070dea05ea00bc07303ee09cc7fd8227000e003c1e186f5047e02fc00b844b08de02e4192816b10520bb453b8a9113c20a1435740b9801e006405c4017817e09cc00783c30556005c1e2828b0b4201cc0fb82270912037c16982b50e2d037e00a8e57048a2f6c0f340bf84e6003c05f83c280e7001c1398025058607b41e083c30ad2159c009845500e50316010803d016602dc01082d88167001c0f8403d84e6001c2b7803d04920b5400a80b3216e136c25082b900e60482059c03d049209cc172800705aa02cc0108068817f0b4411381248177001c16884db016f0b94034408f84e600940fb8227064a0f9201ec03d216e008413985cb0aca023c1e082d8811f42dc1398025086a0b6447f83c502be23cc0b5408786520aac2258716807b008404382730ade001c070858d004a136c1ec83fb007a0ca42b280bb07ea057c25a845b07060f04032408784e608bc0108227000e07dc17180871ff6083411f83251052284a043c227064a0252010c273009215bc00380e10b1a089c010824905aa02cc172822f0b8216fc05b8717018a0bec04382e3017d021e0038273010e023a062c2e5049209cc11785650ae2099423480c4817f09cc003822704920b5405982e5045e16fc2b28571134a0d0417d816f20ca08fc19281d700a60afc13240b7800e09cc19a800d150a3f240eb407385aa092403940b38ade15941e083c508ce01ce008800f002a0fdc9814021809209cc2de85bf0aca008405b808d078223fc1e282ab02be05ac00782570506016c1d5857880430b8c12282270092001c0708273045e17042b78565017e02ec1fd83f7004200541e0847f0269008600380e104e602fc1fd824d048a15bc05d83f70e2e03bc64b822f0b8216f42df822703ba0c9402985df026a049497687d924d9001e01082d5000e0ca40399345048a0232039c021048a0b5403940959a1639341d48e3a80430084124824d000e025404680998b7e012204ac249049a01ce00380659aba3c641d48ede804309cc0108271010215bc03282e500e60f745c081c707b60e9400c800f024e012404a81f7021e0d2204ac00700f339841708d1480e7008403282e504e215bc003804900d301a47808ed507523542032c2710ade001c032804905b1019613991af01be23a2010c02101be01242dd85c104a100ee77a824f1db5008601d84ff09fa001c0398021014a0ed446b402180e60b9403281f7004200ec27f84fd000e01e41e890bb012a0bea03cc07305ca01940fb80210076026401f827901e601e417180a184e60dbc19285f905dd00fe27f84fd007d01e603982e50042001c03c82fa813301e403982e500ca07dc010803b012a056c23584d2812b001c06f836100a20226113832480a318bc028407980e60b9403281f7007613fc27e83dd07b63fac2b8801908aa11dc1a4407380ca00ec00382d911ae001c16c827301de112c25a8c4102bd0196010803b000e09cc044825701de0b6485b80950132019422a8df313d2057c039818108e2241c21d80fe80cb001c16c8273096a031c0af818100ca01e418b4099800e0b6413980ef0132112c25a815f030201e48e04099800e0b641398feb1be601cc9a69332812b15a422684510379022600382e5012a15c41d28088812b07b415f82e5000e115400c8feb011300b4034c28706860e246a3402184e6013c03480f3004101a61398254804309cc0278257007613fc27e800701be00840058239046e026404a8f3d0112066c1c9814700d2090c82b833908ea11dc156831902b90226010800b04e6013c11785f30076111c003808901420f6c05280b3086e07dc21482ef06de0c940f485130c3a2462059c273045e0f6c0058f3d046e08e402785f3088e115407584c5000e02940058089260e02cc0df80d48167002c13981f708520bbc112836f064a11040f48511175a18744f240a180420264139804f04ae00ec27f84fd000e07b41c183d1217607dc996834901490086139804f0076037c30a802104ae13fc27e819f0336108c355403f88d23e02010c00704e608bc9998fe9014a013c12b803b09fe13f40108383086e11dc22781f7029e0d22010c03b0be609cc02782570c2a08bc9998fe9000e029422380df0042116401f80a1032a0fac2428307068a07fc2f3825081530cc4016403f800e029413980a9007e26140ca8485127102a64d2804d04b62b8c5708331076e3b3201fc0890806143c3b4877b08c2190c0488133130606cc00380df01120fbc1db839f1d9a3124216855c8043022413981f7085208941b783250a1e0b2420283ef0ed200843bd864308c60244026825b09c900ee38b800d0be61c5c01f8257066a06340c4800701be09cc059800b08764ccc054803b02be121c0b580ed0092177c098926d060a2412076c6dd05b102ce0c68273016602a407686c08167003413980b2807f1c5c006833504e60b947e4803f016702640eb403f8e2e0cd4172833d07320d1c0c6818904e602a411e80b3070610dc01f81cf0bbe0bac3768bde807f0b9405984370e2e062c19a8fc9000e00fc0868fbf059d02ce38b8335068e063413980a9047a)) (q (ReplayFast.packedGroup 6 0xf742ef807d0042445c043409b800e024401e82bf01a6007a048c00710ad023e14183d7033a0e0418e831b0a3d021e15b8d3080fb358488b8d36809f001c02782d10645013e01e8007057e0b4433587a704da05d422f804b8346248a01ec007057e0b4401e804b00060c8c037866b11bd012e00e82d121de2e04052403d85ca345200ec2e5057e0b4400e817508f6001c16a8015004e10542ef8b4300de0fa4819401d88f6119c23c82bf000e0aac16a804f00a63fec025831f063a101c0fc8335003a1c5c01e80a704fa0132027c01505aa0afc00384150312007c5f8404b88f60afc029807d08010076037885680130024003808700960d4c00e843f009e023c124800708320244463809b071208546c9409b876e3bf2048c1ed0482024477e8d8701ae0fa2048c3890662364c06b886280ef005412482d522b6010c23d84090d021c5c2b4807701d607b422a404f811e092416a83cf02b2059c027915b08f6102403b8716811f391c1c48e58809f37bc1c48de080970024025804f0595012e003808f05660f3c21f84091e42091422d80910092170409a846d234e1bec0254091809217042ef8e5d019e01341038782811f165c1e782d50492023c0ac81ed057e080c204804904321c5a047d0f705ca021c04780071cca37d406b888c811f0acc6c682e51b35021e6aa82e51ad101de021932c80e7001c821400980120ebc04c82f705ca35a41d482e51e610026013800900ee02640398f1080ef002404c8ee080e30b448d84027800e10fa004c0271a8200246aa403b897200c42e489e9010e3fa40078230806308cc2048262801300ec257800922b6056c01c400980760b448d38d1f0b0e12bc68084ad001212841948b37079e104466b90b7006234a402c871f1ff2072c13d86831aca4314152403b807611e40388d6480e70f3c00c4027804e01dc0394087883e407203bc00700de0fa2039c07300ee446c7508df313d21c2430b8e19001210646da805906ae363203bc07319020f3c19480770556112c282840908360f14008800f038d01de37c90b71d42026c6c68329092232041e782330812141487084b50012386415e80590e461c9437f82e90252032c6f28db5008608141574073879e006401c407197024eb201dcfeb00760f6a02dc1ed057e0e947f5803b8aca10aa01cc053057e07b4377401984920b54204803b0e2e12847f583db00324bea013c5d100720b7a00ec01d1dc235041c48ece803b00741d483431a9500860108027054101461a783430712351201ec0711961009e1728f0f05ca0e246b740219e2e0b9479b40179dde3c3c1b58d6e8027230c11589768017112c0984007802e001c13980e10042004c005803d05ca023c13980170042004c00380e1001600f40138049045e013e17282fa807b02340278036804f001c070800b0026009c16c400b8016001c13980b309b616ac2b7858d010d009e00980bb0015004e01080170026165c2ce824705ca00f2009c021000e0384005801704e623fc1e2801100261634930856f004e0b94024803d812201cc05c402789da27ac1234013800e09cc1e2800f07f6004c47f800b010e1c2401d816b02be00f4013812d0756016a013c27311fe002c00383c5001e0fec01d8013010e057c00b8027029d00f6139815f0042002c1558017058607dc0a7828304ae013c21788f080770aac16a84670e2d008600380e1001609cc01e88ed0042177c16181f700763fec53d88ff00ee0f1411f800f07f6021c1718579058a056c17284790666075a01dc03d0042177c012c0b705b1008682e803d000e0384139824b041a3fec010859f00ed008600b82d9017e014200ecefd06d6357a005c00b20ba0074139822f0092002a00ec00b003a0094172827300420f0400b8037859618ac01d4025802e00941398021078200dc047c62b005500de012827300420f0417d40258016007600391a901c1002e00b808f018a002c00e82e5007a024200ec00b018a005c01e82468017031413980210782005c0648037004a0f940fb82e3003a0284005840e803b001c00e40c9818a023c13980210782005c028c2e500a2357c770836b1df90316139822f016609cc01083c1009e01a2047c27300420f0400b80bf009e08bc03b80b30c5a023a03bc273209e002c03b40bf817e031417b82e5007a01a2062c62f002d02fe00b862f002e02e41728246817318b479d409180e63cc2010c01714f600840cb80730aca0244798857d016601a2048c0170c5a005c53d8021032e01cc2b28f3b0afa02cc047ceeb06863c2a039c62f0c563cca010ca7b0aca005c13982e5009e01241234017800e005c139808f1ff602e401082e501224304199803d00e607dc11f822701920b8c0eb83251af6388c38e8e588043001c07080b904e6023c7fd801713e6005c0478273004229ec1e04021800e005c05c803d01220d4c047807304e63fec11f8227004205ac18f918f0a79008600b82730042023e00b808f05ca00f482e80688173417400b408f802e02e4171905d011d02e601e80168123005c139822f1fc5022685b8122807b001c100402194f623fa00bc0c5002e0b8c010803d016601cc04481f6802f0084062803d016601cc0fb82731ff6001c05c804305c6005c05f896901be20a441f804f0c2a05e41e9809081bf089c53b8a891426) (q (ReplayFast.packedGroup 6 0xac0348e610b8a20cc0598f32805700140068017118e0b54003809920ba0d0401588330165005e00c85650ae2001401c803b0062019404c81cd20ba17041a08017005605846a381b91aa234bc8328299092606ec15e80591a4a035402e871f0b2218cc05e4031800a00ec00c85650ae200e42e8807b00d206e42e48299006235ba00cc00505aa003401c8049003201a4157819b008a00ec1ed80711fd101ee1d48161088501961bf8d62808b231c1db8d631cc236f4068819100f500660028049000e003403b803b00a6231c20c801900860edc6b14043876e08546ca4019810a2fc400c403b80720d2417840318d0635b2002c0150072001403280311916357478c83891df600ec79680270812105c20c90b70012364475180590e3e1c947fc82e90392032c7458dbb234e10e430b403b9aba0e2477d8c8b002a00ea018c00500ca20e43e08065000e00546458d5d1e563c641c48efb087e00c40d34005800e01141e5808d019a20e43e08043263a123c05a8004819b01140038101018202d605a81cd1e5903063d380b7806605d2022c0991df500e601c8e1f008a026470a40458072387c0138bc91796340c2ef836b0002387470882d5056639b420b86811aea170400480451c1e086c7064039807238541c48d028073340c5e483a91c3a384405b801900720d2470540b7801a01dc1d48e10816b124c70e402f805e3932059c5850c3e0322054cc7b18c20e24596409b800e00cc42f407981660cc405f40058f4e0014136405da19642f402e405b992621ca028c8511126046c43a404f85ce424c16081ac805b001c019802c807f0034027400f8052085c1af81fd059a4bbc609400d800e0b94006800f00b60afc0f6809b007e01e402880a8807f0b5419f857d1152102401f849480a307b402d83670cf60f74006803303da1e9c33580508137003402d800f067e0afc0f6875f00f202a41b383dd0a1619ec028407987ba0292006c00f009215c419f85df00020afc17282650be6016c82b843f001a0102016c0fd079a054c0f1400f80661b04003843f00b605dc15f800f0136469c10982bf001e00cc0f680070f4e01e4042802d01520cc41b38a25149a291c4418a308137003c03c8068801f00cc0f680070f4e01e402d82bf0bbe01240e680010ae21704007866b002d003e16a8249263a026c0078c3480f30f7402dc05b039a41740f6803300f2001c3d3866b016a062410e8cb8816b00cc0f680070f4e19ac02d80490ae202642ef8001039a0afc12482e505aa10fc00b809b8f4a026a03cc05b000e06c40f680b680b70b9405a80c100b601e2060c0b505ca02160428d14816b001c16a883301530b9401981ed0f4e078c05480330f4e06d44f483bc815705fc42a40859cc20e247254081850620ca035c02307e610fa019c03305ca02041cd404185aa102c38b4033810a02ac003806b008219ec01940ab8082235a035c30b07360914035830b03063cbc021818101ce045423781390046453419b8007038900ce1508033064501ae04282d90082446c035830b21da0f8c0f5406b8082021416c911b184201aa048c57725a902162ef83150092170406740418082177c8b580410bbe0c540f6813100921704229800b041232d40c1404180820206185831500d700cc0484041802a07b41948183030204ec02080d306ba0fd4013823302ca116425a808105b20ce40604041808207b40c08183038218640738115008601ac16c4041810a07b40c0818301ce00540e083290082041c07540418c320454021804105b242dc107809700da3c52040c1ed0306060409d83f5020a0d7409e8015015602040ef838a8157063419482d9096a12ec12680ab01d20532042c1ed030204f40c1808105b212ec05580e9096a04ec00a832905560424083868f031a0dec0a6835f010a40941094085870607b40c0813b0d1e04f404082d9097602ac00a83290556063425a837b000e055c0b985050b1a021488a408183da060409e8183000e00540e083290f62010c05585e115e612dc070818d0556042405a848102e616340408c031b1e360c066885706f63eac62840e18086300c1e440d381c2034c0138417231d038608482bf03060c4436080e081d7077c10840e584ea3932070c0e5057e001c08482ab08b20e9c3c7826d01d60c441dd80e081d70afc56e40e181c2395a072c2bf08ba2b72070c007036a078c1988ef081bf1b0412b40d7876e26b2069c2bf021204bc0c1817d0626177c1ca40c9923e068c43140c58c920d6413540bf930606bc43140bb800e2152043c44b0262021a05cc50d10c90146028828c816f087c07c4013823a004a03bcb1300ed02ce0b68eb481430a0c633409b88121c5a04ac36d0862023e4b580f71369021e168808f025e021c22582ab06521c5c205840d053a0b4409783fd05b242dc0038fe90b9228f4093839d0cc2010404a801f051e0c64107823f01c9021e1fe865308960b4415581030cb62b6c194813105b2021c38b808f965a31ec1d48c44810f0fc41f9827f07b2008a03ec57312c6191c4b5404f803a134a01ec26f22363f3c7fe401d807a024415f82d1013605d4037801d009e058c2ef82e500fa0f74034407d8bbe01b467f404f807a024415f82d1013605d40d1891101220afc168809b02ea01bc027808f057e0b440ba806f003a) (ReplayFast.packedGroup 6 0x86003800d108a001c05d800b034a218c003886b05ca0082009c007001a2112005c0070026002c01788670cd614b443588950c3e3ebc15d87e50fce21cc7e086d701420464049402f802649bc003801300162254063886b10e600bc1728235004100be0038013001621cc43588950c3e031c00f802f1eba040405683b71c2d00be00381190292016a005c02d000e0de4435800b10ce02dc33580ab087a0edc79780b1005e02847fb8199023202d4453896b05fe026205ac007005a21ac1db823304ae19ac11188890662109c0e68ef08163001c43583b706ee0aec1c68b45114d00be00388670cd621e443780c50c9200bc72940ab801600fc184808385ca0e6a005c00710d6002c1db82e5000e0b440198bbd000a12c4088812b1be201242ef85c10105002e016823304ae001c019800b1089029600386df10ad002e003828110d60edc79780a50016001c18488568017001c0198eb70016131a052c0070f95028e258800481330b1c3c28228810b0be41954021800a04646634013800e0084009885e80a30edc0808e4c8027001c4358085002600cc1db808900a200ee01d800280a3001c43581cd1c0a014430f8aa91cb5022608c80890cda000c0e684b107c60392044c00710d621c46638892810b001c019886b03120f5c07c80a9076e00ec00181cd06760f8c73081d1014900860428021013101de016818921762982010c00710ba00b40038375077202b41be845f07ae00cc0c4823310d60054051808910ce01dc6f9867b06462984533802107da177c308916b11110226003801506ea04640568033046621ac05480890c220fb485d80aa8113001c04440ab80663d340554089914e022442840ab800e04440958619111637a2054c0070151028e00380a310c50176168805c8147001c176886b1ede026e3f286d5000e026c4354099805a001c042886b111e028c44a8f6f0fca1f9c7e086d71066001c435861f0a62046409b809910cd028e003888f10d622547b787e50daa001c44780a310d502a616881d9010d028e17e809b876e1dca044c0b1114502160038085011200cc4478873043a3dac3f286d5011d026633880938662126424f408f805a001c119800d04ae00cc0da86c10cda3e2c321868a8113001c435801f20260dec009847d04763eec7db8089076e10d40f9408d85ca0b62042c00710d6026c00f80b306f6013405d8f6b0fce1ef41e383b70c6217ec4364013800e0c8c00940838612088203dc03304c101de01980a280e30b44247406b85561232033c1190141019600383710171017e298861f16e647b400b89188097260c3b786d70fa61f9c30f8fb900960c843a2898c80971a54003825d009a1b5c3f3876f0e6a0fe47d78fb90e7a1e34333851b06420c9c48c87a706ce0aa40c48053130a3ddc4ad835b0511011e13d803302221864025808f00fa011a025c04b1272267c13d807d06b226cc35287d70daa17e417f861900be28ac4ba405f861230b430a8ec28097193407b827b0c3200cc08880479bd20b946fc4031800e0134095825d06d900b6003804b008e21ac018802d00660a0c059805e808f001c0188283005a0ca405b80330192407c30f804680bf19ac16a83fe808f0b5412280470097001c0188329005a02dc141804b10cd013e2858012808f0ca4335829480630b541228e56805b001c141802d10aa246412f8926805b001c19487a7005a00c442f886b1eda096c026885d2596215a018c03104be00b42a08031935a001c016832918ee1e9a016c00706521e9c14180fd03c6087401680af06ee3ee43f386d7008d00b6003832900620a0c07e800d0f4e00b404181190156060418683b2805b001c0c880ad065200c414180fd10be1e9c01680d310b61d0c12d83b310ba315c0264031800e0ca4018867b0f4e19ac03280028063001c03383290f4e01947ce800700e2019402f806b00ce0ddc018852116ba1fa47ac81930232013c0f78849015e236a038c06700be3dc4003806706ee0ca43d38283003e2efa027c329009d01ae0038329015a019c3d380652041019e003806706521e9c3358283003e000c33d902b00d627b44f8861f07fe0b6c734406b81264b242cd4067800e0a0c42a4065800e0a0c00f403180620914002405f800e0ca41164031800e0a0c194815105ae00c43d3405d802a0174032805f00ce001c22582ab065214140738071173201aa038c3291806038c0f083c480cf017c02e80d303123c1c00580a880bf017403283290706112c09783e700be06340c580231732019c87885bd0151017e00a835d05561414204816b071e0a4402f4065800e034c855810b03120764097405d802a112c194835d05560c0c1bc826f00ba050c56d810b02d501760c6814c80b300342694045800e21940d789848087001c4324039801a05440024013807202dc0198012807300cc0a8867b1c360b9401c403b800e44a2018c01f03a500ae19480c307c20f54368401988960b4403783b70262354a00bc0ad0825001601c8005001a00642b2801700ee1efc01d88c7005600c453f8099039a17042c28df71d4e3c2c7a190a31ad500c600688c7000e358c0218e6080570014006801700ee00ec1db88c6802f001416a8007001a005401c8017005617440348833008a185c2d581a107a100ae002800d002e231c00c82d5000e)))) (q (q (ReplayFast.packedGroup 6 0x10a002c00d004200d400589211e5e003401a800b000a0a0407a89290416245a021cf2f009d00860ac8111006a008400cc2d102b201bc00c80731a15008600680050176002c01a804f050203d40108c2d00a900860ac80c90042033a01ec61503ae02b201cd16b0bbd00d60058021084a033a010c2e5000b002c0ac802102220a74155800507ae004c1c193a1003a3d5481580d8800b00840ac80350536001201ac02102b20e0c0884021806a002c1ae8021007e016423d830f072e00e40e6807b009d00e6005835d007e0c3c1cb802500c200e201ac00d00160d7401a829f072e244401a829f0f820a8c01082d10cae498c024806907ba001201ac02105a2002c1ae8159006a0e5c01e81cd009217044028b9f000900f60518c3a806b002c037830f0bbe01b46b1402180de357200dc00b08be186430a801b011601f46cb401f8016117c0eb401181221632005c0270042007c03780b30016262c00c80b900220bb417f82f912b625b43c78381007a01e40214021803e02cc0c4800b02b2008418080a90172023c052401f82b2002c0598189003e0c0405480b90042023c06981190101007e36080150166002c00882ed05fe0be4498895b12da0d9432c826f13f607d48d584ab00450046005898b003202e433582290f863d5c7d78982801702cc005804d01aa02244c5400b801600440108301003e034c08c86c10009007e38187d3002e26cc53489c0802300440058064802300d405c801f0022062400a8f76806b2614005898d0c8e14444c5926f076e00d44b6895b05f20d8c0658523039e17cc5da401f801626144c6896d0cde047c042401180160084022895b18d62632005c01f002226044c589830096002a008c011002e26ca008c0870042007c00b801101720274335806704cd00460c48695067e49bc4bd866d000605040408011017d021e0068086803f007c059c00d01572464043c017124d007e043806f01ba008400f898a813b02e4285867b0006008402290e712d9007e00f80cb009a18347c580fb022618e41498662811f06143804087810e262c08b80d4810f045c044804c80e3037468a406580de010e3608d14805f0b44043400d8166019404780ab005e02741bb861f1f7214bc15d87e30fce04640608043003e1f4c36b804d04ee0f2c038800d0066115c80988b111822324187884b23b5003645c800d018e07946ab402f815602cc017809c8157023c0598065031e231c019898b018a0224026893f1fc24b2c4bd408f81c2023c071898a811f02cc04780e101563d7c3a480651fc225ec4fe861b01be4b2449f40e3811e02cc07080651fc225ec54e866713fa186c2af893e81c3023c04e80b281bf2d4433e86df12d103761728d0a81b70edc73083b705ca3932059c9ad0166035600f804c8167035445f8033016503564d680d5002e260a06ac37b011e220479c897303de24da052c0a5000902ce4c180171359029608c80d280bf029486c400b80be002a025c04b0015006600c800a800f001c05940c1800e0302069c171001501e60038078805b00b438b40d1805a116a067c1d500150336078800a81971194005405780ae002a064c007224903161a6800a80df01bc005408b800e022a061c02d082902fe01682f280eb001c03a40bd800e4b1205dc0070fd902e600387a6816b001c13640b1805a10f2057c02d0d0102b65c1800a81572fe400540a78ac6002a052c007209502860168ff6813b3dcc005409b805a298204cc02d1efd024e0039078811f068c005408984b2002a032c0af0015016e00380a680a300b4282404381ba002a01dc0db001500be0d4800a804306bc005401f84ba002a00bc25f0015004e01682568017009c016801300160e1411980df000e21ac0178695003e0624010800b002e001c1b8838500b618443d383ed0871007e01780210086001c42a8007001621ac00f825b009a1c8442d401f800e21ac0058f5b0fca1b541c2801f013a096c15d804d0f4e023c06381aa803f001c1c2801f01390086010803b00a20224003809300ca002a049c00710d6002c1c280990126001c431800710d6002c7ad87eb0e9e4afc42d4099800e2112044c00701123e1c42b409383c63d6c3f286d5000e031c047885c8113002c003806587be21aa028c00700ca002c01d809310d60084009802f0c3e20741a8885510b6029404480508127001c12940658602002a021c02d0026002c1c2823301bd00ee003802124de004c032800b070a21ac57383b7008639340e6803a8087001c435838500850196010800b24de2d2c0494021800e219c435802f00420aec42a405b86623d6c30f87e70dae09da010c02d000e20cc08c800b10ce001c296886b10c621941988f5b08924c52009c00b0042016c0328007070a003443580130f4e49bc17e8093008702fc021885c8127001c1c282fd10d62144426804381363d6a009c0430026001c1c2886b017e187c2f6832d00ce2172032c00700b6002c1c2886b05a201944338099017d016e00980070016016c43583b70602218c12d8f5b009a1f944728f8a80cb001c1688867001a002c4288331000e024c435405b800e0034005886b00b60b44433806510a2026619880938cd60dc414b4065800e002c02d806506aa0b440fd886680cb001c436405b800e0034422800b06020192017c00710c5) (ReplayFast.packedGroup 4 0x261db800b000e0f5c00784a505a201bc22f8189000a009c11982e50082358c67b91e3001200e404a4007801a00640ac801100e6245c17c83750cda08a43e18f57000e1ad2008c06f00e1003e0078005058a00640ac805f014d003e00282c50032002c0ac818907720df4050800f046606dc03780151a1633bc066840d083201fc04c802d0136008c25a8021013e023401c8030801f002c0588011008e003c1ae835f00b6006a007c00b0162004c007801d007a007c727401d801601d41dc400f80160df41cc824d002a0ee4058800502aa185479e8bd51526301c04c800f0ffd004e00a800b07720624058800502aa006402d80bd03fa01d479e8bd51526070c9778a5e8023002c1dc81890162001416281550556004c00a8391003a0084239801100a10086155800b06fa00640ac84fb0896026a00ec0150556002c1be80a1031200640ac805d054e026c5fe90870b510066010801900160c2400e806f1d4a01b46a94021800a008400540198016001400c80218106055200cc00b0032117c010861907ae001418482d7006a19fc2ef8186806b1864002867f012e0b946f440219e5e002a00cc00b1e5e00640058021061200344884021801a2484002802100de33aa010c00d04d100660058f2f001a0bfc48a4005804200d400580050032)) (q (ReplayFast.packedGroup 3 0x417401b4005800200140198053005210741ce80b7083200bc20680632706024c0a283d7096a0342002c00d000200cc001c3b9115d000600580070772003c00480590c2e000401280150312030c01340018012006428580490ae2003c004803f000207340088007002a0164010800b07ae00640ac82a700de117c0c48005000605a469c830f0cbe02bc0354011801201bc00c8005002207342858cf48023002c003845f001202d400283b90c2e01bc676833101ae33c2004c06f001e001400482e519ed0026004800b000e003c168837d06da004c008806d05ca491a009c00b000e0df47a785de8023003c03782e51ac5) (q (ReplayFast.packedGroup 2 0xe00080070066014c05b8003002a0f5c1be926f046601dc46383b705ca103400280db00763652002c00706fa012482e8af70b823e32001c00d000200cc00180010066231c0038005016e00ac06a80010066014c05b835f1752085c60240078002003401988ae800b00040198053118e106420e800505b2) (ReplayFast.packedGroup 0 0x2015c00240018006000445c8001002e231a002c00d0156)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33181 : (runProg 6 (evenMask 217) (s33181,get4 s33181 0) p33181).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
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
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h20 h24 h44 h60 h63 h64 h68 h78 h80 h87 h88 h100 h103 h104 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s33181 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4140 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1017,Z5301,Z1017,Z1017⟩,⟨(R Z1946 u40 40),Z6382,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2757,(R Z7298 u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z227 65),Z4801,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1322,Z5476,Z1322,Z1322⟩,⟨Z2180,(R Z6636 u44 44),Z2180,Z2180⟩,⟨(R Z3051 u127 127),(R Z7538 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z489,Z5027,Z489,Z489⟩,⟨(R u60 Z1432 60),(R Z5812 u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2325 109),(R Z6774 u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3432,(R Z7786 u64 64),Z3432,Z3432⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R (R Z5139 u14 14) u78 78),(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R u93 Z1591 93),Z6134,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2523 49),(R Z6952 u44 44),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4175 u14 14) u78 78) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1088 93),(R Z5352 u20 20),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1968,Z6444,Z1968,Z1968⟩,⟨(R u63 Z2801 63),Z7390,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R Z294 u78 78),Z4874,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1350,(R Z5600 u103 103),Z1350,Z1350⟩,⟨Z2217,(R Z6672 u64 64),Z2217,Z2217⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7613 u44 44),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z524,(R (R Z5066 u14 14) u78 78),Z524,Z524⟩,⟨(R u29 Z1468 29),(R Z5980 u68 68),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2382,(R Z6802 u68 68),Z2382,Z2382⟩,⟨Z3501,(R (R Z7826 u44 44) u64 64),Z3501,Z3501⟩⟩,⟨⟨Z776,(R (R Z5159 u14 14) u78 78),Z776,Z776⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6210,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2556 113),(R Z7080 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4568 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1145 u88 88),(R (R (R Z5378 u20 20) u100 100) u120 120),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),Z6534,(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨Z2942,(R (R Z7452 u64 64) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z4914 u14 14) u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1383,Z5658,Z1383,Z1383⟩,⟨Z2238,Z6702,Z2238,Z2238⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z7722 u64 64),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z551,(R (R (R Z5086 u14 14) u20 20) u78 78),Z551,Z551⟩,⟨(R u93 Z1493 93),(R Z6024 u68 68),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R Z6843 u68 68),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨Z3589,Z7849,Z3589,Z3589⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5188 u14 14) u78 78) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1759 u100 100),Z6278,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2605 113),(R Z7173 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4758 u14 14) u78 78) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R (R Z1222 u20 20) u23 23) 24),(R Z5439 u120 120),(R u24 (R (R Z1222 u20 20) u23 23) 24),(R u24 (R (R Z1222 u20 20) u23 23) 24)⟩,⟨(R Z2157 u44 44),(R Z6574 u44 44),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2995 u124 124),(R (R Z7478 u64 64) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),(R (R Z4948 u20 20) u120 120),(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1407,(R Z5717 u103 103),Z1407,Z1407⟩,⟨(R u45 Z2302 45),(R (R Z6747 u64 64) u68 68),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3352,Z7754,Z3352,Z3352⟩⟩,⟨⟨Z570,(R (R (R Z5119 u14 14) u78 78) u103 103),Z570,Z570⟩,⟨(R u93 Z1530 93),(R Z6074 u44 44),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2497 49),(R Z6872 u68 68),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3645⟩,⟨⟨Z932,(R Z5218 u120 120),Z932,Z932⟩,⟨(R Z1815 u100 100),(R Z6328 u80 80),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z7260,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4148 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1036 u68 68) u88 88),(R (R Z5317 u20 20) u100 100),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u104 Z1951 104),Z6410,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2778,(R Z7305 u80 80),Z2778,Z2778⟩⟩,⟨⟨Z247,(R Z4830 u103 103),Z247,Z247⟩,⟨Z1330,(R (R Z5484 u103 103) u120 120),Z1330,Z1330⟩,⟨Z2185,(R Z6648 u44 44),Z2185,Z2185⟩,⟨(R u60 Z3067 60),(R Z7549 u44 44),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z501,Z5040,Z501,Z501⟩,⟨Z1444,(R Z5954 u68 68),Z1444,Z1444⟩,⟨(R u45 Z2330 45),(R (R Z6784 u68 68) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3463,(R Z7790 u64 64),Z3463,Z3463⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5143 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u24 Z1617 24),Z6156,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2528 49),(R Z7008 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4208,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1107 24),(R Z5357 u20 20),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1990,Z6496,Z1990,Z1990⟩,⟨Z2841,(R (R Z7416 u44 44) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R Z298 u78 78),Z4887,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1356,(R (R Z5613 u100 100) u120 120),Z1356,Z1356⟩,⟨Z2221,Z6680,Z2221,Z2221⟩,⟨Z3198,Z7688,Z3198,Z3198⟩⟩,⟨⟨Z536,(R (R Z5071 u14 14) u78 78),Z536,Z536⟩,⟨(R u29 Z1475 29),(R Z5994 u68 68),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2386 45),(R Z6813 u68 68),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3528,(R Z7830 u44 44),Z3528,Z3528⟩⟩,⟨⟨Z785,(R (R (R Z5166 u14 14) u78 78) u103 103),Z785,Z785⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6232 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2576 49),(R Z7130 u44 44),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3793⟩⟩,⟨⟨⟨Z88,(R Z4735 u20 20),Z88,Z88⟩,⟨(R u87 Z1190 87),(R (R Z5391 u20 20) u103 103),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u45 Z2084 45),Z6545,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z2959 60),(R Z7459 u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z353,(R (R Z4919 u14 14) u78 78),Z353,Z353⟩,⟨Z1389,(R Z5666 u100 100),Z1389,Z1389⟩,⟨Z2269,(R Z6710 u64 64),Z2269,Z2269⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7732 u64 64),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z557,(R (R (R Z5092 u14 14) u78 78) u100 100),Z557,Z557⟩,⟨(R u93 Z1497 93),Z6034,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R Z6849 u44 44) u68 68),(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R (R Z2461 u40 40) u44 44) u64 64)⟩,Z3614⟩,⟨⟨(R Z906 u20 20),(R Z5197 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1763,(R Z6290 u64 64),Z1763,Z1763⟩,⟨(R u113 Z2615 113),Z7183,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4763 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1255 29),Z5445,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2165,Z6582,Z2165,Z2165⟩,⟨(R u60 Z3003 60),(R (R Z7485 u64 64) u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4961,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1411,(R Z5739 u120 120),Z1411,Z1411⟩,⟨(R u109 Z2313 109),(R Z6751 u68 68),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3372,(R Z7762 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z577,(R (R (R Z5123 u14 14) u78 78) u120 120),Z577,Z577⟩,⟨(R Z1552 u78 78),Z6086,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2508 113),(R (R Z6877 u64 64) u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3674⟩,⟨⟨(R (R Z957 u20 20) u23 23),(R Z5254 u120 120),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1828,(R Z6340 u80 80),Z1828,Z1828⟩,⟨(R u113 Z2713 113),(R Z7275 u44 44),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4156 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1040 u68 68) u88 88),(R Z5322 u20 20),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z1957,(R Z6424 u44 44),Z1957,Z1957⟩,⟨(R Z2782 u120 120),(R Z7361 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z270,(R Z4839 u100 100),Z270,Z270⟩,⟨Z1337,(R Z5495 u120 120),Z1337,Z1337⟩,⟨Z2189,Z6656,Z2189,Z2189⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z7592,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z508 u78 78),(R (R (R Z5057 u14 14) u20 20) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1451,(R Z5962 u68 68),Z1451,Z1451⟩,⟨(R u45 Z2335 45),(R (R Z6790 u68 68) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3488,(R Z7818 u44 44),Z3488,Z3488⟩⟩,⟨⟨Z729,(R (R (R (R Z5149 u14 14) u78 78) u100 100) u103 103),Z729,Z729⟩,⟨Z1645,(R Z6174 u80 80),Z1645,Z1645⟩,⟨(R u49 Z2532 49),(R (R Z7021 u44 44) u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4264 u20 20),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1120,(R (R Z5365 u20 20) u103 103),Z1120,Z1120⟩,⟨(R Z1998 u40 40),Z6510,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7438 u80 80),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R Z321 u23 23),(R (R (R Z4905 u14 14) u20 20) u78 78),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1360,(R (R Z5628 u103 103) u120 120),Z1360,Z1360⟩,⟨Z2225,(R Z6686 u64 64),Z2225,Z2225⟩,⟨Z3209,(R Z7698 u44 44),Z3209,Z3209⟩⟩,⟨⟨Z542,(R (R (R Z5077 u14 14) u20 20) u78 78),Z542,Z542⟩,⟨(R u93 Z1485 93),(R Z6006 u68 68),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6829 u68 68),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3550,(R Z7836 u64 64),Z3550,Z3550⟩⟩,⟨⟨Z795,(R (R Z5172 u14 14) u78 78),Z795,Z795⟩,⟨Z1723,Z6244,Z1723,Z1723⟩,⟨(R u49 Z2587 49),(R Z7144 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4743 u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5401 u20 20),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u109 Z2121 109),Z6552,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2979,(R (R Z7470 u44 44) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z358,(R Z4933 u120 120),Z358,Z358⟩,⟨Z1393,(R Z5676 u120 120),Z1393,Z1393⟩,⟨(R Z2291 u124 124),(R Z6722 u68 68),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3320,Z7737,Z3320,Z3320⟩⟩,⟨⟨Z561,(R (R Z5096 u14 14) u78 78),Z561,Z561⟩,⟨(R u29 Z1501 29),Z6046,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u104 Z2472 104),(R (R Z6855 u64 64) u68 68),(R u104 Z2472 104),(R u104 Z2472 104)⟩,Z3620⟩,⟨⟨Z921,(R (R Z5204 u20 20) u120 120),Z921,Z921⟩,⟨Z1772,(R Z6308 u80 80),Z1772,Z1772⟩,⟨Z2628,(R (R Z7195 u44 44) u80 80),Z2628,Z2628⟩,Z3873⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4772,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u93 Z1286 93),(R Z5456 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2172,Z6590,Z2172,Z2172⟩,⟨(R u63 Z3018 63),Z7512,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4991,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1416,(R Z5754 u100 100),Z1416,Z1416⟩,⟨(R u109 Z2317 109),(R Z6758 u68 68),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3378,(R Z7776 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z5129 u14 14) u78 78),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6094,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2512 113),(R Z6886 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3683⟩,⟨⟨(R u87 Z968 87),(R Z5264 u120 120),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u109 Z1905 109),(R (R Z6346 u64 64) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,(R Z7282 u64 64),Z2731,Z2731⟩,(R (R Z4052 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4167 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1076 93),(R (R Z5342 u20 20) u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z1963 104),Z6434,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2786 u120 120),(R Z7378 u44 44),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z285,(R (R Z4860 u100 100) u103 103),Z285,Z285⟩,⟨Z1345,Z5587,Z1345,Z1345⟩,⟨(R Z2212 u44 44),Z6664,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7599,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z512,(R (R Z5062 u14 14) u78 78),Z512,Z512⟩,⟨(R Z1462 u124 124),(R (R Z5972 u68 68) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2358 109),(R Z6796 u68 68),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3495,(R (R Z7822 u44 44) u64 64),Z3495,Z3495⟩⟩,⟨⟨(R Z771 u80 80),(R (R (R (R Z5153 u14 14) u78 78) u100 100) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6194,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),Z7029,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4444,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1141,(R (R (R Z5374 u20 20) u100 100) u103 103),Z1141,Z1141⟩,⟨(R Z2002 u40 40),Z6520,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2928 113),(R Z7444 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z328,(R (R Z4910 u14 14) u78 78),Z328,Z328⟩,⟨Z1370,(R Z5653 u100 100),Z1370,Z1370⟩,⟨Z2232,Z6694,Z2232,Z2232⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7713 u44 44),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z546,(R (R (R Z5081 u14 14) u20 20) u78 78),Z546,Z546⟩,⟨(R u93 Z1489 93),(R Z6014 u68 68),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2412 109),(R Z6837 u68 68),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3574,Z7844,Z3574,Z3574⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5179 u14 14) u78 78) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1737,Z6258,Z1737,Z1737⟩,⟨(R u49 Z2591 49),(R Z7156 u44 44),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4753 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1215 24),(R (R Z5413 u20 20) u120 120),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2144,Z6562,Z2144,Z2144⟩,⟨Z2991,(R Z7474 u80 80),Z2991,Z2991⟩⟩,⟨⟨(R u24 Z365 24),(R Z4941 u20 20),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1401,(R Z5694 u120 120),Z1401,Z1401⟩,⟨(R u45 Z2297 45),(R (R Z6730 u64 64) u68 68),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3337,(R Z7749 u44 44),Z3337,Z3337⟩⟩,⟨⟨Z565,(R (R Z5115 u14 14) u78 78),Z565,Z565⟩,⟨(R u29 Z1507 29),Z6062,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2484 u80 80),(R (R Z6866 u44 44) u68 68),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3639⟩,⟨⟨Z926,(R Z5212 u100 100),Z926,Z926⟩,⟨Z1811,(R Z6316 u80 80),Z1811,Z1811⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7241 u44 44),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,Z3877⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4782,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1304,(R (R Z5465 u100 100) u103 103),Z1304,Z1304⟩,⟨Z2176,(R Z6600 u64 64),Z2176,Z2176⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7532 u44 44),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z482 u14 14),Z5003,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u60 Z1423 60),(R Z5794 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2321 109),(R (R Z6764 u68 68) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3413,(R Z7780 u44 44),Z3413,Z3413⟩⟩,⟨⟨Z607,(R (R Z5133 u14 14) u78 78),Z607,Z607⟩,⟨(R u93 Z1580 93),Z6106,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2516 113),(R (R Z6939 u44 44) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3708⟩,⟨⟨(R u87 Z979 87),(R Z5286 u103 103),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1924,Z6366,Z1924,Z1924⟩,⟨Z2748,(R Z7291 u64 64),Z2748,Z2748⟩,(R (R (R Z4126 u14 14) u20 20) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4143 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1019,(R Z5303 u120 120),Z1019,Z1019⟩,⟨(R Z1947 u40 40),Z6386,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2768,(R (R Z7300 u44 44) u80 80),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z233 65),Z4804,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1327,(R Z5477 u120 120),Z1327,Z1327⟩,⟨Z2182,(R Z6640 u44 44),Z2182,Z2182⟩,⟨(R u60 Z3054 60),(R Z7546 u44 44),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z495,(R Z5029 u103 103),Z495,Z495⟩,⟨Z1440,(R Z5848 u120 120),Z1440,Z1440⟩,⟨(R u109 Z2326 109),(R (R Z6778 u64 64) u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3433,Z7787,Z3433,Z3433⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),(R (R (R Z5140 u14 14) u78 78) u103 103),(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨(R u93 (R u87 Z1593 87) 93),Z6146,(R u93 (R u87 Z1593 87) 93),(R u93 (R u87 Z1593 87) 93)⟩,⟨(R u49 Z2524 49),(R Z6985 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4176 u14 14) u78 78) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,(R (R Z5353 u20 20) u100 100),Z1095,Z1095⟩,⟨Z1969,(R Z6446 u64 64),Z1969,Z1969⟩,⟨(R u63 Z2804 63),(R Z7406 u80 80),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4876 u103 103),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1353,Z5601,Z1353,Z1353⟩,⟨Z2218,Z6674,Z2218,Z2218⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7617 u44 44) u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z525,(R (R Z5067 u14 14) u78 78),Z525,Z525⟩,⟨(R u29 Z1469 29),(R Z5986 u68 68),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2383 45),(R Z6803 u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3503,(R Z7827 u44 44),Z3503,Z3503⟩⟩,⟨⟨Z782,(R (R Z5160 u14 14) u78 78),Z782,Z782⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6212,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2557 113),(R Z7100 u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4628 u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1147 u88 88),(R (R Z5380 u20 20) u100 100),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),Z6536,(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120)⟩,⟨Z2946,(R (R Z7454 u44 44) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4915 u14 14) u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1384,(R Z5659 u120 120),Z1384,Z1384⟩,⟨Z2239,Z6704,Z2239,Z2239⟩,⟨(R (R Z3313 u124 124) u127 127),Z7724,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z554,(R (R Z5089 u14 14) u78 78),Z554,Z554⟩,⟨(R u93 Z1494 93),(R (R Z6026 u64 64) u68 68),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z6844 u68 68),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3591,(R Z7851 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5193 u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1760 u100 100),Z6280,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2612 113),Z7177,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4760 u14 14) u78 78) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 (R (R Z1224 u20 20) u23 23) 24),Z5441,(R u24 (R (R Z1224 u20 20) u23 23) 24),(R u24 (R (R Z1224 u20 20) u23 23) 24)⟩,⟨(R Z2158 u44 44),(R Z6576 u44 44),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z2996 u124 124),(R Z7481 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z406,(R Z4950 u20 20),Z406,Z406⟩,⟨Z1408,Z5719,Z1408,Z1408⟩,⟨(R u45 Z2303 45),(R Z6748 u68 68),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3353,Z7757,Z3353,Z3353⟩⟩,⟨⟨Z571,(R (R Z5120 u14 14) u78 78),Z571,Z571⟩,⟨(R u93 Z1531 93),Z6078,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2505 49),(R (R Z6873 u64 64) u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3649⟩,⟨⟨Z933,Z5220,Z933,Z933⟩,⟨(R Z1817 u103 103),(R Z6330 u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2682 49),(R Z7264 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4150 u14 14) u78 78) u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1037 u88 88),(R Z5318 u20 20),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 Z1953 104),Z6412,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2779,(R (R Z7306 u64 64) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z263,Z4831,Z263,Z263⟩,⟨Z1333,(R Z5486 u103 103),Z1333,Z1333⟩,⟨Z2186,(R (R Z6650 u44 44) u64 64),Z2186,Z2186⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z7551 u44 44) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z505,(R Z5043 u120 120),Z505,Z505⟩,⟨Z1445,(R Z5956 u68 68),Z1445,Z1445⟩,⟨(R u45 Z2331 45),(R (R (R Z6786 u44 44) u68 68) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3465,(R Z7793 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5144 u14 14) u78 78) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u24 Z1623 24),(R Z6168 u64 64),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u49 Z2529 49),(R Z7016 u44 44),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4216 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1108 24),(R Z5358 u20 20),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1994,Z6498,Z1994,Z1994⟩,⟨(R u24 Z2844 24),(R Z7421 u80 80),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4894 u120 120),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1357,(R Z5621 u120 120),Z1357,Z1357⟩,⟨Z2222,Z6681,Z2222,Z2222⟩,⟨Z3205,(R Z7690 u44 44),Z3205,Z3205⟩⟩,⟨⟨Z538,(R (R (R Z5073 u14 14) u20 20) u78 78),Z538,Z538⟩,⟨(R u29 Z1477 29),(R Z5996 u68 68),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2393 45),(R Z6814 u68 68),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3545,(R (R Z7831 u44 44) u64 64),Z3545,Z3545⟩⟩,⟨⟨Z786,(R (R (R Z5167 u14 14) u78 78) u103 103),Z786,Z786⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6234 u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2577 49),Z7131,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4736,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1193 87),(R (R (R Z5393 u20 20) u103 103) u120 120),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 Z2110 109),Z6546,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z2962 60),(R (R Z7460 u64 64) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z354,Z4926,Z354,Z354⟩,⟨Z1390,(R Z5667 u100 100),Z1390,Z1390⟩,⟨Z2272,(R Z6712 u64 64),Z2272,Z2272⟩,⟨Z3317,(R Z7734 u44 44),Z3317,Z3317⟩⟩,⟨⟨Z558,(R (R Z5093 u14 14) u78 78),Z558,Z558⟩,⟨(R u93 Z1498 93),Z6036,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u104 Z2466 104),(R Z6851 u68 68),(R u104 Z2466 104),(R u104 Z2466 104)⟩,Z3615⟩,⟨⟨(R Z907 u20 20),(R (R Z5200 u20 20) u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1765,(R Z6292 u64 64),Z1765,Z1765⟩,⟨(R u113 Z2616 113),(R Z7187 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3863⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R (R Z4764 u14 14) u78 78) u120 120),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u29 Z1267 29),(R Z5450 u120 120),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2166,Z6584,Z2166,Z2166⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7486 u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4964,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1412,Z5741,Z1412,Z1412⟩,⟨(R u109 Z2314 109),(R Z6753 u68 68),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3373,(R Z7765 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z579,(R (R Z5125 u14 14) u78 78),Z579,Z579⟩,⟨Z1553,Z6088,Z1553,Z1553⟩,⟨(R u113 Z2509 113),(R (R Z6880 u64 64) u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3675⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R Z5258 u100 100),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1834,(R Z6341 u80 80),Z1834,Z1834⟩,⟨(R u113 Z2714 113),(R Z7276 u44 44),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4159 u14 14) u78 78) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1041 u68 68) u88 88),(R (R Z5323 u20 20) u120 120),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨Z1960,Z6426,Z1960,Z1960⟩,⟨(R Z2783 u120 120),(R Z7363 u44 44),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z273 u14 14),(R Z4841 u103 103),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1342,(R Z5499 u120 120),Z1342,Z1342⟩,⟨Z2209,Z6658,Z2209,Z2209⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7593,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z509,(R (R Z5058 u14 14) u78 78),Z509,Z509⟩,⟨Z1453,(R Z5966 u68 68),Z1453,Z1453⟩,⟨(R u45 Z2337 45),(R (R Z6791 u68 68) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3489,(R Z7819 u44 44),Z3489,Z3489⟩⟩,⟨⟨Z747,(R (R (R Z5150 u14 14) u78 78) u100 100),Z747,Z747⟩,⟨(R (R Z1653 u80 80) u88 88),Z6178,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),Z7022,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4265 u20 20),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1128,(R Z5368 u20 20),Z1128,Z1128⟩,⟨(R Z1999 u40 40),Z6512,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u49 Z2895 49),(R Z7439 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z4906 u14 14) u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1363,Z5638,Z1363,Z1363⟩,⟨Z2229,(R Z6688 u64 64),Z2229,Z2229⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7699,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z543,(R (R (R (R Z5078 u14 14) u20 20) u78 78) u100 100),Z543,Z543⟩,⟨(R u93 Z1486 93),(R Z6008 u68 68),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2397 45),(R Z6830 u68 68),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3555,(R Z7839 u64 64),Z3555,Z3555⟩⟩,⟨⟨Z796,(R (R (R Z5174 u14 14) u78 78) u120 120),Z796,Z796⟩,⟨Z1734,Z6252,Z1734,Z1734⟩,⟨(R u49 Z2588 49),(R Z7152 u44 44),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4749,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5403 u20 20),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u109 Z2122 109),Z6554,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2982,(R (R Z7471 u44 44) u80 80),Z2982,Z2982⟩⟩,⟨⟨(R u24 Z359 24),Z4935,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1394,(R Z5682 u103 103),Z1394,Z1394⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R Z6724 u44 44) u68 68),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3328,Z7739,Z3328,Z3328⟩⟩,⟨⟨Z562,(R (R Z5097 u14 14) u78 78),Z562,Z562⟩,⟨(R u29 Z1502 29),Z6050,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2473,(R (R Z6863 u44 44) u68 68),Z2473,Z2473⟩,Z3632⟩,⟨⟨Z922,(R Z5206 u20 20),Z922,Z922⟩,⟨Z1788,(R Z6310 u80 80),Z1788,Z1788⟩,⟨(R u60 Z2645 60),(R Z7197 u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3874⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4773,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1287 93),Z5458,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2173,Z6592,Z2173,Z2173⟩,⟨Z3041,Z7522,Z3041,Z3041⟩⟩,⟨⟨Z455,(R Z4992 u100 100),Z455,Z455⟩,⟨(R u60 Z1417 60),(R (R (R Z5764 u100 100) u103 103) u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2318 109),(R Z6759 u68 68),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3382,(R Z7777 u44 44),Z3382,Z3382⟩⟩,⟨⟨Z594,(R (R (R Z5130 u14 14) u78 78) u103 103),Z594,Z594⟩,⟨(R u29 Z1565 29),Z6096,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2513 113),(R Z6894 u44 44),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3684⟩,⟨⟨(R u87 Z969 87),(R Z5271 u100 100),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u109 Z1906 109),(R (R Z6348 u64 64) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,Z7285,Z2734,Z2734⟩,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4168 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1077 93),(R Z5345 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1965 104),Z6436,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2787,(R Z7381 u44 44),Z2787,Z2787⟩⟩,⟨⟨Z286,(R (R Z4864 u100 100) u120 120),Z286,Z286⟩,⟨Z1347,(R Z5588 u100 100),Z1347,Z1347⟩,⟨(R Z2213 u44 44),Z6666,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3158,Z7600,Z3158,Z3158⟩⟩,⟨⟨Z518,(R (R (R Z5063 u14 14) u78 78) u100 100),Z518,Z518⟩,⟨(R Z1463 u124 124),(R Z5974 u68 68),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2360 109),(R Z6797 u68 68),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3496,(R Z7823 u44 44),Z3496,Z3496⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z5155 u14 14) u78 78) u100 100),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6196,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),(R Z7030 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4476 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1142 u88 88),(R (R Z5375 u20 20) u100 100),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 Z2071 104),Z6524,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u113 Z2933 113),(R (R Z7446 u44 44) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u87 Z329 87),(R (R (R Z4911 u14 14) u78 78) u100 100),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1376,Z5654,Z1376,Z1376⟩,⟨Z2235,Z6696,Z2235,Z2235⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7715 u44 44),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z547,(R (R (R Z5082 u14 14) u20 20) u78 78),Z547,Z547⟩,⟨(R u93 Z1490 93),(R Z6016 u68 68),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2421 109),(R (R Z6838 u64 64) u68 68),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3575,(R Z7845 u64 64),Z3575,Z3575⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5181 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1755,Z6270,Z1755,Z1755⟩,⟨(R u113 Z2602 113),(R (R Z7157 u44 44) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4755 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1216 24),(R Z5433 u100 100),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2145,Z6564,Z2145,Z2145⟩,⟨Z2992,(R Z7475 u80 80),Z2992,Z2992⟩⟩,⟨⟨(R u24 Z367 24),(R (R Z4944 u20 20) u103 103),(R u24 Z367 24),(R u24 Z367 24)⟩,⟨Z1402,(R Z5698 u120 120),Z1402,Z1402⟩,⟨(R u45 Z2298 45),(R (R Z6733 u68 68) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3339,(R Z7750 u44 44),Z3339,Z3339⟩⟩,⟨⟨Z566,(R (R Z5116 u14 14) u78 78),Z566,Z566⟩,⟨(R u29 Z1509 29),Z6064,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2490 49),(R (R Z6867 u44 44) u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3641⟩,⟨⟨Z927,Z5213,Z927,Z927⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z6322 u44 44) u80 80),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R (R Z2677 u100 100) u120 120),Z7245,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4784 u20 20),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1307,(R Z5471 u100 100),Z1307,Z1307⟩,⟨Z2177,(R Z6630 u44 44),Z2177,Z2177⟩,⟨(R (R Z3048 u124 124) u127 127),Z7534,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z483,(R Z5004 u103 103),Z483,Z483⟩,⟨Z1425,(R Z5798 u120 120),Z1425,Z1425⟩,⟨(R u109 Z2322 109),(R Z6768 u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3417,(R (R Z7781 u44 44) u64 64),Z3417,Z3417⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R (R Z5134 u14 14) u78 78) u120 120),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u93 (R u87 Z1581 87) 93),Z6114,(R u93 (R u87 Z1581 87) 93),(R u93 (R u87 Z1581 87) 93)⟩,⟨(R u113 Z2518 113),(R Z6941 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3710⟩,⟨⟨(R u87 Z980 87),(R Z5287 u103 103),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1931,Z6368,Z1931,Z1931⟩,⟨Z2749,(R Z7292 u64 64),Z2749,Z2749⟩,(R (R (R Z4128 u14 14) u20 20) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4144 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1024,Z5305,Z1024,Z1024⟩,⟨(R Z1948 u40 40),Z6390,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2769,(R Z7301 u80 80),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z239 65),(R Z4809 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1328,Z5479,Z1328,Z1328⟩,⟨Z2183,(R Z6644 u44 44),Z2183,Z2183⟩,⟨(R u60 Z3056 60),(R Z7547 u44 44),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z499,(R Z5030 u103 103),Z499,Z499⟩,⟨Z1441,(R Z5853 u120 120),Z1441,Z1441⟩,⟨(R u109 Z2328 109),(R (R Z6782 u68 68) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3434,Z7788,Z3434,Z3434⟩⟩,⟨⟨Z618,(R (R Z5141 u14 14) u78 78),Z618,Z618⟩,⟨Z1606,Z6150,Z1606,Z1606⟩,⟨(R u49 Z2525 49),(R Z6991 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3722⟩⟩,⟨⟨⟨Z35,(R (R Z4184 u14 14) u78 78),Z35,Z35⟩,⟨(R u24 Z1096 24),(R (R Z5355 u20 20) u103 103),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1975,(R Z6448 u64 64),Z1975,Z1975⟩,⟨(R Z2810 u23 23),(R Z7409 u80 80),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z296,(R Z4878 u103 103),Z296,Z296⟩,⟨Z1354,Z5606,Z1354,Z1354⟩,⟨Z2219,Z6676,Z2219,Z2219⟩,⟨(R Z3183 u61 61),Z7625,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z531,(R (R Z5068 u14 14) u78 78),Z531,Z531⟩,⟨(R u29 Z1471 29),(R Z5990 u68 68),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2384 45),(R (R Z6805 u64 64) u68 68),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3505,(R Z7828 u44 44),Z3505,Z3505⟩⟩,⟨⟨Z783,(R (R (R Z5161 u14 14) u78 78) u120 120),Z783,Z783⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6214,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2558 113),(R Z7106 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4733 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1186 87),(R Z5388 u20 20),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u120 120),(R Z6542 u44 44),(R (R u104 (R Z2082 u100 100) 104) u120 120),(R (R u104 (R Z2082 u100 100) 104) u120 120)⟩,⟨(R u60 Z2949 60),(R Z7455 u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4916 u14 14) u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1385,Z5661,Z1385,Z1385⟩,⟨Z2240,(R Z6706 u64 64),Z2240,Z2240⟩,⟨(R (R Z3314 u120 120) u127 127),Z7725,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z555,(R (R Z5090 u14 14) u78 78),Z555,Z555⟩,⟨(R u93 Z1495 93),(R (R Z6028 u64 64) u68 68),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2459 u40 40) u64 64),(R Z6846 u68 68),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3596,(R Z7852 u64 64),Z3596,Z3596⟩⟩,⟨⟨Z883,(R Z5195 u20 20),Z883,Z883⟩,⟨(R Z1761 u100 100),Z6284,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2613 113),Z7179,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4761 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 (R (R Z1226 u20 20) u23 23) 24),Z5443,(R u24 (R (R Z1226 u20 20) u23 23) 24),(R u24 (R (R Z1226 u20 20) u23 23) 24)⟩,⟨(R Z2159 u44 44),Z6578,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2998 u124 124),(R (R Z7482 u64 64) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4955,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1409,(R Z5721 u120 120),Z1409,Z1409⟩,⟨(R u45 Z2306 45),(R (R Z6749 u68 68) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3357,(R Z7758 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z573,(R (R Z5121 u14 14) u78 78),Z573,Z573⟩,⟨(R u93 Z1533 93),Z6080,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2506 113),(R Z6875 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3651⟩,⟨⟨Z934,Z5236,Z934,Z934⟩,⟨Z1821,(R Z6334 u80 80),Z1821,Z1821⟩,⟨(R Z2705 u61 61),(R Z7273 u44 44),(R Z2705 u61 61),(R Z2705 u61 61)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4151 u14 14) u78 78) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1038 u68 68) u88 88),(R (R Z5319 u20 20) u103 103),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u104 Z1954 104),Z6414,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2780,(R Z7319 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R Z268 u14 14),Z4836,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1335,(R Z5490 u120 120),Z1335,Z1335⟩,⟨Z2187,(R (R Z6652 u44 44) u64 64),Z2187,Z2187⟩,⟨(R (R u60 Z3074 60) u64 64),Z7559,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z506 u78 78),Z5045,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1447,(R Z5958 u68 68),Z1447,Z1447⟩,⟨(R u45 Z2332 45),(R (R Z6787 u68 68) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3467,(R Z7795 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5146 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1629 u64 64),Z6170,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2530 49),(R Z7017 u44 44),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4224 u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1111 24),(R (R Z5359 u20 20) u120 120),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1995,Z6500,Z1995,Z1995⟩,⟨(R u24 Z2847 24),(R (R Z7422 u64 64) u80 80),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z300,(R Z4899 u120 120),Z300,Z300⟩,⟨Z1358,Z5623,Z1358,Z1358⟩,⟨Z2223,Z6682,Z2223,Z2223⟩,⟨Z3207,Z7691,Z3207,Z3207⟩⟩,⟨⟨Z539,(R (R (R Z5075 u14 14) u20 20) u78 78),Z539,Z539⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z6002 u44 44) u68 68),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6815 u68 68),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3546,(R (R Z7832 u44 44) u64 64),Z3546,Z3546⟩⟩,⟨⟨Z787,(R (R (R (R Z5168 u14 14) u78 78) u103 103) u120 120),Z787,Z787⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6238,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2578 49),(R Z7138 u44 44),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4739,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z5395 u20 20) u103 103),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u109 Z2115 109),Z6548,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2965,(R (R Z7468 u44 44) u80 80),Z2965,Z2965⟩⟩,⟨⟨Z355,Z4928,Z355,Z355⟩,⟨Z1391,(R (R Z5668 u100 100) u120 120),Z1391,Z1391⟩,⟨Z2275,(R (R Z6716 u68 68) u80 80),Z2275,Z2275⟩,⟨Z3318,Z7735,Z3318,Z3318⟩⟩,⟨⟨Z559,(R (R (R Z5094 u14 14) u78 78) u103 103),Z559,Z559⟩,⟨(R u93 Z1499 93),Z6038,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2467,(R Z6853 u68 68),Z2467,Z2467⟩,Z3618⟩,⟨⟨Z908,(R Z5201 u20 20),Z908,Z908⟩,⟨Z1770,(R Z6294 u80 80),Z1770,Z1770⟩,⟨(R u113 Z2617 113),(R Z7191 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3866⟩⟩,⟨⟨⟨Z156,(R (R Z4766 u14 14) u78 78),Z156,Z156⟩,⟨Z1278,Z5452,Z1278,Z1278⟩,⟨Z2170,Z6586,Z2170,Z2170⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7487 u64 64) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4979,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1413,(R Z5743 u120 120),Z1413,Z1413⟩,⟨(R u109 Z2315 109),(R Z6755 u68 68),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3375,(R Z7767 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z582,(R (R Z5127 u14 14) u78 78),Z582,Z582⟩,⟨(R u29 Z1554 29),Z6090,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2510 113),(R (R Z6882 u64 64) u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3677⟩,⟨⟨(R Z960 u20 20),(R Z5260 u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1871,(R Z6342 u80 80),Z1871,Z1871⟩,⟨(R u113 Z2719 113),(R (R Z7277 u44 44) u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R (R Z3980 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4160 u14 14) u78 78) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1042,(R Z5325 u20 20),Z1042,Z1042⟩,⟨(R u104 Z1961 104),Z6428,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R Z2784 u120 120),(R Z7369 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z276,(R Z4851 u103 103),Z276,Z276⟩,⟨Z1343,Z5501,Z1343,Z1343⟩,⟨(R Z2210 u44 44),Z6660,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7596 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z5060 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1456,(R Z5968 u68 68),Z1456,Z1456⟩,⟨(R u109 Z2356 109),(R (R (R Z6792 u64 64) u68 68) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3491,(R Z7820 u44 44),Z3491,Z3491⟩⟩,⟨⟨Z748,(R (R (R Z5151 u14 14) u78 78) u100 100),Z748,Z748⟩,⟨(R Z1654 u88 88),Z6182,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2550 113),(R Z7026 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4274 u20 20) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1139,(R (R Z5369 u20 20) u120 120),Z1139,Z1139⟩,⟨(R Z2000 u40 40),Z6514,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u113 Z2921 113),(R Z7442 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z324 u23 23),(R (R Z4908 u14 14) u78 78),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1368,Z5641,Z1368,Z1368⟩,⟨Z2230,Z6690,Z2230,Z2230⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7704 u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z544,(R (R (R Z5079 u14 14) u20 20) u78 78),Z544,Z544⟩,⟨(R u93 Z1487 93),(R Z6010 u68 68),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6832 u44 44) u68 68),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3564,(R Z7841 u64 64),Z3564,Z3564⟩⟩,⟨⟨Z797,(R (R Z5176 u14 14) u78 78),Z797,Z797⟩,⟨Z1735,Z6254,Z1735,Z1735⟩,⟨(R u49 Z2589 49),(R Z7153 u44 44),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4751 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z5404 u20 20) u120 120),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2133,Z6558,Z2133,Z2133⟩,⟨Z2989,(R (R Z7472 u44 44) u80 80),Z2989,Z2989⟩⟩,⟨⟨(R u24 Z361 24),(R Z4939 u20 20),(R u24 Z361 24),(R u24 Z361 24)⟩,⟨Z1395,(R (R Z5683 u103 103) u120 120),Z1395,Z1395⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z6725 u68 68),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3333,(R Z7740 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z563,(R (R (R Z5098 u14 14) u78 78) u120 120),Z563,Z563⟩,⟨(R u29 Z1504 29),Z6058,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u104 Z2475 104),(R (R Z6864 u44 44) u68 68),(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3633⟩,⟨⟨Z923,Z5210,Z923,Z923⟩,⟨Z1789,(R Z6312 u80 80),Z1789,Z1789⟩,⟨(R Z2651 u20 20),(R Z7200 u80 80),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3875⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4776 u103 103),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1292 93),Z5459,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2174,Z6596,Z2174,Z2174⟩,⟨Z3045,(R Z7524 u44 44),Z3045,Z3045⟩⟩,⟨⟨Z459,Z4993,Z459,Z459⟩,⟨Z1419,(R (R Z5784 u100 100) u120 120),Z1419,Z1419⟩,⟨(R u109 Z2319 109),(R Z6762 u68 68),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3384,(R Z7778 u44 44),Z3384,Z3384⟩⟩,⟨⟨Z595,(R (R Z5131 u14 14) u78 78),Z595,Z595⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z6100 u64 64),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2514 113),(R Z6931 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3686⟩,⟨⟨Z970,(R (R Z5273 u100 100) u120 120),Z970,Z970⟩,⟨(R u109 Z1917 109),Z6358,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2737,(R Z7286 u64 64),Z2737,Z2737⟩,(R (R Z4123 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4171 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 (R u87 Z1082 87) 93),(R Z5347 u20 20),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R u104 Z1966 104),Z6440,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u63 Z2792 63),(R (R Z7382 u44 44) u64 64),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z289,(R Z4866 u100 100),Z289,Z289⟩,⟨Z1348,(R Z5594 u120 120),Z1348,Z1348⟩,⟨(R Z2214 u44 44),Z6668,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7601,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z519,(R (R Z5064 u14 14) u78 78),Z519,Z519⟩,⟨(R Z1464 u124 124),(R Z5976 u68 68),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2361 109),(R (R Z6799 u44 44) u68 68),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3498,(R Z7824 u44 44),Z3498,Z3498⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z5157 u14 14) u78 78) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6198,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2554 113),(R (R Z7075 u44 44) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4492,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1143 u88 88),(R (R Z5376 u20 20) u100 100),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),Z6528,(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120)⟩,⟨(R u113 Z2934 113),(R Z7447 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z331,(R (R Z4912 u14 14) u78 78),Z331,Z331⟩,⟨Z1380,(R Z5655 u103 103),Z1380,Z1380⟩,⟨Z2236,(R Z6698 u64 64),Z2236,Z2236⟩,⟨Z3306,(R Z7716 u44 44),Z3306,Z3306⟩⟩,⟨⟨Z548,(R (R (R Z5083 u14 14) u20 20) u78 78),Z548,Z548⟩,⟨(R u93 Z1491 93),(R Z6018 u68 68),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z6839 u68 68),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3578,Z7846,Z3578,Z3578⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5183 u14 14) u78 78) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,Z6272,Z1756,Z1756⟩,⟨(R u113 Z2603 113),(R Z7162 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4756 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1217 24),Z5434,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2154,(R Z6566 u64 64),Z2154,Z2154⟩,⟨(R Z2993 u124 124),(R Z7476 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u24 Z370 24),(R Z4945 u20 20),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1404,(R (R Z5709 u100 100) u103 103),Z1404,Z1404⟩,⟨(R u45 Z2299 45),(R (R Z6741 u44 44) u68 68),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3341,(R Z7751 u44 44),Z3341,Z3341⟩⟩,⟨⟨Z567,(R (R (R Z5117 u14 14) u78 78) u100 100),Z567,Z567⟩,⟨(R u93 Z1527 93),Z6066,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2492 49),(R (R (R Z6868 u44 44) u64 64) u68 68),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3642⟩,⟨⟨Z930,Z5215,Z930,Z930⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z6324 u44 44) u80 80),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R Z2678 u100 100) u124 124),(R Z7247 u64 64),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4788 u20 20),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1309,(R Z5473 u103 103),Z1309,Z1309⟩,⟨Z2178,(R Z6632 u44 44),Z2178,Z2178⟩,⟨(R Z3049 u124 124),Z7535,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z485 u14 14),Z5005,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u60 Z1426 60),(R Z5807 u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2323 109),(R (R Z6772 u44 44) u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3422,Z7782,Z3422,Z3422⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R (R Z5136 u14 14) u78 78),(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨(R u93 Z1582 93),Z6128,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2521 113),(R Z6943 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3716⟩,⟨⟨(R u87 Z981 87),(R (R Z5288 u103 103) u120 120),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1943,(R Z6374 u44 44),Z1943,Z1943⟩,⟨Z2750,(R Z7296 u80 80),Z2750,Z2750⟩,(R (R Z4130 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4147 u14 14) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1030,(R Z5316 u20 20),Z1030,Z1030⟩,⟨(R Z1950 u40 40),(R Z6400 u64 64),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2777,(R Z7302 u80 80),Z2777,Z2777⟩⟩,⟨⟨Z244,Z4811,Z244,Z244⟩,⟨Z1329,(R Z5483 u103 103),Z1329,Z1329⟩,⟨Z2184,(R Z6645 u44 44),Z2184,Z2184⟩,⟨(R u60 Z3061 60),(R Z7548 u44 44),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z500,(R Z5034 u103 103),Z500,Z500⟩,⟨Z1442,(R Z5864 u120 120),Z1442,Z1442⟩,⟨Z2329,(R (R Z6783 u68 68) u80 80),Z2329,Z2329⟩,⟨Z3460,Z7789,Z3460,Z3460⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5142 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u24 Z1611 24),Z6154,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u49 Z2526 49),Z7004,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4204,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1102,(R Z5356 u20 20),Z1102,Z1102⟩,⟨Z1989,Z6494,Z1989,Z1989⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z7410 u64 64) u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4881 u103 103),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1355,(R Z5612 u100 100),Z1355,Z1355⟩,⟨Z2220,Z6678,Z2220,Z2220⟩,⟨Z3195,(R Z7629 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z534,(R (R (R Z5069 u14 14) u78 78) u120 120),Z534,Z534⟩,⟨(R u29 Z1473 29),(R Z5992 u68 68),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6811 u44 44) u68 68),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3506,(R (R Z7829 u44 44) u64 64),Z3506,Z3506⟩⟩,⟨⟨Z784,(R (R Z5163 u14 14) u78 78),Z784,Z784⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6228,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2575,(R Z7121 u44 44),Z2575,Z2575⟩,Z3774⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4734,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u87 Z1187 87),(R (R Z5390 u20 20) u103 103),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2083,(R Z6544 u44 44),Z2083,Z2083⟩,⟨(R u60 Z2958 60),(R Z7456 u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z348 u103 103),(R (R (R Z4917 u14 14) u78 78) u120 120),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1388,(R (R Z5664 u100 100) u103 103),Z1388,Z1388⟩,⟨Z2241,(R Z6708 u64 64),Z2241,Z2241⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z7731 u64 64),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z556,(R (R Z5091 u14 14) u78 78),Z556,Z556⟩,⟨(R u93 Z1496 93),Z6030,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R Z6847 u64 64) u68 68),(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R (R Z2460 u40 40) u44 44) u64 64)⟩,Z3613⟩,⟨⟨(R Z904 u20 20),(R Z5196 u20 20),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1762 u100 100),Z6288,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2614 113),(R Z7181 u44 44),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4762 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1254,(R Z5444 u100 100),Z1254,Z1254⟩,⟨Z2164,Z6580,Z2164,Z2164⟩,⟨Z2999,(R Z7484 u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z434 65),Z4960,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1410,Z5736,Z1410,Z1410⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6750 u68 68),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3359,Z7761,Z3359,Z3359⟩⟩,⟨⟨Z576,(R (R Z5122 u14 14) u78 78),Z576,Z576⟩,⟨(R u93 Z1535 93),Z6082,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2507 113),(R Z6876 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3672⟩,⟨⟨Z936,(R Z5248 u100 100),Z936,Z936⟩,⟨Z1822,(R Z6338 u80 80),Z1822,Z1822⟩,⟨(R u113 Z2708 113),(R Z7274 u44 44),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4152 u14 14) u78 78) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1039 u68 68),(R Z5321 u20 20),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1956,Z6416,Z1956,Z1956⟩,⟨(R Z2781 u120 120),(R Z7331 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z269 u14 14),Z4838,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1336,Z5492,Z1336,Z1336⟩,⟨Z2188,Z6654,Z2188,Z2188⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7590 u44 44),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z507 u78 78),(R Z5052 u120 120),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1450,(R Z5960 u68 68),Z1450,Z1450⟩,⟨(R u45 Z2334 45),(R (R Z6788 u68 68) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3472,(R Z7796 u64 64),Z3472,Z3472⟩⟩,⟨⟨Z724,(R (R (R Z5148 u14 14) u78 78) u100 100),Z724,Z724⟩,⟨Z1639,Z6172,Z1639,Z1639⟩,⟨(R u49 Z2531 49),(R Z7019 u44 44),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4228,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,(R Z5364 u20 20),Z1114,Z1114⟩,⟨Z1996,(R Z6508 u44 44),Z1996,Z1996⟩,⟨(R u24 Z2853 24),(R (R Z7437 u44 44) u80 80),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z309,(R (R Z4904 u14 14) u78 78),Z309,Z309⟩,⟨Z1359,(R Z5627 u103 103),Z1359,Z1359⟩,⟨Z2224,Z6684,Z2224,Z2224⟩,⟨Z3208,(R Z7696 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z541,(R (R (R Z5076 u14 14) u20 20) u78 78),Z541,Z541⟩,⟨(R u93 Z1484 93),(R (R Z6004 u44 44) u68 68),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),(R (R Z6817 u64 64) u68 68),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3547,Z7835,Z3547,Z3547⟩⟩,⟨⟨Z794,(R (R (R Z5170 u14 14) u78 78) u103 103),Z794,Z794⟩,⟨Z1712,Z6242,Z1712,Z1712⟩,⟨(R u49 Z2579 49),Z7139,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4740,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5398 u20 20),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u109 Z2116 109),Z6550,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2978,(R (R Z7469 u44 44) u80 80),Z2978,Z2978⟩⟩,⟨⟨(R u24 Z356 24),(R Z4929 u103 103),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1392,(R Z5670 u100 100),Z1392,Z1392⟩,⟨Z2281,(R Z6720 u68 68),Z2281,Z2281⟩,⟨Z3319,Z7736,Z3319,Z3319⟩⟩,⟨⟨Z560,(R (R Z5095 u14 14) u78 78),Z560,Z560⟩,⟨Z1500,(R Z6042 u80 80),Z1500,Z1500⟩,⟨(R u104 Z2469 104),(R Z6854 u68 68),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3619⟩,⟨⟨Z920,(R Z5203 u20 20),Z920,Z920⟩,⟨Z1771,(R Z6298 u80 80),Z1771,Z1771⟩,⟨Z2626,(R Z7193 u80 80),Z2626,Z2626⟩,Z3868⟩⟩,⟨⟨⟨Z159,Z4771,Z159,Z159⟩,⟨(R u93 Z1281 93),Z5455,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2171,Z6588,Z2171,Z2171⟩,⟨(R u60 Z3009 60),(R (R Z7488 u64 64) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4980,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1414,(R Z5748 u120 120),Z1414,Z1414⟩,⟨(R u109 Z2316 109),(R (R Z6757 u44 44) u68 68),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3376,(R Z7768 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z5128 u14 14) u78 78) u100 100),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u29 Z1556 29),Z6092,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2511 113),(R (R Z6883 u64 64) u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3682⟩,⟨⟨(R u87 Z967 87),Z5263,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u45 Z1873 45),(R Z6344 u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2726 113),Z7278,(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R (R Z4049 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4164 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 (R u87 Z1070 87) 93),(R Z5341 u20 20),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨(R u104 Z1962 104),Z6430,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2785,(R Z7377 u44 44),Z2785,Z2785⟩⟩,⟨⟨Z277,Z4854,Z277,Z277⟩,⟨Z1344,(R Z5504 u120 120),Z1344,Z1344⟩,⟨(R Z2211 u44 44),Z6662,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7598 u44 44),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z5061 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1461 u124 124),(R (R Z5970 u68 68) u80 80),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2357 109),(R Z6793 u68 68),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3493,(R Z7821 u44 44),Z3493,Z3493⟩⟩,⟨⟨Z750,(R (R (R Z5152 u14 14) u78 78) u100 100),Z750,Z750⟩,⟨(R Z1655 u80 80),Z6184,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2551 113),Z7028,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4424,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1140,(R (R Z5373 u20 20) u100 100),Z1140,Z1140⟩,⟨(R Z2001 u40 40),Z6518,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2927 113),(R (R Z7443 u64 64) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z325 u23 23),(R (R Z4909 u14 14) u78 78),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1369,(R Z5648 u120 120),Z1369,Z1369⟩,⟨Z2231,Z6692,Z2231,Z2231⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7712 u44 44),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z545,(R (R (R (R Z5080 u14 14) u20 20) u78 78) u103 103),Z545,Z545⟩,⟨(R u93 Z1488 93),(R Z6012 u68 68),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2409 109),(R Z6833 u68 68),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3572,(R Z7842 u64 64),Z3572,Z3572⟩⟩,⟨⟨(R Z803 u14 14),(R (R Z5178 u14 14) u78 78),(R Z803 u14 14),(R Z803 u14 14)⟩,⟨Z1736,Z6256,Z1736,Z1736⟩,⟨(R u49 Z2590 49),(R Z7155 u44 44),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4752 u14 14) u20 20) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u87 Z1200 87),(R (R Z5408 u20 20) u120 120),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2136,Z6560,Z2136,Z2136⟩,⟨Z2990,(R (R (R Z7473 u44 44) u64 64) u80 80),Z2990,Z2990⟩⟩,⟨⟨Z364,(R Z4940 u20 20),Z364,Z364⟩,⟨Z1396,Z5693,Z1396,Z1396⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z6726 u68 68),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3335,(R Z7748 u44 44),Z3335,Z3335⟩⟩,⟨⟨Z564,(R (R Z5100 u14 14) u78 78),Z564,Z564⟩,⟨(R u29 Z1505 29),Z6060,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u104 Z2478 104),(R (R Z6865 u44 44) u68 68),(R u104 Z2478 104),(R u104 Z2478 104)⟩,Z3635⟩,⟨⟨Z925,Z5211,Z925,Z925⟩,⟨Z1791,(R Z6314 u80 80),Z1791,Z1791⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R Z7201 u64 64) u80 80),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩,Z3876⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4779,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u93 Z1293 93),(R Z5460 u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2175,(R Z6598 u64 64),Z2175,Z2175⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7530 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z475,(R Z5002 u100 100),Z475,Z475⟩,⟨(R u60 Z1420 60),(R (R Z5792 u103 103) u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2320 109),(R (R Z6763 u64 64) u68 68),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3385,(R Z7779 u44 44),Z3385,Z3385⟩⟩,⟨⟨Z601,(R (R Z5132 u14 14) u78 78),Z601,Z601⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6102,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2515 113),(R Z6932 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3707⟩,⟨⟨Z972,Z5283,Z972,Z972⟩,⟨(R Z1920 u103 103),Z6362,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2743,(R Z7289 u64 64),Z2743,Z2743⟩,(R (R Z4124 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4172 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 (R u87 Z1083 87) 93),(R Z5350 u20 20),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z1967,Z6442,Z1967,Z1967⟩,⟨(R u63 Z2795 63),(R Z7387 u64 64),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z292,(R Z4872 u120 120),Z292,Z292⟩,⟨Z1349,(R Z5598 u100 100),Z1349,Z1349⟩,⟨Z2215,(R Z6670 u64 64),Z2215,Z2215⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7604 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z522,(R (R (R Z5065 u14 14) u78 78) u103 103),Z522,Z522⟩,⟨(R Z1465 u124 124),(R Z5978 u68 68),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2363 109),(R Z6801 u68 68),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3500,(R Z7825 u44 44),Z3500,Z3500⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z5158 u14 14) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6208 u44 44),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2555 113),(R Z7079 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4500 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1144 u88 88),(R (R Z5377 u20 20) u100 100),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),(R Z6532 u64 64),(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120)⟩,⟨(R u113 Z2939 113),(R Z7451 u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u87 Z332 87),(R (R (R Z4913 u14 14) u78 78) u103 103),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1382,Z5657,Z1382,Z1382⟩,⟨Z2237,(R Z6700 u64 64),Z2237,Z2237⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R Z7717 u44 44) u64 64),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z550,(R (R (R (R Z5084 u14 14) u20 20) u78 78) u120 120),Z550,Z550⟩,⟨(R u93 Z1492 93),(R Z6020 u68 68),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2435,(R (R Z6841 u44 44) u68 68),Z2435,Z2435⟩,⟨Z3579,(R Z7848 u64 64),Z3579,Z3579⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5185 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1758,Z6274,Z1758,Z1758⟩,⟨(R u113 Z2604 113),Z7165,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4757 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1221 24),Z5437,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2156,(R Z6568 u64 64),Z2156,Z2156⟩,⟨(R Z2994 u124 124),(R Z7477 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4946 u20 20),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1406,(R (R Z5713 u100 100) u120 120),Z1406,Z1406⟩,⟨(R u45 Z2301 45),(R Z6742 u68 68),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3351,(R (R Z7753 u44 44) u64 64),Z3351,Z3351⟩⟩,⟨⟨Z568,(R (R Z5118 u14 14) u78 78),Z568,Z568⟩,⟨(R u93 Z1528 93),Z6068,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2495 49),(R Z6869 u68 68),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3644⟩,⟨⟨Z931,Z5216,Z931,Z931⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6326 u80 80),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),(R Z7258 u44 44),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4789 u20 20) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1321,Z5474,Z1321,Z1321⟩,⟨Z2179,(R Z6634 u44 44),Z2179,Z2179⟩,⟨(R (R Z3050 u124 124) u127 127),Z7536,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z488,(R Z5008 u120 120),Z488,Z488⟩,⟨(R u60 Z1429 60),Z5809,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2324 109),(R Z6773 u68 68),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3427,Z7785,Z3427,Z3427⟩⟩,⟨⟨(R Z615 u68 68),(R (R (R Z5138 u14 14) u78 78) u100 100),(R Z615 u68 68),(R Z615 u68 68)⟩,⟨(R u93 (R u87 Z1590 87) 93),Z6130,(R u93 (R u87 Z1590 87) 93),(R u93 (R u87 Z1590 87) 93)⟩,⟨Z2522,(R Z6944 u80 80),Z2522,Z2522⟩,Z3718⟩,⟨⟨Z986,Z5292,Z986,Z986⟩,⟨(R Z1945 u40 40),Z6378,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2754,(R Z7297 u80 80),Z2754,Z2754⟩,(R (R Z4132 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33181 ok33181)
