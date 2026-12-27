import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s33832 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342697) (lf 57349) (lf 57349)) (node (lf 59926672416811) (lf 112163608428616) (lf 59926672416811) (lf 59926672416811)) (node (lf 112713566560397) (lf 1130531059349127182) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639725) (lf 9076861016248450646038) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1188989885655097350) (lf 711652308504789016) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 134702591025301) (lf 9297942723055982067736) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135043605) (lf 1130534360702631992) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 7305793448880598712356) (lf 16443662547) (lf 16443662547))) (node (node (lf 12147925125) (lf 107214463991860) (lf 12147925125) (lf 12147925125)) (node (lf 1581245) (lf 98967321477172) (lf 1581245) (lf 1581245)) (node (lf 2072797) (lf 1153011673687425032) (lf 2072797) (lf 2072797)) (node (lf 3195139) (lf 8707755023276515573828) (lf 3195139) (lf 3195139))) (node (node (lf 122056462221454) (lf 138548666662936) (lf 122056462221454) (lf 122056462221454)) (node (lf 98530627489893313900199942) (lf 1135006070466002996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676933) (lf 1107963581577822222) (lf 15906676933) (lf 15906676933)) (lf 3473729))) (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 1062944631225090188) (lf 16107044942) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232238784583) (lf 1130504671606538262) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584211023) (lf 135247849455648) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624270987) (lf 1135014318682636312) (lf 13624270987) (lf 13624270987)) (node (lf 2023575) (lf 1080947480969461784) (lf 2023575) (lf 2023575)) (node (lf 16577716439) (lf 1130534361642156102) (lf 16577716439) (lf 16577716439)) (node (lf 138554908754148) (lf 9002947946860493013028) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14429659287) (lf 109964249645128) (lf 14429659287) (lf 14429659287)) (node (lf 12953575599) (lf 1135019267558703180) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 9002893888271801679880) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 8560226107782356140102) (lf 3244301) (lf 3244301))) (node (node (lf 10773348927599370608674) (lf 12080971828) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 44535120437257) (lf 1135017065582329928) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908967) (lf 140747018207246) (lf 1908967) (lf 1908967)) (lf 3408201))) (node (node (node (lf 10000343173) (lf 13087604771) (lf 10000343173) (lf 10000343173)) (node (lf 62125695688749) (lf 7526983234382605828120) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750412361) (lf 138004279394336) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946281) (lf 1071965570347876384) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 43432789794823) (lf 1134993975838007326) (lf 43432789794823) (lf 43432789794823)) (node (lf 101716973658265) (lf 6641611579735509680158) (lf 101716973658265) (lf 101716973658265)) (node (lf 15034024088) (lf 1130534364192292972) (lf 15034024088) (lf 15034024088)) (node (lf 206716105818216) (lf 140749836845104) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 18143619751945) (lf 117653516173379) (lf 18143619751945) (lf 18143619751945)) (node (lf 1153027620231151800) (lf 9297969755648862617644) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 827459) (lf 9076842994153359736840) (lf 827459) (lf 827459)) (node (lf 3440927) (lf 9003056057440805912656) (lf 3440927) (lf 3440927))) (node (node (lf 1026919682631049348) (lf 11543412780) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14027399365) (lf 137997836353544) (lf 14027399365) (lf 14027399365)) (node (lf 132506789159081) (lf 7305649324896429572116) (lf 132506789159081) (lf 132506789159081)) (lf 3391829))) (node (node (node (lf 4764917767) (lf 13422362691) (lf 4764917767) (lf 4764917767)) (node (lf 31339638464533) (lf 6420241640352802766872) (lf 31339638464533) (lf 31339638464533)) (node (lf 1080987069898653896) (lf 140754334023716) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419363561) (lf 140753461166112) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3422740499) (lf 900827139401121836) (lf 3422740499) (lf 3422740499)) (node (lf 1564851) (lf 918821190637289502) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 6789068426640514777096) (lf 1728715) (lf 1728715)) (node (lf 9335178535360133824700) (lf 7674728341350577111096) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 253979) (lf 1135030259721961539) (lf 253979) (lf 253979)) (node (lf 55531042021381) (lf 918829986730311726) (lf 55531042021381) (lf 55531042021381)) (node (lf 1876069) (lf 828739301008605196) (lf 1876069) (lf 1876069)) (node (lf 3506479) (lf 9076870070726705397868) (lf 3506479) (lf 3506479))) (node (node (lf 15637749897) (lf 109963242962996) (lf 15637749897) (lf 15637749897)) (node (lf 1053954476615417994) (lf 137998104789004) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68727060930667) (lf 140747554947094) (lf 68727060930667) (lf 68727060930667)) (lf 3375457)))) (node (node (node (node (lf 548871) (lf 3162479) (lf 548871) (lf 548871)) (node (lf 59926403915789) (lf 123158724870216) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 137998641790996) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091597) (lf 1153056754604359702) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 756688309476966532) (lf 864774695835664408) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 9002857885867424759956) (lf 8855247886883911794712) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308434414017740820) (lf 891820483057057819) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9224480056519836713138) (lf 9002893903664964468772) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 17044108140551) (lf 1135006070465912884) (lf 17044108140551) (lf 17044108140551)) (node (lf 16980091061) (lf 918839888374759488) (lf 16980091061) (lf 16980091061)) (node (lf 794719) (lf 936823494652854280) (lf 794719) (lf 794719)) (node (lf 3416479) (lf 8707800059272789360708) (lf 3416479) (lf 3416479))) (node (node (lf 35736342749209) (lf 98966650126366) (lf 35736342749209) (lf 35736342749209)) (node (lf 963880284776317062) (lf 918839882737614912) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15369543845) (lf 7231862345302922264590) (lf 15369543845) (lf 15369543845)) (lf 3178821))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 16107044948) (lf 1433647) (lf 1433647)) (node (lf 61028197556295) (lf 1130533258909286422) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449927759) (lf 936849882931986464) (lf 7449927759) (lf 7449927759))) (node (node (lf 1207006482449645572) (lf 810734798842003486) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 4362543157) (lf 8855401009271242670104) (lf 4362543157) (lf 4362543157)) (node (lf 16577650839) (lf 1130531063778312272) (lf 16577650839) (lf 16577650839)) (node (lf 138554908639412) (lf 8781695104366632828964) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 10671546503) (lf 1135017070347386952) (lf 10671546503) (lf 10671546503)) (node (lf 12819226783) (lf 138549740404820) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457250336) (lf 8560181037701221892104) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211535) (lf 1153035867104346182) (lf 3211535) (lf 3211535))) (node (node (lf 99517413531813) (lf 1376334) (lf 99517413531813) (lf 99517413531813)) (node (lf 12101532526851584983048) (lf 1008918473160163404) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16577781959) (lf 9002947934765865107470) (lf 16577781959) (lf 16577781959)) (lf 3440973))) (node (node (node (lf 11074117765) (lf 10603749406) (lf 11074117765) (lf 11074117765)) (node (lf 1369155862660497452) (lf 8855148807692109463576) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 62127843418185) (lf 138005219033120) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913457) (lf 1062963868517138464) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9961593105863866925062) (lf 109962437656611) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 499763) (lf 783713202218582046) (lf 499763) (lf 499763)) (node (lf 761883) (lf 140754334613612) (lf 761883) (lf 761883)) (node (lf 2056435) (lf 936857579513495600) (lf 2056435) (lf 2056435))) (node (node (lf 10330428900450345598996) (lf 138551552344142) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 565315) (lf 9298059827641410191404) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 1153052355618258952) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244321) (lf 9003074071839315427408) (lf 3244321) (lf 3244321))) (node (node (lf 1892521) (lf 138550008840236) (lf 1892521) (lf 1892521)) (node (lf 13490495625) (lf 882780298318929928) (lf 13490495625) (lf 13490495625)) (node (lf 1049465172316979368) (lf 1153022669609173012) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3359063))) (node (node (node (lf 13355786375) (lf 639043) (lf 13355786375) (lf 13355786375)) (node (lf 93091568025198314593337364) (lf 774702704026288152) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 131956429430984) (lf 138002668585008) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507057856721) (lf 828752495148138532) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14161207443) (lf 1080971124496269356) (lf 14161207443) (lf 14161207443)) (node (lf 2056371) (lf 1080950779504345118) (lf 2056371) (lf 2056371)) (node (lf 1810525) (lf 6789077433839769534472) (lf 1810525) (lf 1810525)) (node (lf 210014103650366) (lf 8560181064089500958776) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 14765162636) (lf 11275534360) (lf 14765162636) (lf 14765162636)) (node (lf 97926681115943859833552900) (lf 95663149400110) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 1153030365653811212) (lf 7047258149) (lf 7047258149)) (node (lf 3195187) (lf 1153055660998295662) (lf 3195187) (lf 3195187))) (node (node (lf 128105521160329) (lf 117659824472116) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928820162629) (lf 1130511268005314572) (lf 59928820162629) (lf 59928820162629)) (node (lf 59930564993069) (lf 7674584207470803320854) (lf 59930564993069) (lf 59930564993069)) (lf 3514795)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119232770189) (lf 13690896460) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 1130517865612050452) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127393965) (lf 891802890870751264) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 900812294652502150) (lf 83568521404440) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1515699) (lf 9298023787849274884120) (lf 1515699) (lf 1515699)) (node (lf 65426780905495) (lf 1130533261996294212) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329415253) (lf 8560181053094384680996) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 84023517438318590189256710) (lf 107215269249088) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564735) (lf 109962437705800) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 7674674271766769500168) (lf 6376054815) (lf 6376054815)) (node (lf 3178761) (lf 1153035866970128452) (lf 3178761) (lf 3178761))) (node (node (lf 1297071879269629976) (lf 10603839518) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 1646665) (lf 1135012667535818816) (lf 1646665) (lf 1646665)) (node (lf 7986815079) (lf 8781388847497343172622) (lf 7986815079) (lf 7986815079)) (lf 3342661))) (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (node (lf 11745452175) (lf 138552827412566) (lf 11745452175) (lf 11745452175)) (node (lf 100949364644900102929465414) (lf 137999715434528) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192058031) (lf 891820483057057824) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 13758472331) (lf 918821190502998046) (lf 13758472331) (lf 13758472331)) (node (lf 12953526453) (lf 9298239960631389061144) (lf 12953526453) (lf 12953526453)) (node (lf 15101255833) (lf 1130538760359821392) (lf 15101255833) (lf 15101255833)) (node (lf 974935) (lf 9076861023945032040484) (lf 974935) (lf 974935))) (node (node (lf 7895918115861830975622) (lf 112163272949836) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11806208975238779568176) (lf 783720898397323308) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 141302345490641) (lf 8560226073697495678984) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162391) (lf 9076861042636729712710) (lf 3162391) (lf 3162391))) (node (node (lf 125906229469349) (lf 16107503728) (lf 125906229469349) (lf 125906229469349)) (node (lf 128106595147973) (lf 138546787287118) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584161895) (lf 1153052356020912142) (lf 7584161895) (lf 7584161895)) (lf 3408207))) (node (node (node (lf 13221798021) (lf 13087637548) (lf 13221798021) (lf 13221798021)) (node (lf 1482931) (lf 810740302104395800) (lf 1482931) (lf 1482931)) (node (lf 12396644407632502292552) (lf 1130504672546062372) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 62129722499121) (lf 140751447654432) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 783713206178758790) (lf 13087604814) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 516139) (lf 9297969747952281223198) (lf 516139) (lf 516139)) (node (lf 12765570287955020955674) (lf 1130538762775740532) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 1711436585662906428) (lf 1071971067906097200) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 101715094462601) (lf 131948912214083) (lf 101715094462601) (lf 101715094462601)) (node (lf 1614019) (lf 7527082325669036064814) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 9002650696090946486284) (lf 1876163) (lf 1876163)) (node (lf 3227941) (lf 1153052360450097232) (lf 3227941) (lf 3227941))) (node (node (lf 15503581319) (lf 112161863598126) (lf 15503581319) (lf 15503581319)) (node (lf 128107132035209) (lf 1130517864806744072) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 1153030366190682132) (lf 7449976939) (lf 7449976939)) (lf 3490135))) (node (node (node (lf 1237127) (lf 14362001475) (lf 1237127) (lf 1237127)) (node (lf 134702591025331) (lf 9297933715856727310360) (lf 134702591025331) (lf 134702591025331)) (node (lf 102158438002440724053245970) (lf 138005084799024) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1153054011731837160) (lf 1071946878650023972) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10182836929063844724740) (lf 900827139535339566) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4362575925) (lf 810742502201393196) (lf 4362575925) (lf 4362575925)) (node (lf 6241820749) (lf 882780298318970888) (lf 6241820749) (lf 6241820749)) (node (lf 141304224555201) (lf 9002947957855609290808) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1302559) (lf 105563317338136) (lf 1302559) (lf 1302559)) (node (lf 918844288368394372) (lf 864790089736650804) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7852564517) (lf 6051198666989325418510) (lf 7852564517) (lf 7852564517)) (lf 3309881)) (node (node (lf 11745468587) (lf 109964048269376) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947140) (lf 1130533258238197772) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722466349) (lf 1153011674626949142) (lf 62129722466349) (lf 62129722466349)) (lf 3309923)))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 1597573) (lf 1597573)) (node (lf 130304812884133) (lf 138552156323916) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132620) (lf 1130537656821645332) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007368015970476) (lf 1107975676205760544) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9597722763) (lf 1008889885857701912) (lf 9597722763) (lf 9597722763)) (node (lf 2023609) (lf 8265060162915189489688) (lf 2023609) (lf 2023609)) (node (lf 14430134471) (lf 140754334285892) (lf 14430134471) (lf 14430134471)) (node (lf 7852433461) (lf 1153030367264423972) (lf 7852433461) (lf 7852433461))) (node (node (lf 118207768879251) (lf 1135014321366990912) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228243487) (lf 1135017068535447624) (lf 4228243487) (lf 4228243487)) (node (lf 15101321431) (lf 7674728314962298044424) (lf 15101321431) (lf 15101321431)) (node (lf 3293449) (lf 9076861041537218084932) (lf 3293449) (lf 3293449))) (node (node (lf 417827) (lf 131951999451166) (lf 417827) (lf 417827)) (node (lf 57729796874311) (lf 8855355999663247949896) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798663) (lf 828740400520232974) (lf 7986798663) (lf 7986798663)) (lf 3260743))) (node (node (node (lf 2483200005) (lf 3441023) (lf 2483200005) (lf 2483200005)) (node (lf 16040583343) (lf 756691609017630744) (lf 16040583343) (lf 16040583343)) (node (lf 1712209) (lf 138001863180320) (lf 1712209) (lf 1712209)) (node (lf 131957436268718) (lf 140750642249760) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 13758734477) (lf 107212987596830) (lf 13758734477) (lf 13758734477)) (node (lf 12953526425) (lf 6420241643651337650206) (lf 12953526425) (lf 12953526425)) (node (lf 123159665246360) (lf 1130537662458789992) (lf 123159665246360) (lf 123159665246360)) (node (lf 7986913385) (lf 891813885987192880) (lf 7986913385) (lf 7986913385))) (node (node (lf 31337759301653) (lf 1080976073842098252) (lf 31337759301653) (lf 31337759301653)) (node (lf 11806208974138999439392) (lf 7379508371979579588652) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 17248821457) (lf 9076734907762302648328) (lf 17248821457) (lf 17248821457)) (node (lf 3424537) (lf 1153055658313941062) (lf 3424537) (lf 3424537))) (node (node (lf 810742502202318980) (lf 105564659515436) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 114912455614601) (lf 138005084799003) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789404841) (lf 828743699054985236) (lf 132506789404841) (lf 132506789404841)) (lf 3211601))) (node (node (node (lf 1543577607) (lf 13087703092) (lf 1543577607) (lf 1543577607)) (node (lf 1990835) (lf 92369177919512) (lf 1990835) (lf 1990835)) (node (lf 123709085556937) (lf 1130533259848810532) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488242360368) (lf 1099008059235991584) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 95668115988614) (lf 138551552704636) (lf 95668115988614) (lf 95668115988614)) (node (lf 1564861) (lf 7896071241543333707806) (lf 1564861) (lf 1564861)) (node (lf 2056413) (lf 1152999579059339272) (lf 2056413) (lf 2056413)) (node (lf 141304224719069) (lf 1108015258624950320) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10268876937) (lf 1080981565829988419) (lf 10268876937) (lf 10268876937)) (node (lf 1613893) (lf 9298023799943902789678) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 6789140486433576091660) (lf 1990891) (lf 1990891)) (node (lf 3440941) (lf 1153051262549065832) (lf 3440941) (lf 3440941))) (node (node (lf 11342749833) (lf 123156980039726) (lf 11342749833) (lf 11342749833)) (node (lf 5302231115) (lf 1130537656016338952) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 9076861015148939018260) (lf 16040943819) (lf 16040943819)) (lf 3473755))) (node (node (node (lf 1188963496369373188) (lf 16107044931) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 103916265447573) (lf 783709903683698712) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135158341) (lf 1130512370469748792) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153054011597586640) (lf 7305739405685070168100) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 12147925139) (lf 900818886352986164) (lf 12147925139) (lf 12147925139)) (node (lf 8389107765) (lf 1008901985317683246) (lf 8389107765) (lf 8389107765)) (node (lf 16980386013) (lf 1107960283042938888) (lf 16980386013) (lf 16980386013)) (node (lf 141304157438144) (lf 1153055657374416952) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 86441664369572614550798358) (lf 10201235480) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1630279) (lf 900818887158333492) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 78068547059726) (lf 16443580645) (lf 16443580645)) (lf 3350935)) (node (node (lf 15772016811) (lf 117660629778496) (lf 15772016811) (lf 15772016811)) (node (lf 114912724082885) (lf 137998239006734) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016382146554406048989228) (lf 1153030366324899862) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3211625))))) (node (node (node (node (node (lf 286725) (lf 3195245) (lf 286725) (lf 286725)) (node (lf 26941055082509) (lf 13422411848) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871693) (lf 1130534357884059662) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091621) (lf 1153051257046138902) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1188989885655097348) (lf 107213659242520) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 134702322458773) (lf 7084360455804573614104) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308438262509879364) (lf 1130537659237564472) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443662515) (lf 7674728330355460833316) (lf 16443662515) (lf 16443662515))) (node (node (lf 810731505810817156) (lf 963869282075697204) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16980123837) (lf 1008905283852566580) (lf 16980123837) (lf 16980123837)) (node (lf 1826911) (lf 828737101985349640) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 9002902928456405270596) (lf 3219847) (lf 3219847))) (node (node (lf 122058542669974) (lf 11275583518) (lf 122058542669974) (lf 122058542669974)) (node (lf 98531217785703672605851654) (lf 1008905279020630068) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676901) (lf 140747018076174) (lf 15906676901) (lf 15906676901)) (lf 3506497))) (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 1062952877763674252) (lf 16912449614) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 61028331806791) (lf 1130511268676403222) (lf 61028331806791) (lf 61028331806791)) (node (lf 7584210991) (lf 17180262432) (lf 7584210991) (lf 7584210991))) (node (node (lf 909820592747806859) (lf 774706001822973982) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1107989974287270038) (lf 1134990677303214104) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 14967038103) (lf 1130537660177088582) (lf 14967038103) (lf 14967038103)) (node (lf 1135041812513980596) (lf 9076734923155465437220) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10671546515) (lf 109964249694280) (lf 10671546515) (lf 10671546515)) (node (lf 12953575583) (lf 131952670539854) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457348688) (lf 9076680864566774104072) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3260685) (lf 8707800060372300988486) (lf 3260685) (lf 3260685))) (node (node (lf 10773348923200854310916) (lf 12886278208) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259970569) (lf 112155823816780) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 9002893891570336563214) (lf 16577847527) (lf 16577847527)) (lf 3457353))) (node (node (node (lf 11074084997) (lf 13086916643) (lf 11074084997) (lf 11074084997)) (node (lf 62126769446959) (lf 711652309242986520) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843434569) (lf 138004547862560) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946257) (lf 1107994367903711264) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 43433863667727) (lf 1135014319085289502) (lf 43433863667727) (lf 43433863667727)) (node (lf 106115288604825) (lf 7084333437505344225310) (lf 106115288604825) (lf 106115288604825)) (node (lf 778333) (lf 1130537662727225452) (lf 778333) (lf 778333)) (node (lf 206716105818168) (lf 891820483057057840) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 31338296188949) (lf 117660831105102) (lf 31338296188949) (lf 31338296188949)) (node (lf 140750441922748) (lf 7527172396562072010796) (lf 140750441922748) (lf 140750441922748)) (node (lf 827427) (lf 1153049057083326472) (lf 827427) (lf 827427)) (node (lf 3473695) (lf 9076843033735778336848) (lf 3473695) (lf 3473695))) (node (node (lf 1433769) (lf 117659287601196) (lf 1433769) (lf 1433769)) (node (lf 128107132035269) (lf 1130493675550572552) (lf 128107132035269) (lf 128107132035269)) (node (lf 1080992019110461640) (lf 7674584206371291693076) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3424597))) (node (node (node (lf 9597689991) (lf 13423370312) (lf 9597689991) (lf 9597689991)) (node (lf 64325255864357) (lf 6641602569237720039448) (lf 64325255864357) (lf 64325255864357)) (node (lf 123159329734856) (lf 138001057775664) (lf 123159329734856) (lf 123159329734856)) (node (lf 132507192074449) (lf 1108019656671526944) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10134659219) (lf 918841537910636588) (lf 10134659219) (lf 10134659219)) (node (lf 1564843) (lf 918821191039942686) (lf 1564843) (lf 1564843)) (node (lf 2056403) (lf 9002677715489687502856) (lf 2056403) (lf 2056403)) (node (lf 7986864191) (lf 8560172056890246201400) (lf 7986864191) (lf 7986864191))) (node (node (lf 12684796045) (lf 1135039055815114819) (lf 12684796045) (lf 12684796045)) (node (lf 97926681115943860034904130) (lf 918829987132964910) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315726437) (lf 936825693676109836) (lf 7315726437) (lf 7315726437)) (node (lf 3211569) (lf 9076897092324469669996) (lf 3211569) (lf 3211569))) (node (node (lf 101716168319113) (lf 112162266251316) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679437) (lf 1130493675819008012) (lf 1679437) (lf 1679437)) (node (lf 62129722712141) (lf 738672805482364950) (lf 62129722712141) (lf 62129722712141)) (lf 3408225)))) (node (node (node (node (lf 155659) (lf 3244399) (lf 155659) (lf 155659)) (node (lf 90671650296583557193433100) (lf 131954818023496) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306155323533) (lf 1130504671472320532) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091565) (lf 90163174998048) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 900803497552822404) (lf 878307490654584856) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 9002839869819446395028) (lf 7527136356769936703512) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308438262509764628) (lf 1130512371275055172) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2007157) (lf 9076680879959936892964) (lf 2007157) (lf 2007157))) (node (node (lf 47830836387863) (lf 1135014320561684532) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548461) (lf 1008911880922333248) (lf 1548461) (lf 1548461)) (node (lf 6510338079) (lf 140746615554056) (lf 6510338079) (lf 6510338079)) (node (lf 3449251) (lf 8781587035567761784900) (lf 3449251) (lf 3449251))) (node (node (lf 53328528793625) (lf 105563719991326) (lf 53328528793625) (lf 53328528793625)) (node (lf 1035937878814244998) (lf 105558754050112) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9003074085041038983332) (lf 7305649321597894688782) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3195205))) (node (node (node (lf 872488965) (lf 3441021) (lf 872488965) (lf 872488965)) (node (lf 61026184060943) (lf 16912449620) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028197556239) (lf 1130537656955863062) (lf 61028197556239) (lf 61028197556239)) (node (lf 7449731119) (lf 1098979471933243424) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887797121270128132100) (lf 878300893987373086) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3825639449) (lf 9298122867041077215256) (lf 3825639449) (lf 3825639449)) (node (lf 135804116066455) (lf 1130533262801600592) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 9003056033251550101540) (lf 2023543) (lf 2023543))) (node (node (lf 118208171532423) (lf 112155421147203) (lf 118208171532423) (lf 118208171532423)) (node (lf 1581121) (lf 7084333445201925619756) (lf 1581121) (lf 1581121)) (node (lf 1585320401323032608) (lf 8707754990291166740488) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3244303) (lf 8707908146763358076998) (lf 3244303) (lf 3244303))) (node (node (lf 95119098552453) (lf 1376340) (lf 95119098552453) (lf 95119098552453)) (node (lf 12101532530700077006856) (lf 1080976068271833164) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 2023655) (lf 9003056021156922195982) (lf 2023655) (lf 2023655)) (lf 3457357))) (node (node (node (lf 13221601413) (lf 13087522846) (lf 13221601413) (lf 13221601413)) (node (lf 1369155863667154990) (lf 9297870665461944008728) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 62128917192781) (lf 17180131355) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856716849) (lf 1071971067906097184) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9961593105864873598982) (lf 109964250382408) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 499755) (lf 9297942726354516951070) (lf 499755) (lf 499755)) (node (lf 778323) (lf 1130537662861443182) (lf 778323) (lf 778323)) (node (lf 2056427) (lf 140750776483888) (lf 2056427) (lf 2056427))) (node (node (lf 10330428900450345582600) (lf 117653516222531) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 581699) (lf 8855355984270085161004) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 1153055654153191432) (lf 1892581) (lf 1892581)) (node (lf 3277089) (lf 9076861048134287851600) (lf 3277089) (lf 3277089))) (node (node (lf 15503532167) (lf 98967723868206) (lf 15503532167) (lf 15503532167)) (node (lf 128106595131529) (lf 1130511267736879112) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110232232) (lf 9002893894868871446548) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3408215))) (node (node (node (lf 10134610055) (lf 1597518) (lf 10134610055) (lf 10134610055)) (node (lf 93091568025198314593222676) (lf 774702704428941336) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5839167571) (lf 138004279394352) (lf 5839167571) (lf 5839167571)) (node (lf 141303419347153) (lf 882795691481890852) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 945853788350218387) (lf 1135014320024813612) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 2056363) (lf 1134993975838097438) (lf 2056363) (lf 2056363)) (node (lf 6510321749) (lf 9002686722688942260232) (lf 6510321749) (lf 6510321749)) (node (lf 1720439936224313406) (lf 1153030368606601272) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 14765490324) (lf 94568200896536) (lf 14765490324) (lf 14765490324)) (node (lf 125907840344261) (lf 1135002771931119662) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 8707800028486463782924) (lf 7315693637) (lf 7315693637)) (node (lf 3391797) (lf 1153056760509939822) (lf 3391797) (lf 3391797))) (node (node (lf 1044936279962452104) (lf 123157382692916) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 44535388872717) (lf 1130512367516958732) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722662989) (lf 8560027923010472411158) (lf 62129722662989) (lf 62129722662989)) (lf 3539297)))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (node (lf 130303739125925) (lf 117661435084876) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132676) (lf 1130531059751780372) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368016167116) (lf 936838887815544864) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 900812294652502148) (lf 107212584943640) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1564857) (lf 8855337958876459368472) (lf 1564857) (lf 1564857)) (node (lf 12618104422856248672326) (lf 1130534361507938372) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 64329148440629) (lf 8781541981979301953572) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10256777027746147745798) (lf 105558753960000) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4362592303) (lf 109962437754952) (lf 4362592303) (lf 4362592303)) (node (lf 778319) (lf 8560117987306438590472) (lf 778319) (lf 778319)) (node (lf 3211529) (lf 8707908145663846449220) (lf 3211529) (lf 3211529))) (node (node (lf 1297089471455674392) (lf 10603888670) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 44535120453701) (lf 9298239982621621616704) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274567) (lf 9002749776382260445198) (lf 7047274567) (lf 7047274567)) (lf 3162439))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 16040452267) (lf 131956428636256) (lf 16040452267) (lf 16040452267)) (node (lf 100948774286038799349235726) (lf 16844718112) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131957436268774) (lf 936856480001851424) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 11610988677) (lf 918841536971112478) (lf 11610988677) (lf 11610988677)) (node (lf 12416622761) (lf 864783498035593246) (lf 12416622761) (lf 12416622761)) (node (lf 14430052505) (lf 140754334384208) (lf 14430052505) (lf 14430052505)) (node (lf 7986798679) (lf 9076870031144286797860) (lf 7986798679) (lf 7986798679))) (node (node (lf 1253401) (lf 963882476215304259) (lf 1253401) (lf 1253401)) (node (lf 11806208975238779568160) (lf 783720898799976492) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15101305041) (lf 8707800026287440527368) (lf 15101305041) (lf 15101305041)) (node (lf 3211543) (lf 1153051260267364422) (lf 3211543) (lf 3211543))) (node (node (lf 125905424130181) (lf 16912810108) (lf 125905424130181) (lf 125905424130181)) (node (lf 110514274869385) (lf 1135024762163740750) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584161865) (lf 675621310113693716) (lf 7584161865) (lf 7584161865)) (lf 3457359))) (node (node (node (lf 7231862348606289805445) (lf 11677491246) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148170899) (lf 864783497632940056) (lf 12148170899) (lf 12148170899)) (node (lf 12396716465226540220488) (lf 1130511269615927332) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129454063665) (lf 1062977062656868384) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 86871016292486) (lf 11274977347) (lf 86871016292486) (lf 86871016292486)) (node (lf 516123) (lf 7527136360068471586846) (lf 516123) (lf 516123)) (node (lf 1827037) (lf 140754334679156) (lf 1827037) (lf 1827037)) (node (lf 1711436585126035516) (lf 140751447654448) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 10268893321) (lf 131954482479188) (lf 10268893321) (lf 10268893321)) (node (lf 1630403) (lf 7527136368864564609070) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 6051207673089068548108) (lf 1925351) (lf 1925351)) (node (lf 3309861) (lf 1153055658985029712) (lf 3309861) (lf 3309861))) (node (node (lf 1892487) (lf 11677581358) (lf 1892487) (lf 1892487)) (node (lf 15638012041) (lf 1130531058946473992) (lf 15638012041) (lf 15638012041)) (node (lf 16040960235) (lf 9002947938064399990804) (lf 16040960235) (lf 16040960235)) (lf 3359067))) (node (node (node (lf 13355901063) (lf 14362894422) (lf 13355901063) (lf 13355901063)) (node (lf 99517816152213) (lf 7084333434206809341976) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309215443) (lf 138005219033136) (lf 16309215443) (lf 16309215443)) (node (lf 1085498367919587536) (lf 1098968476816900132) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 83418980840614172431630340) (lf 918829986596020270) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362575917) (lf 900814494748966956) (lf 4362575917) (lf 4362575917)) (node (lf 8389369941) (lf 891787497707929608) (lf 8389369941) (lf 8389369941)) (node (lf 141303419248833) (lf 1153035866164822072) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 18144022421519) (lf 109961363914776) (lf 18144022421519) (lf 18144022421519)) (node (lf 8412634141899923931268) (lf 864790090139303988) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 6051207674188580175886) (lf 6778560549) (lf 6778560549)) (lf 3359035)) (node (node (lf 11611234443) (lf 112163071557696) (lf 11611234443) (lf 11611234443)) (node (lf 100344237589254090412032012) (lf 1130534357749841932) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792233005) (lf 140747555078166) (lf 68726792233005) (lf 68726792233005)) (lf 3342691)))) (node (node (node (node (lf 1138823) (lf 3408249) (lf 1138823) (lf 1138823)) (node (lf 130303739076749) (lf 688206) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 140754333892628) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298226494919463764140) (lf 108856349163552) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11476770955) (lf 1080947480969109528) (lf 11476770955) (lf 11476770955)) (node (lf 16577405079) (lf 8855355973274968883224) (lf 16577405079) (lf 16577405079)) (node (lf 16577650899) (lf 1130517868967493702) (lf 16577650899) (lf 16577650899)) (node (lf 68727329169461) (lf 8560226089090658467876) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 87421443301511) (lf 918844288233209928) (lf 87421443301511) (lf 87421443301511)) (node (lf 516143) (lf 112161460961356) (lf 516143) (lf 516143)) (node (lf 15101321375) (lf 8560172030501967134728) (lf 15101321375) (lf 15101321375)) (node (lf 3326217) (lf 1153051260133146692) (lf 3326217) (lf 3326217))) (node (node (lf 1351717) (lf 138549069316126) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 9298077857433082495048) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040927463) (lf 936826793187737614) (lf 16040927463) (lf 16040927463)) (lf 3293511))) (node (node (node (lf 4630683653) (lf 3473791) (lf 4630683653) (lf 4630683653)) (node (lf 16040452239) (lf 6346391613663047041048) (lf 16040452239) (lf 16040452239)) (node (lf 44535523156041) (lf 108856349032475) (lf 44535523156041) (lf 44535523156041)) (node (lf 131957436235950) (lf 936857579513495584) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 918828891447050372) (lf 963857187447791646) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12416524441) (lf 6641602572536254922782) (lf 12416524441) (lf 12416524441)) (node (lf 15034138776) (lf 1130538761970434152) (lf 15034138776) (lf 15034138776)) (node (lf 7986913337) (lf 936849882931986480) (lf 7986913337) (lf 7986913337))) (node (node (lf 18143619768329) (lf 1135019264605519939) (lf 18143619768329) (lf 18143619768329)) (node (lf 141300197728441) (lf 7527082324569524437036) (lf 141300197728441) (lf 141300197728441)) (node (lf 1153045214564942032) (lf 1153035862943596552) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3490073) (lf 1153056757825585222) (lf 3490073) (lf 3490073))) (node (node (lf 1026919682631073957) (lf 109962706092076) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 15638012103) (lf 1130480481410842632) (lf 15638012103) (lf 15638012103)) (node (lf 132506789388489) (lf 1107966880112705556) (lf 132506789388489) (lf 132506789388489)) (lf 3244369))) (node (node (node (lf 4764803079) (lf 12885426211) (lf 4764803079) (lf 4764803079)) (node (lf 1482805) (lf 92369177968664) (lf 1482805) (lf 1482805)) (node (lf 132505178579145) (lf 1130534359360454692) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107241) (lf 1108015258624950304) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 783713206178758790) (lf 783720896249823267) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1548467) (lf 9298023791147809767454) (lf 1548467) (lf 1548467)) (node (lf 1827027) (lf 5534689829625983565832) (lf 1827027) (lf 1827027)) (node (lf 9445872513900345131228) (lf 140753326932016) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12416393365) (lf 1080981571400237142) (lf 12416393365) (lf 12416393365)) (node (lf 46734412161093) (lf 900815588220796974) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925315) (lf 7231862344203410636812) (lf 1925315) (lf 1925315)) (node (lf 3457325) (lf 1153055660595642472) (lf 3457325) (lf 3457325))) (node (node (lf 15637749925) (lf 131953073193006) (lf 15637749925) (lf 15637749925)) (node (lf 5167996939) (lf 1130538755527983112) (lf 5167996939) (lf 5167996939)) (node (lf 15772246187) (lf 82466593570838) (lf 15772246187) (lf 15772246187)) (lf 3490139))) (node (node (node (lf 9740205143286557491204) (lf 16107724912) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 134702859493557) (lf 7895990173451506008088) (lf 134702859493557) (lf 134702859493557)) (node (lf 46734814781461) (lf 1130517868027969592) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986913395) (lf 7674674287159932289060) (lf 7986913395) (lf 7986913395))) (node (node (lf 10268876933) (lf 900827139937992756) (lf 10268876933) (lf 10268876933)) (node (lf 8389107757) (lf 864790095776448564) (lf 8389107757) (lf 8389107757)) (node (lf 1843421) (lf 140746615422984) (lf 1843421) (lf 1843421)) (node (lf 141303352131776) (lf 1153056756886061112) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 86441664369572614550798350) (lf 117657945423896) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 47834058006599) (lf 9298059832039456702516) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241477) (lf 891790796242812942) (lf 15638241477) (lf 15638241477)) (lf 3375425)) (node (node (lf 1053937981860438154) (lf 123158187999296) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 130306155323595) (lf 1130493675953225742) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091627) (lf 8781587010278994346006) (lf 139104396091627) (lf 139104396091627)) (lf 3228009))))) (node (node (node (node (node (lf 548869) (lf 3244397) (lf 548869) (lf 548869)) (node (lf 59926672416805) (lf 13422461000) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510062301381) (lf 137998641659924) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057823949) (lf 1153052356557783062) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 110512261111943) (lf 783709901133471768) (lf 110512261111943) (lf 110512261111943)) (node (lf 6936804533563976614036) (lf 810731501045317656) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544200348022960848916) (lf 1130538758749208632) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577880275) (lf 8560172045895129923620) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 963877534721294388) (lf 1237015) (lf 1237015)) (node (lf 12685058221) (lf 1135006073419169844) (lf 12685058221) (lf 12685058221)) (node (lf 6510338135) (lf 882780298319101960) (lf 6510338135) (lf 6510338135)) (node (lf 3293443) (lf 1153030369411907652) (lf 3293443) (lf 3293443))) (node (node (lf 122058542669966) (lf 94568603549726) (lf 122058542669966) (lf 122058542669966)) (node (lf 98531217821732469624815622) (lf 9298167918430513791028) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 738668407435853838) (lf 16443547845) (lf 16443547845)) (lf 3522881))) (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (node (lf 8707709974640019669132) (lf 14362001492) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523106831) (lf 1130512368188047382) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856700463) (lf 882806686598234144) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1155085) (lf 878296495940796446) (lf 1155085) (lf 1155085)) (node (lf 1515577) (lf 1080947480969510936) (lf 1515577) (lf 1515577)) (node (lf 16577650887) (lf 1130538759688732742) (lf 16577650887) (lf 16577650887)) (node (lf 138554908754100) (lf 1153035864822644772) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 118208171532435) (lf 963880284506996808) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564847) (lf 138549740404814) (lf 1564847) (lf 1564847)) (node (lf 1585320401457348640) (lf 1153029265873731592) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3293453) (lf 8781587036667273412678) (lf 3293453) (lf 3293453))) (node (node (lf 10773348927598900822020) (lf 13423149128) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729796874249) (lf 1080976068271784012) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 1153030365788028942) (lf 16040911047) (lf 16040911047)) (lf 3375437))) (node (node (node (lf 13221568645) (lf 10201096216) (lf 13221568645) (lf 13221568645)) (node (lf 62126769446957) (lf 711652309645639704) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192783) (lf 138004682096672) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946225) (lf 140750776483872) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9961448981879698046982) (lf 107213927809068) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 864792845361676440) (lf 7527055295275178770462) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 761939) (lf 1108015258624950299) (lf 761939) (lf 761939)) (node (lf 206715971502136) (lf 936856480001851440) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 31337759285257) (lf 131954482479182) (lf 31337759285257) (lf 31337759285257)) (node (lf 140750441922744) (lf 900814488709169196) (lf 140750441922744) (lf 140750441922744)) (node (lf 876647) (lf 9076861008551869251592) (lf 876647) (lf 876647)) (node (lf 3490079) (lf 1153049061915164752) (lf 3490079) (lf 3490079))) (node (node (lf 15503581353) (lf 123156845821996) (lf 15503581353) (lf 15503581353)) (node (lf 114912455598217) (lf 137997836484616) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080992019110461608) (lf 8560027921910960783380) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3473749))) (node (node (node (lf 10134560903) (lf 13690830915) (lf 10134560903) (lf 10134560903)) (node (lf 64325255864341) (lf 7084324427007554584600) (lf 64325255864341) (lf 64325255864341)) (node (lf 131955422757064) (lf 138001863180336) (lf 131955422757064) (lf 131955422757064)) (node (lf 141303419363537) (lf 140753863868448) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12013707411) (lf 107213927071788) (lf 12013707411) (lf 12013707411)) (node (lf 2056383) (lf 9298077834343338311710) (lf 2056383) (lf 2056383)) (node (lf 2056395) (lf 1153002877594271752) (lf 2056395) (lf 2056395)) (node (lf 210014640652382) (lf 1153029269094957112) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14832279693) (lf 1135039060579942512) (lf 14832279693) (lf 14832279693)) (node (lf 97926681079912863791333380) (lf 8855355985369596788782) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 8707691942095406694412) (lf 7852597349) (lf 7852597349)) (node (lf 3244337) (lf 1153055660864077932) (lf 3244337) (lf 3244337))) (node (node (lf 128105521160357) (lf 12080234548) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535388921925) (lf 137998104920076) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129722712109) (lf 7231862349700968775702) (lf 62129722712109) (lf 62129722712109)) (lf 3440993)))) (node (node (node (node (lf 286731) (lf 3285391) (lf 286731) (lf 286731)) (node (lf 90673421238059478307651620) (lf 138551887888456) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306960629957) (lf 1130511268542185492) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057627309) (lf 828752495148040224) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 900812293645844612) (lf 918817891968114712) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9002857884217955877012) (lf 864774696573861912) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 1130517868833275972) (lf 1761367) (lf 1761367)) (node (lf 8389566579) (lf 1153029267752779812) (lf 8389566579) (lf 8389566579))) (node (node (lf 47830836371475) (lf 900827140743299136) (lf 47830836371475) (lf 47830836371475)) (node (lf 16980091053) (lf 1135012670488936512) (lf 16980091053) (lf 16980091053)) (node (lf 6376054863) (lf 7231952413996934955016) (lf 6376054863) (lf 6376054863)) (node (lf 3482023) (lf 9002947964452679057476) (lf 3482023) (lf 3482023))) (node (node (lf 53330676293663) (lf 109961766567966) (lf 53330676293663) (lf 53330676293663)) (node (lf 8486466154191170060422) (lf 1080969471202017344) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 7674584203072756809742) (lf 1892455) (lf 1892455)) (lf 3227973))) (node (node (node (lf 1409359877) (lf 3473789) (lf 1409359877) (lf 1409359877)) (node (lf 11142328850567662002218) (lf 123159664394326) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 61029271330887) (lf 140747554906134) (lf 61029271330887) (lf 61029271330887)) (node (lf 110620845065368920025317422) (lf 1107986671322202144) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1207006484530044932) (lf 878307491057238046) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 4362543129) (lf 8855446045267516456984) (lf 4362543129) (lf 4362543129)) (node (lf 9076798001593970114710) (lf 1130534362313244752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974963) (lf 9076843009546522525732) (lf 974963) (lf 974963))) (node (node (lf 14429708439) (lf 112163272900684) (lf 14429708439) (lf 14429708439)) (node (lf 35737953509409) (lf 7379481350381815316524) (lf 35737953509409) (lf 35737953509409)) (node (lf 15101321425) (lf 9002902895471056437256) (lf 15101321425) (lf 15101321425)) (node (lf 3260687) (lf 9003056051943247773766) (lf 3260687) (lf 3260687))) (node (node (lf 125905692598437) (lf 14362673238) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912455614661) (lf 1135019264605585484) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892551) (lf 1153049057485979662) (lf 1892551) (lf 1892551)) (lf 3490125))) (node (node (node (lf 11074183301) (lf 1597608) (lf 11074183301) (lf 11074183301)) (node (lf 1369155863667154988) (lf 774711505085366296) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 62128917192777) (lf 17181925408) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695761) (lf 1098992666072973344) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 96217938911371) (lf 112161460944931) (lf 96217938911371) (lf 96217938911371)) (node (lf 499739) (lf 810734799580200990) (lf 499739) (lf 499739)) (node (lf 778315) (lf 1130538762373087342) (lf 778315) (lf 778315)) (node (lf 2072701) (lf 1044949469739221040) (lf 2072701) (lf 2072701))) (node (node (lf 84122774184073) (lf 117660831105108) (lf 84122774184073) (lf 84122774184073)) (node (lf 614467) (lf 9298077842039919706156) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 1153056753664835592) (lf 1925349) (lf 1925349)) (node (lf 3178789) (lf 1153051260938453072) (lf 3178789) (lf 3178789))) (node (node (lf 1433735) (lf 105564793733166) (lf 1433735) (lf 1433735)) (node (lf 15638077641) (lf 891787497707888648) (lf 15638077641) (lf 15638077641)) (node (lf 1080992018976014504) (lf 1153029266679037972) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3424599))) (node (node (node (lf 1171591) (lf 688195) (lf 1171591) (lf 1171591)) (node (lf 101716973740197) (lf 7895981166252251250712) (lf 101716973740197) (lf 101716973740197)) (node (lf 7718215763) (lf 138004547862576) (lf 7718215763) (lf 7718215763)) (node (lf 141303419314385) (lf 936838887815643172) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1220629) (lf 878300895061114926) (lf 1220629) (lf 1220629)) (node (lf 1126004373065187498) (lf 963857187447930910) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510321741) (lf 1153003977105915912) (lf 6510321741) (lf 6510321741)) (node (lf 141304224686305) (lf 8707800052675719594040) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 14765490316) (lf 95667712540696) (lf 14765490316) (lf 14765490316)) (node (lf 112713432342661) (lf 1135002771931168814) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 1153035863212032012) (lf 7315693605) (lf 7315693605)) (node (lf 3424565) (lf 1153056760912593012) (lf 3424565) (lf 3424565))) (node (node (lf 1400875) (lf 131953475846196) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 1130517865075179532) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930637) (lf 8781388851895389683734) (lf 68727060930637) (lf 68727060930637)) (lf 3162467)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 130303739125901) (lf 123158993305676) (lf 130303739125901) (lf 130303739125901)) (node (lf 8117504253868195217548) (lf 1130533258775068692) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007368016167084) (lf 1044925280483049504) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1138699) (lf 963853888912908312) (lf 1138699) (lf 1138699)) (node (lf 12819308695) (lf 918817892102406168) (lf 12819308695) (lf 12819308695)) (node (lf 12617996332616565440534) (lf 1130537660042870852) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8389566549) (lf 9002902910864219226148) (lf 8389566549) (lf 8389566549))) (node (node (lf 10256777031044682629126) (lf 963877535526600768) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362592287) (lf 963880282695057480) (lf 4362592287) (lf 4362592287)) (node (lf 6375989279) (lf 1153022668803866632) (lf 6375989279) (lf 6375989279)) (node (lf 3227913) (lf 9076843027138708570180) (lf 3227913) (lf 3227913))) (node (node (lf 303139) (lf 117658348077086) (lf 303139) (lf 303139)) (node (lf 57729259987013) (lf 918844280381472840) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986864231) (lf 9076536752677232869390) (lf 7986864231) (lf 7986864231)) (lf 3211591))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 131403384971407) (lf 138553498501216) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644900102929465358) (lf 138001057775648) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080995317913796782) (lf 1044942872669356064) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 13758472325) (lf 107212987547678) (lf 13758472325) (lf 13758472325)) (node (lf 12416622745) (lf 900812295054622750) (lf 12416622745) (lf 12416622745)) (node (lf 15101141145) (lf 1130533264412213352) (lf 15101141145) (lf 15101141145)) (node (lf 16577880279) (lf 1153055656032239652) (lf 16577880279) (lf 16577880279))) (node (node (lf 18143619768341) (lf 1008918473160097859) (lf 18143619768341) (lf 18143619768341)) (node (lf 11806208975238779502624) (lf 9297942734051098345516) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 17248821469) (lf 8781587002582412951560) (lf 17248821469) (lf 17248821469)) (node (lf 3227927) (lf 9076870049835984470086) (lf 3227927) (lf 3227927))) (node (node (lf 99517413499013) (lf 95669054717996) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027399367) (lf 1135030259721961556) (lf 14027399367) (lf 14027399367)) (node (lf 13282160193960349040712) (lf 6789077440436839301140) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3490127))) (node (node (node (lf 1105927) (lf 13087653934) (lf 1105927) (lf 1105927)) (node (lf 16308936883) (lf 900812294651969560) (lf 16308936883) (lf 16308936883)) (node (lf 12396716473473078771784) (lf 1130512369127571492) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 13577312605488510992464) (lf 1108013059601661984) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 95667109314694) (lf 13087604820) (lf 95667109314694) (lf 95667109314694)) (node (lf 417835) (lf 864777995108745246) (lf 417835) (lf 417835)) (node (lf 1810643) (lf 140754334695542) (lf 1810643) (lf 1810643)) (node (lf 14020088509751603462204) (lf 1099005860212703280) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 12416393367) (lf 138546787287107) (lf 12416393367) (lf 12416393367)) (node (lf 1663171) (lf 864786791201767470) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 1153003977374351372) (lf 1990887) (lf 1990887)) (node (lf 3326245) (lf 1153056758496673872) (lf 3326245) (lf 3326245))) (node (node (lf 126455515512966) (lf 11677630510) (lf 126455515512966) (lf 126455515512966)) (node (lf 8560226109437932765320) (lf 1130533257969762312) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726091) (lf 1153035863748902932) (lf 15906726091) (lf 15906726091)) (lf 3391835))) (node (node (node (lf 1630343) (lf 15033172035) (lf 1630343) (lf 1630343)) (node (lf 134702322573477) (lf 7527055291976643887128) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430134419) (lf 17181925424) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011731837136) (lf 1107975676205858852) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10268876947) (lf 107214061289518) (lf 10268876947) (lf 10268876947)) (node (lf 8389140541) (lf 918828893258481708) (lf 8389140541) (lf 8389140541)) (node (lf 8389369933) (lf 936823494652723208) (lf 8389369933) (lf 8389369933)) (node (lf 141304157569248) (lf 1153049060304551992) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 34636696838159) (lf 112160387203096) (lf 34636696838159) (lf 34636696838159)) (node (lf 1026930679425286276) (lf 9298023803242437673012) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598678076773038304034852) (lf 1153003977508569102) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3391803)) (node (node (lf 15772000427) (lf 12885540928) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947084) (lf 1130537656284774412) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110016824881924623630630988) (lf 1153022669743390742) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3424613)))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (node (lf 846771849111306380) (lf 14362001486) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707854109071898083468) (lf 137998775877654) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007367613317292) (lf 130849266073632) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13624254603) (lf 1080947480969371672) (lf 13624254603) (lf 13624254603)) (node (lf 1466519) (lf 83568521494552) (lf 1466519) (lf 1466519)) (node (lf 14430134423) (lf 1130531063107223622) (lf 14430134423) (lf 14430134423)) (node (lf 139104664576181) (lf 8707800041680603316260) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10671562903) (lf 109956397858851) (lf 10671562903) (lf 10671562903)) (node (lf 516127) (lf 112161461010508) (lf 516127) (lf 516127)) (node (lf 14967038111) (lf 8707745983091911983112) (lf 14967038111) (lf 14967038111)) (node (lf 3178765) (lf 1153052359644790852) (lf 3178765) (lf 3178765))) (node (node (lf 55528357404677) (lf 11544100908) (lf 55528357404677) (lf 55528357404677)) (node (lf 57729259986953) (lf 1080973869248528456) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 1071934784022118414) (lf 16577798375) (lf 16577798375)) (lf 3342663))) (node (node (node (lf 4630814725) (lf 3506559) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176664260750) (lf 6420178589958019465240) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750412365) (lf 138001997414432) (lf 53331750412365) (lf 53331750412365)) (node (lf 131407344877742) (lf 1044943972181000224) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1171471) (lf 963877533244899358) (lf 1171471) (lf 1171471)) (node (lf 106115288703145) (lf 7084324430306089467934) (lf 106115288703145) (lf 106115288703145)) (node (lf 14362935448) (lf 140754334580840) (lf 14362935448) (lf 14362935448)) (node (lf 7986815033) (lf 1062950674377408560) (lf 7986815033) (lf 7986815033))) (node (node (lf 31338296188951) (lf 1135019269370642508) (lf 31338296188951) (lf 31338296188951)) (node (lf 106115624304824) (lf 810742496161595436) (lf 106115624304824) (lf 106115624304824)) (node (lf 843877) (lf 8707908112678497615880) (lf 843877) (lf 843877)) (node (lf 3359007) (lf 8707908152260916215888) (lf 3359007) (lf 3359007))) (node (node (lf 1026915284316102788) (lf 112161729380396) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 13490512009) (lf 1130481580922486792) (lf 13490512009) (lf 13490512009)) (node (lf 132506789388457) (lf 140747420729364) (lf 132506789388457) (lf 132506789388457)) (lf 3195219))) (node (node (node (lf 1543626759) (lf 12885450816) (lf 1543626759) (lf 1543626759)) (node (lf 31339638579237) (lf 1080956279747117080) (lf 31339638579237) (lf 31339638579237)) (node (lf 132506252353741) (lf 1130537657895387172) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419363565) (lf 140753326932000) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1204243) (lf 878307491996762156) (lf 1204243) (lf 1204243)) (node (lf 1548459) (lf 7527172388865490616350) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 666607513789169672) (lf 1827019) (lf 1827019)) (node (lf 9445872513900345000124) (lf 140753863868464) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12416393353) (lf 1135024762163740739) (lf 12416393353) (lf 12416393353)) (node (lf 55531042086981) (lf 8855337970971087274030) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990851) (lf 7305649320498383061004) (lf 1990851) (lf 1990851)) (node (lf 3359023) (lf 1153056760107286632) (lf 3359023) (lf 3359023))) (node (node (lf 12416524425) (lf 138550143057966) (lf 12416524425) (lf 12416524425)) (node (lf 15772262603) (lf 140754333794312) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 828744798566613014) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539291))) (node (node (node (lf 1188989884648439812) (lf 16912449603) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 101716973625493) (lf 8264925054926368129048) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327672045637) (lf 1130531062167699512) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986896979) (lf 8560118002699601379364) (lf 7986896979) (lf 7986896979))) (node (node (lf 12147957909) (lf 107214463942708) (lf 12147957909) (lf 12147957909)) (node (lf 12953559221) (lf 900818892795478068) (lf 12953559221) (lf 12953559221)) (node (lf 16980353229) (lf 7305649318299359805448) (lf 16980353229) (lf 16980353229)) (node (lf 3162371) (lf 7674737355146901635140) (lf 3162371) (lf 3162371))) (node (node (lf 86441664369572064459407374) (lf 123155503644696) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 43435608825863) (lf 918833285265195060) (lf 43435608825863) (lf 43435608825863)) (node (lf 15638241445) (lf 936826793187606542) (lf 15638241445) (lf 15638241445)) (lf 3408193)) (node (node (lf 1417261) (lf 131954281152576) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 1130512367651176462) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057873101) (lf 1153035863883120662) (lf 132507057873101) (lf 132507057873101)) (lf 3260777))))) (node (node (node (node (node (lf 90119) (lf 3309933) (lf 90119) (lf 90119)) (node (lf 59926672416781) (lf 117661166649416) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306155323589) (lf 1130493676355878932) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057823917) (lf 1153055655092715542) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 110512261243017) (lf 878300893584719896) (lf 110512261243017) (lf 110512261243017)) (node (lf 9002857885867424759972) (lf 810731501447970840) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262509879316) (lf 140754334187576) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880243) (lf 8781532974780047196196) (lf 16577880243) (lf 16577880243))) (node (node (lf 17044108140563) (lf 1008905279020490804) (lf 17044108140563) (lf 17044108140563)) (node (lf 1548469) (lf 900825489865244736) (lf 1548469) (lf 1548469)) (node (lf 6510338127) (lf 891787497708060680) (lf 6510338127) (lf 6510338127)) (node (lf 3350935) (lf 8560226106682844512324) (lf 3350935) (lf 3350935))) (node (node (lf 999903581552427150) (lf 95668115193886) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1035945575462789314) (lf 918839882334961728) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547813) (lf 6789140487533087719438) (lf 16443547813) (lf 16443547813)) (lf 3547567))) (node (node (node (lf 873778601320824964) (lf 3391869) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1062952877763625100) (lf 15033172052) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 61028331806735) (lf 1130531059885998102) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449960527) (lf 891813885987192864) (lf 7449960527) (lf 7449960527))) (node (node (lf 1206988890263601156) (lf 878297595452440606) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 35737953542169) (lf 1134990677303263256) (lf 35737953542169) (lf 35737953542169)) (node (lf 14430036119) (lf 140754334302278) (lf 14430036119) (lf 14430036119)) (node (lf 134706416615604) (lf 8707908128071660404772) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 14429642899) (lf 1080973874818842696) (lf 14429642899) (lf 14429642899)) (node (lf 1564831) (lf 131952670539860) (lf 1564831) (lf 1564831)) (node (lf 12986944728738600452128) (lf 7674737322161552801800) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162383) (lf 9002947965552190685254) (lf 3162383) (lf 3162383))) (node (node (lf 88255274414894044026257412) (lf 13691584588) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12101532530700077023300) (lf 1135019264605536332) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1958119) (lf 8781587005880947834894) (lf 1958119) (lf 1958119)) (lf 3391821))) (node (node (node (lf 10000375941) (lf 13087473688) (lf 10000375941) (lf 10000375941)) (node (lf 1369129474381430828) (lf 7895918115857467949080) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 53331750395977) (lf 138005084799008) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913489) (lf 1044949469739221024) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9961593097067773902854) (lf 107214464679988) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 516157) (lf 783713201815928862) (lf 516157) (lf 516157)) (node (lf 761931) (lf 1130538762238869612) (lf 761931) (lf 761931)) (node (lf 2072827) (lf 140750642249776) (lf 2072827) (lf 2072827))) (node (node (lf 31338296188937) (lf 138546787237955) (lf 31338296188937) (lf 31338296188937)) (node (lf 140750441906360) (lf 8855337969871575646252) (lf 140750441906360) (lf 140750441906360)) (node (lf 843811) (lf 1153051256106614792) (lf 843811) (lf 843811)) (node (lf 3522847) (lf 8781713142954398154832) (lf 3522847) (lf 3522847))) (node (node (lf 1384583) (lf 131952938975276) (lf 1384583) (lf 1384583)) (node (lf 15638012101) (lf 1130504670667014152) (lf 15638012101) (lf 15638012101)) (node (lf 8855486620552901755048) (lf 828743699055116308) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3490133))) (node (node (node (lf 1122439) (lf 13691805772) (lf 1122439) (lf 1122439)) (node (lf 64324987297813) (lf 7527046284777389129752) (lf 64324987297813) (lf 64324987297813)) (node (lf 131956429430988) (lf 138001997414448) (lf 131956429430988) (lf 131956429430988)) (node (lf 141303419347177) (lf 140753998102560) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14161191059) (lf 94563637682220) (lf 14161191059) (lf 14161191059)) (node (lf 1466539) (lf 963857187447881758) (lf 1466539) (lf 1466539)) (node (lf 1126021967398977738) (lf 675614713043927048) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 210014640521278) (lf 7674737348549831868472) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 12617678988) (lf 86871619387416) (lf 12617678988) (lf 12617678988)) (node (lf 97926681115941660810297348) (lf 9298077843139431333934) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 1153022669072302092) (lf 7047258181) (lf 7047258181)) (node (lf 3309873) (lf 1153056760375722092) (lf 3309873) (lf 3309873))) (node (node (lf 128104447385737) (lf 12080283700) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551710789) (lf 1130504670935449612) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792478797) (lf 7305649325995941199894) (lf 68726792478797) (lf 68726792478797)) (lf 3490145)))) (node (node (node (node (lf 548883) (lf 3309935) (lf 548883) (lf 548883)) (node (lf 90673421238059478307651596) (lf 13690847308) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121509793800333) (lf 1130512368053829652) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590573) (lf 882795691481792544) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7379454317793297612932) (lf 83568118751256) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 9002857885867424645268) (lf 8855301930079440338968) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426781003847) (lf 1130531062973005892) (lf 65426781003847) (lf 65426781003847)) (node (lf 7852679221) (lf 7674737337554715590692) (lf 7852679221) (lf 7852679221))) (node (node (lf 10256524826167014998022) (lf 918841539252813888) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 2072765) (lf 918844286421270600) (lf 2072765) (lf 2072765)) (node (lf 778327) (lf 7305739390291907379208) (lf 778327) (lf 778327)) (node (lf 3547567) (lf 9076734940747651481668) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293657) (lf 112160789856286) (lf 53330676293657) (lf 53330676293657)) (node (lf 1035945575395639430) (lf 1080969471202066496) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449944167) (lf 8560027918612425900046) (lf 7449944167) (lf 7449944167)) (lf 3293509))) (node (node (node (lf 2483101701) (lf 3506557) (lf 2483101701) (lf 2483101701)) (node (lf 91277957943850287122169870) (lf 131955757547606) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 61028197523471) (lf 140754333909014) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192090799) (lf 140749836845088) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11610988683) (lf 900827138461597726) (lf 11610988683) (lf 11610988683)) (node (lf 1405158271937314840) (lf 9298167903037351002136) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 15101255881) (lf 1130537660848177232) (lf 15101255881) (lf 15101255881)) (node (lf 974951) (lf 1153049058962374692) (lf 974951) (lf 974951))) (node (node (lf 14429642887) (lf 112155823800387) (lf 14429642887) (lf 14429642887)) (node (lf 96716463925156082222497824) (lf 7527055302971760164908) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 17248821471) (lf 1153030365385375752) (lf 17248821471) (lf 17248821471)) (node (lf 3195157) (lf 1153049061244076102) (lf 3195157) (lf 3195157))) (node (node (lf 99517145063557) (lf 15033761888) (lf 99517145063557) (lf 99517145063557)) (node (lf 13490512069) (lf 131948912214094) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 9076861011850404134926) (lf 1908841) (lf 1908841)) (lf 3359055))) (node (node (node (lf 13221666949) (lf 11543273516) (lf 13221666949) (lf 13221666949)) (node (lf 11289920812058490978322) (lf 783718704340123672) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 101553901350691461298487368) (lf 137999715532836) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129722695729) (lf 1107999865461932064) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 96217938911367) (lf 112163273637964) (lf 96217938911367) (lf 96217938911367)) (node (lf 516147) (lf 810734799982854174) (lf 516147) (lf 516147)) (node (lf 680011) (lf 140754334629998) (lf 680011) (lf 680011)) (node (lf 1711436585663037532) (lf 1062963868517138480) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10268893333) (lf 123151745450051) (lf 10268893333) (lf 10268893333)) (node (lf 680003) (lf 1135001672419541036) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 6051171644292049518604) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 9076870055333542608976) (lf 3195173) (lf 3195173))) (node (node (lf 1892527) (lf 109962840309806) (lf 1892527) (lf 1892527)) (node (lf 14027399305) (lf 1130512367248523272) (lf 14027399305) (lf 14027399305)) (node (lf 1925227) (lf 8707754996888236507156) (lf 1925227) (lf 1925227)) (lf 3473751))) (node (node (node (lf 13355835527) (lf 1597524) (lf 13355835527) (lf 13355835527)) (node (lf 101716973740181) (lf 8855211858086892765208) (lf 101716973740181) (lf 101716973740181)) (node (lf 5704933395) (lf 138004682096688) (lf 5704933395) (lf 5704933395)) (node (lf 9445818464107210014928) (lf 1044925280483147812) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 46732801155093) (lf 864786790262095907) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548349) (lf 1134993975838146590) (lf 1548349) (lf 1548349)) (node (lf 8389402717) (lf 828737101985218568) (lf 8389402717) (lf 8389402717)) (node (lf 141304224686273) (lf 8781587028970692018232) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 120958896734348) (lf 98966247473176) (lf 120958896734348) (lf 120958896734348)) (node (lf 1026932878649893058) (lf 9298239972726016966702) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7852564549) (lf 9076861010750892507148) (lf 7852564549) (lf 7852564549)) (lf 3277113)) (node (node (lf 3154485291) (lf 138550545711156) (lf 3154485291) (lf 3154485291)) (node (lf 59928551661581) (lf 1130531059214909452) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930605) (lf 9076536757075279380502) (lf 68727060930605) (lf 68727060930605)) (lf 3195235)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 103915460010125) (lf 131955086458956) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 1130534358286712852) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8855504637150434525356) (lf 1098968476816801824) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1006739467) (lf 963877532842246168) (lf 1006739467) (lf 1006739467)) (node (lf 1515671) (lf 7896125281440327368728) (lf 1515671) (lf 1515671)) (node (lf 12618104422856248672278) (lf 1130538759554515012) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389566517) (lf 9076689887159191650340) (lf 8389566517) (lf 8389566517))) (node (node (lf 87421443301523) (lf 1135012667535679552) (lf 87421443301523) (lf 87421443301523)) (node (lf 532543) (lf 1008916278968844360) (lf 532543) (lf 532543)) (node (lf 778271) (lf 7305793433487435923464) (lf 778271) (lf 778271)) (node (lf 3260681) (lf 1153049061109858372) (lf 3260681) (lf 3260681))) (node (node (lf 352291) (lf 123155906297886) (lf 352291) (lf 352291)) (node (lf 40136939708425) (lf 918844280784126024) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927751) (lf 1153011674090078222) (lf 7449927751) (lf 7449927751)) (lf 3227975))) (node (node (node (lf 4630618117) (lf 3408255) (lf 4630618117) (lf 4630618117)) (node (lf 12819226767) (lf 138554572243056) (lf 12819226767) (lf 12819226767)) (node (lf 100949364644899552838074382) (lf 107756703186971) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1080995317913796782) (lf 1107993268392067104) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 112711552835717) (lf 86867056287774) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953526441) (lf 92369580572702) (lf 12953526441) (lf 12953526441)) (node (lf 15034138824) (lf 1130534363923857512) (lf 15034138824) (lf 15034138824)) (node (lf 135805928259798) (lf 882806686598234160) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 13745439023113) (lf 1080976068271767619) (lf 13745439023113) (lf 13745439023113)) (node (lf 11806208975238511067168) (lf 7084360466799689891884) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 141302345474257) (lf 9002947931467330224136) (lf 141302345474257) (lf 141302345474257)) (node (lf 3277079) (lf 1153052359779008582) (lf 3277079) (lf 3277079))) (node (node (lf 125906229502117) (lf 98967589650476) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107132035271) (lf 1135039055815114836) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789404873) (lf 1153003977911222292) (lf 132506789404873) (lf 132506789404873)) (lf 3178833))) (node (node (node (lf 1006706695) (lf 12080144436) (lf 1006706695) (lf 1006706695)) (node (lf 1466515) (lf 918826693161484312) (lf 1466515) (lf 1466515)) (node (lf 12396716473473078755400) (lf 1130531060825522212) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 13577312605488510795824) (lf 140753058463776) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 95668115988618) (lf 131954482937968) (lf 95668115988618) (lf 95668115988618)) (node (lf 11584834534455200006170) (lf 864777995511398430) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810635) (lf 1152998479547695112) (lf 1810635) (lf 1810635)) (node (lf 141304224719085) (lf 140753058463792) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 101715094446217) (lf 138551552344148) (lf 101715094446217) (lf 101715094446217)) (node (lf 1728707) (lf 864786791604420654) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 1107962482066194444) (lf 1892547) (lf 1892547)) (node (lf 3391789) (lf 9076861061328427384936) (lf 3391789) (lf 3391789))) (node (node (lf 12416524453) (lf 117659421818926) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 1130534357481406472) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 8707908119275567382548) (lf 15906726059) (lf 15906726059)) (lf 3440987))) (node (node (node (lf 1122313) (lf 15033983072) (lf 1122313) (lf 1122313)) (node (lf 103916265447589) (lf 783709903281045528) (lf 103916265447589) (lf 103916265447589)) (node (lf 1089988771729391762) (lf 1130511270958104632) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1153054011731804368) (lf 7231952429390097743908) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 99516071190675) (lf 95663149309998) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094074925) (lf 900815594260594734) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 1044909887320227848) (lf 15101305037) (lf 15101305037)) (node (lf 141304157569216) (lf 9076861034940148318264) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 86441664234464075638292494) (lf 10201186328) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1026932878448541828) (lf 900818886755680308) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906709733) (lf 738668406630514702) (lf 15906709733) (lf 15906709733)) (lf 3522875)) (node (node (lf 11745452171) (lf 12885590080) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939107644646129676) (lf 1130538755796418572) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 110016824881924623630630956) (lf 1153029266813255702) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3178857)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 1062952877763674276) (lf 15033172046) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535523139655) (lf 1130493676490096662) (lf 44535523139655) (lf 44535523139655)) (node (lf 1957999) (lf 134148203610144) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 1134990677303123992) (lf 11476787339) (lf 11476787339)) (node (lf 2023615) (lf 963853888912998424) (lf 2023615) (lf 2023615)) (node (lf 14967038151) (lf 1130533262130511942) (lf 14967038151) (lf 14967038151)) (node (lf 139104664461493) (lf 8781587017975575740452) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118208171548823) (lf 109956397858883) (lf 118208171548823) (lf 118208171548823)) (node (lf 1581247) (lf 1080976072030158924) (lf 1581247) (lf 1581247)) (node (lf 123160269340830) (lf 8781532959386884407304) (lf 123160269340830) (lf 123160269340830)) (node (lf 3195149) (lf 1153055658179723332) (lf 3195149) (lf 3195149))) (node (node (lf 10773132750418740527108) (lf 11678318638) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729796874309) (lf 1135017065582280776) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 1098956382188994574) (lf 15638257863) (lf 15638257863)) (lf 3375433))) (node (node (node (lf 9463472261) (lf 3539327) (lf 9463472261) (lf 9463472261)) (node (lf 35737416622125) (lf 7084261376612771282968) (lf 35737416622125) (lf 35737416622125)) (node (lf 62127843434573) (lf 138002668584992) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974385) (lf 1062958370958917664) (lf 1974385) (lf 1974385))) (node (node (lf 43432789794827) (lf 1080950779504255006) (lf 43432789794827) (lf 43432789794827)) (node (lf 106115288703129) (lf 7527046288075924013086) (lf 106115288703129) (lf 106115288703129)) (node (lf 123159665246360) (lf 1071986461069115419) (lf 123159665246360) (lf 123159665246360)) (node (lf 7852597305) (lf 1098979471933243440) (lf 7852597305) (lf 7852597305))) (node (node (lf 31337759301641) (lf 13086916686) (lf 31337759301641) (lf 31337759301641)) (node (lf 1153027620231151800) (lf 810742496564248620) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 876645) (lf 9003056017858387312648) (lf 876645) (lf 876645)) (node (lf 3408159) (lf 8781695128555888640080) (lf 3408159) (lf 3408159))) (node (node (lf 1026919682362613892) (lf 11543363628) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 128106595147913) (lf 1130484879457419272) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108474212521) (lf 7231862348601457147924) (lf 128108474212521) (lf 128108474212521)) (lf 3375445))) (node (node (node (lf 4764852231) (lf 13087801408) (lf 4764852231) (lf 4764852231)) (node (lf 64324987412517) (lf 1134999475275661336) (lf 64324987412517) (lf 64324987412517)) (node (lf 132506252353737) (lf 1130538757407031332) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107217) (lf 1108016358136594464) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1543675923) (lf 900814488306475052) (lf 1543675923) (lf 1543675923)) (node (lf 2056381) (lf 900806792127774750) (lf 2056381) (lf 2056381)) (node (lf 2056415) (lf 666607514862911496) (lf 2056415) (lf 2056415)) (node (lf 9445872513899808129212) (lf 7305793459875714990136) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 828746454143238280) (lf 1135024766928781398) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 46734412128261) (lf 9298059828740921819182) (lf 46734412128261) (lf 46734412128261)) (node (lf 1089999768121016514) (lf 7674584201973245181964) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3457327) (lf 9003083094431732973676) (lf 3457327) (lf 3457327))) (node (node (lf 15637881001) (lf 105565196386356) (lf 15637881001) (lf 15637881001)) (node (lf 13758980235) (lf 1130484879725854732) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 1107967979624333334) (lf 1941613) (lf 1941613)) (lf 3318163))) (node (node (node (lf 9740205143286557491204) (lf 16913031292) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 134702591025317) (lf 8855220865286147522584) (lf 134702591025317) (lf 134702591025317)) (node (lf 51132995510293) (lf 1130533261190987832) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577896691) (lf 8707691955289546227748) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516071190661) (lf 98961684193332) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953559213) (lf 918833291304992820) (lf 12953559213) (lf 12953559213)) (node (lf 1810637) (lf 7674584199774221926408) (lf 1810637) (lf 1810637)) (node (lf 3187075) (lf 8560181070686570725444) (lf 3187075) (lf 3187075))) (node (node (lf 104464276177038) (lf 131951596797976) (lf 104464276177038) (lf 104464276177038)) (node (lf 98531217821735768226848834) (lf 918833285667848244) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16443613413) (lf 1071934784021987342) (lf 16443613413) (lf 16443613413)) (lf 3440961)) (node (node (lf 26941055131685) (lf 138551351017536) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871749) (lf 1130517865209397262) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873069) (lf 1153049058022850582) (lf 132507057873069) (lf 132507057873069)) (lf 3309929))))))
set_option maxRecDepth 524288 in
private def p33832 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18da87ac32d1c2543ce01480311d060d442bd90f1878e0dd2877c1471c2543b674f86611d4918ee009801f0c7543ae1408102a1d3137420950e780620d92251c4a3093a139a872d0570fed438e30a90e18ab21a8286fc075200d1e661a48061072a124486c8799022543762c29062a1b70d4431d50c58276384a3ccd0c50f3143662cc84910709435e3ff807f21ab1f7c38c50d382a64346032808ea19f16a4034838ca19b00fc85150cb8af21722823c195208d1cae40b872aa193129c1c650c7802604c21c3c353070d43164068736a18707a41e98090851f01bc1c5428b851e0b6c14550c1894a0e1a85fd0bf16ea0bec59b50bf85ea0bc41798b40a17b00fc044801b01751aa602481b88d4b1aa42a786a48c3b00840588fa08c3318742a68618a17713e422f86ed0a7542e6416875b902a1d6a85bc6970d322e4285ac16901c63e82859c589038142c60758026a15f0b64856c51b030942ae07181308c6b152c2a68634a15318ac21a87a710521ec284ec77910011d5e84e87568347065401a82090345429e0718102a14b026406a50a3813202ea850c6c70df1427e7678ed10c823b3284ec829106d426e19090028eef20fc16b87870eed42661a8858506ed425e2a58634a12b0d442c48376a127026406941f383e6009a83ec05b20f94246190833ca11f0d2c1c1508d86a20dcc00a83e0a117094417650898b4e157a074c0e9093a11da843c1dd0b4e019c0ea50498b4e4122842d08513de1a544f350858d2e1a64515508380fa1d3e3a7908190461c4a3b2c8170ec941fe82b87b6a0fb0d2c1c1807d20f71e4c4108710906720cc41a87bea0f31ae46235077803a00840695075995e41ce35c8cb0a0e30e941cc8bcea0df1094501506d9906098460c506b8d2a3062834c6951601419e241906590561f0e40f87c2a0c70d441e4804506e9412632e86328d0b157c364868509cd09c62bf865d0dae184c138841120921852830c3c70b85417e2cd85c4904f0c4c1984709904e1c243f18524903b20ac361870b8e16207282ec4ef0d9d416e1a4836486ff0d2c1bf50598e9a415e4108792a0ab001c0555053832a068a828c969209f0ab44d14db5828204ec0a38db49f23166c2e142718cba15fc36b86150c261b5c32e86f50a6a14bc37b82ff0afe413c20a84e501b23f447c88fc503e209c2827c57f08061a0435042718d4609c4176504d8692159c1cf8364a0971c843a850498dee0bfc06c8fd11f223f140f886a304fe0872823c2610ad200e40d2504587b213b41f94f9f864e3e7a81ed03d0a49410e0b08319018605ea812c3132049410635886e4a07f0bec2f986d2a07b0cd481dc7e70fd21e0a36fc4eb0a450d1e27e86de868b010c2c3827f03c606fa049c34705b20d12048c09300260242381c04f06e11c0600887030e0140e62ec83e0a06f02741fe80baa06b149c819c6e920633e143f04739903e1ce2817c57b06dd40b62be81db0b8d40ae2b481a2a02b0d4c80a5029894a0e32813c25905d9409617a8334a047013c081476f901a1dba1c4c353071140861d890168e5f208c39748099042202280fc58900a20dca80ec7df0f1d406e411874e8713129c1da8388a0330edc80bc59f2015405625383b50719404e07282eca023038c3aac04d0506040a383c7070ea9403e1a98388a0170d4c1c5500786a6402a39ed0070e793e7630f823c8e871c343a147b39f3a1eca806c5d30c65402e2d6838aa01313ec7b85007906a1f82802c5590d45400e0f8823ca0030d4c1c74fff86a616b41c74ffd86020d0a390c8170e413fee18183428f5f20d43d74805902e20127fcc67f0d413fde27c83091feb1b1c36f4ff390461e2a7f8c805102e1e323e4c8350f911c3638687b29fdf20a43ab4fed9f1a1f8a7f5c7c9106a20923e8c7e90fa13fa638587cc9fcf13fc7f2c30102d93f8e3c787df0ea53f8617f8fbc9ee713fc7b94fdd8a023f727dac1f11f693f7e3c588230ff13f76187816c9fb71a5c17c86d09fb30c0419e4fd78ba618527eacf850dcd3f4e152833c8caf204432b46818d921a0427345cd8b3a170a2e5c5cb0a9617327e8c5550ab218ca7e7c54b0a9a18ca7e6c5131f253f2e32c8811906620d440848138e1a204a7e4cf8510493f1e28986210dc93f1617f833c9f870b0c19e4fc1857e3dfa7dfc0b502d93dd67ba83329f7b07c41114f759eea1ba27bcc6211ef13eee363830d0c221b827dccfa706653ede7d383309f6b06a4182821c9f67033c0c2476b90521daa7d8c35506ae139a7d7c46b090d3eb623584969f5717bc1074fa984a207c418282ec9f4f3e343be4fa5860e03f40b54fa39406030c4c64fa182da05a418381029f3f04740c147ed8af2170a31dc58506e918e67ba833681b318e42a9863a81af035c00d80d88f0b20fc198870f8e1e1e1237fc6ff0fda15227cec81510753e6e3748f99845e20ec3afc8150ebd3e5e3118f958a2e1ba27c9c6210dd13e4619086f68ebb20d43ae4f8f81c6009a7c6c829104d3e2e3bd8f89906a1cf27c3c83d0e8b1fa43a24f85906a20ca7c1c4c708693e0615e8f7f85fa0cf27bec305043d3dee2a487f710421fb27bcc3170a261ba47bbc3351eeb20cc41a877a9ee702e47b8c30b02d90ce622285070a4d0cde19c82c7066d3dbe0b0850b062a05e2295c3dd082514a629584c30a51) (ReplayFast.packedGroup 6 0x451a8a4c6bd1d451dc6041863f0c9e19243b88e9ca28f020c35f86bd1d423a8c8a2c67f228716ac35b50c9810616bc0f590c922830a5c6f450c999fe4314864513f806243ce3ff87198fbe1c6403e50c999fe016404190f3072243241a980750b5a0ebc74183490ace00c403f87130e36208c3bc878b10020d941f18e9f1d4612941c74e9f81060ebc7418567072216442da86b90c7e193c3248ea51d423a7474f857f0ba61b5c30950c9a1e60e4467f8059010616bc0f58e8f0696432284ec71b213a16d2879ccff010616bc87981eaa27b427438d513b81060e7487a51158c9e16d2879d0f121be3a3a549ca9309821bb435250f180b2020c1a5839d21930a6475190f521b12cf60ab8b3c8ecf1c6412487df0ecd3a6e2cf8d5f8722402a255c073219102b61a9807309560e32041ce9b015a167c1a980830722357a876c59f07170d4c034838a9abf01d41c540ad815a357c0338cfe9abf02b40418e8f072e3a0c74d83910af6200e00f801306e90df64118802815b3a3c1be80ac8e4f2084393480b902e202a1bec34b01060e4474d8e6d21e207a40ae9029011e370c022803f1d06357c2d0837c8f1f081c2b583ef22110df604183911d36172c31f85c90ac215dc74e820707de0df43c787df100e17e42e890eca1e33a6c2d08cff1d36020c1c883971d0615ec0ef85c8815b02b4747502982b22cf6020808e8e6315ec878437d8af63a0c2b0902900760da2005c00b021d02b673d808307223a6c2d080ad00b6018402f837d19fe37a46c681e121a617240ea90cb008200fc736857704623a846e1828b1abe3a741108265040e2cf2056ce7b1d3639b40568de90e623a6c2d08e7b01060e448798cff03c217240ea90cb064a3a8488a808f0082370c145902904ca04e454351159d4237a46c68e7b02b2384c0bf8dc3051605cc8148265159d43ce6c68e9b1cf6020c1c8839721e604fc741807906a215ec38988230e3e0dd4817804b07c6357c04b80a88e6339b474d8e7b0e6202b61508ea3015a15e488a40ad9d36168473d8083072217240f08cff072e3a0c056814521e2370a056c3511d36020c1c885a10b92078467f90f30b860dd4817804b07c6357c03c871310461c7c75286671d3a081c0564773906a1dcc16b5133822601e439b880d0e2d1cc67368e9b0b4239ec04183910e6207842e481d5219615dc1188ea11d3a44ec020803f226544ee0418391011944ce6af82211b860a2c103902904ca2cfa398cde91d3639ec0418cff072e43cc09f8e830af601e438888210e6243c46f48dc301be39ec67f813f01060e44089848d02be12f2041c08300ea020c0339132a273418c74151339d3644cc04145f78ba217da89bc17101ad40a62bd857920523a0a899ccff00e237a4862913321e601c46f48e8f00aa0d2c03d871b0ef21e7486c913585323a8a899c06719fe01c473d8de9027e43cc02a806d1b1a384c0b9807b0e2a205c3a48191065a39b2898c5770ba6196c30b512f8b2e10bc847512d9bd2363470981731cda0cb44c189a322570c8c0bf51299b8639ec750828b224f0994892c4811601448e0b9832d032144860ac911f8082022a1dfc3530b3e0efc1c5510d9b8604d470940839d36020c8868cfea23b14741918184a2370d441ba51198192445e3958796a22b1aec750511393e244461808166a21f00fc046510d83c20f4c4d2510b8b4207841e59102a1f32084398427986a2012c87c426f84f209bc17651098ba217e2883c0df022543262cf83530776432287cc41106e5103e207840109cd40a62408ea08a830d4c2ce83bb2051020e74d8541010543d683d80808a8317942a050818d060bb22a0c5a11d1e441c84085610a8243e23b8d00d1d3d15067368ea300b61504879807d0e361de43ce90d91bd21c643ef877121020a5c73d90ef0ade3a8475286d70d4a43d412d82aea20f42042b091071d4215bc87cce8321f24182883c56121fa3a92840ce9d0ad63a0c1a891070b3e4202883ce8f1d3a15ac74185610a8214f402d835121e60f1c878807d06ea40bc38d804b0ef21e741c2848d096e13dc0b447ef90461fbc2a451058b3e0ec4881c57b0b91440614086a68b9f050470940839d3617942e74081810200040414843869200c41b345cf9d36210c2e750f186a243c2421ce8f108639ec2bb85a103be43e42e2484380b643cc03e87190fbe1dc438988230f161684879834b0aee43e48308e8306ca0f8c4218ea30d763a8475286d721ff43843094843a1f20d2c87985770b42418474183671cda0a846f4813f1d4a43f47508699108543f633f86d70d4143e63338ea48b9f3a6c2f285cea1ef07e4176508187620e2a347d0810f1517962cf835307760e2a2e7ce9d1d363a3c1a5805b21e601f438d87790f3a173c73d8299052e3a8c86c8de88b9f3a6c2d085cf0b2e3a7c752866101b2070c7e785c48b9f016c74d90f300fa1c6c3bc879d069643dc6f490d9027e1c643ef87670ee21c4c411878b0fde0e142468ea31d3616841a585cf03aa08a473690fb1d4243d4157824b048e179434745cf9d463a6c2d0834b038639b475285cf21f23a8487dc67f0d6d43e63478843a1ea0aba347c69904ca1a3c1b38dc30a923a0c421857b21e3013c87850f780b643cc03e871b0ef21e741a582a11d46166435883848b9f173c2e88e9f0cc2)) (q (ReplayFast.packedGroup 6 0x99456643df87be028a897cc5509cd44a66f583991bcd44566f581731c29444e35f8e94a21b0fac82d50fda0b614f484750ef9b160e4c6c450eb9fbe430a815d02b1d220e7c74050e3a186159c01d87f91fe6200286cc1530979433e2c9908ea187159c2da50619cfa0e6473c50459b1e0e646c550439b1e0e7c6c450418b26194c8479039a0fe115281ac6530c963aa2817c0651f2140b61f5904ca0570e641c98e84a03f16041b94fbf8ca619447534fb39c2a0e647084fab8cc2172a7c8c153011520d67e78f9090533f4423d48238de6024a410c4fb02d1207e21284231b21205e2d381d4902b167c1c6480d80c6402a3fac56322291fce028909484e3174c13847f185f63eaa1bac35106e91fa60ad90ea8f1f19143c747e7869643623efc19520551f7628790408fb710f482247d98af641820bdc16102f51f5e27f8fbe834306540d041a7832a069a0cfc195033d06960ca81a486c70d241b1436986920da20bec16102f905e60b0817882ef05840bb438586960e123c3c3291f650e061a583808e8f1e1c3a347698fd21da23e3c7e90fcd1ed63f487c68f5b1fa43da47798fd21eb239dc7e90e751c6e3bc871a8e0b1f7c382479b8fbe1e6a392c7df0e491eae40a87aa8f4720543d14575903e15d23b6c81f0ed91bf641486fc85af20a416b47a790521e9a3bac8350ee91d2e406874a8f77205c3dd4749902e1d22238c82308e1093e411824e8e3f208c38f4011904200422bac7f50ae915263f985488fab1fc42a444d18fba13423e9c7d709a11ef63ec84d08eeb1f4c26847698fb6134237ec7d509a111c63de847085af1dd416b424f8ed2093a008c6fd00211c163828010a02b1b5c2bf90e29f8b156430a4fbb884a423a7d4c05f225d3dbe0ae90c2851f0d4c14741a38ada068a074c35701d13a961aa9038868f1b1c1a34ea38a2a410a381c3510e053a861908fc4871301cc1c44e9d86a240ba747c07320293a0e2d0902c8d131b2434443e186aa0f8273dc18d1edd0dc61a8837086ef0d441bb45dd8d96177236ec6c70db91b6e36386da871b0d4c1c6447786ae11da370c6c70dc10dce1a8837286df0d441b740ad8b5202b2736c351203d37a627e8fba86eb10241b9429f84760362041c29f0105089e08b80268443088416e82268107020c1ba80671bd201847368e8e81070dd403380831cdb16b41de900a8f330ecc8054793877a1cde034847f8b4a402a0e4c3bd06a6129486740838106072414b8e7a83934544041c1c91bd2443473683751d1e020c3c9837500820724099806708fe39ec0ee808888ff020c74785930f32439423f80830d7e1af488a8ea10e6e3a8a3ccce8f22961e6473d42798b0209e2709c3251f51370e84382330472173a6c6c1fd014d28e612d81028f330a647518e8f069643648a041c99d1e0dd404181c90f270e5474190dd1d421afc35c91351cf50e3e0b98a3883930dd40e4815900823a3c0418067053e37a41c78e7b03ba0a648148ea307921ae47418ea10502040c06e8798871f11fc0418e8f0b261afc35e8ea11d463a948a5879b0fbe1ffc1c78e9d222a39b214fc083052e0a7a3c5c4ff07be10622e7c29105d911fe1ba80830ac2159c89c447b8b461ada0e4c37503920a647518dc301063a3c35c8ea121ba3a0c14b8de901be1e621c1c0a101a90d9e2849034839339ec0418e8f06ea07241ca8e8321ba173a1b2c03b06961fe43fb882310421e2c3c9836506ce0e141c1847f08f614341ec87cd89a21f3424b41c9839237a4041829f9cf60a848a441c99d1e0dd403381c91b86037c73d8375010639b46c68a5507923a0c3cc8ea3053e384c1968fd914a5363673d808306ea1af475185ab1b1a0f242598e8321f644a26c6c0831cf639b4709832d160e0a7c35f833d1f823a8418186a48393041474790ef1c2607246c6817312ce1ff6193817e83930dd46e18e6d01be25cc1e481c88ee343942da47379d3a0e3c75241c99d06020c2b381c903861dc44068737226e043a3b8c0830b261ff43b885b4a1df0dd470980871cf639b4196911321de43f2896c4e1095943f670981051b1a05cc4f8912b131943be0e190a48c3b13fc30e50c18b524302873c7e30f8320a43e050c980e63ffa862c0751ffd33fe07384e690030d241b3437586ea39b21c7c57f21f90dd68778cff01060e3c1c883a31d062004864848d094a129c7518de9218a453c1a983751b8600b406f913286eb020c02783750b0a439a864c38f072243bc74fc35300ea16b41c64801810643bc73d914d19fe020c1c783a31d060e448778e7b06a6020c400838d0b524522400c0830c76173e35f8ea0871f33fc877912d1b860e3c73d85cf21de432467f80810e261c6c41187790f16200414c8ea31d3e26921c7c083229a0e3a8a8d15105423a8a8a8c6bd01050e3e041914906a616a403a838ea28f13443e6c7cd103e1f5a896d12d1cf633fc8a390c52281439e35c8ea09d3f020c1d78e9f1d060f8c1a4856721cd453e02c9140a28f44b473d815b219225a2896d12d219233fc709814712d144b687790c90106053c89685ad228e45362529148a28f01bc800513b8ace163c32485b4a1e300c403e50efa1de39ec8a08cff218a43bc73d8e8f21e233fa877ce8f19fe016c041839d0b260d2c8a3848d070a43bc89d514b8106164c1a58385091a) (q (ReplayFast.packedGroup 6 0x6fa706c251064a0a8a08cc11901d5382e0f3804300ce36426f7c57d037937b61908f809bd7406c3fc85b49bc716b43cc4d85884a3612062c4252081002e02e872721f2002c0624dc58f221c1c0d24217842e06e26dfc43d12ed365e7a58f190af60dd2394c59b0e5136563298f4a9b2316842be8d8f83aa06fc70981bc9b1716240df4d89847e25aa6c3c589037936168768f309aef01a41df4d73808a0f2c0464a398a723d9a40fc0fd060e13fc0b54817807a15a42da87f91fe6406c82d905307c607f486644d7807a28e40d2441d87220ebc1da8f191e96191c8614417882e135c20e47238b260e64847879720ae1eec3fb872286ff08ec40b427ba1d63572065c0df0272043a008c0830022032c8308d8b1b8a36446c28d7317f60e441e98d8f0b2636246c382991b2a12446bb87fd0d72364c6cb827b1b86207c1bf8a9f03162b9a6c4c0cb0022020c8308d8b1b8a36446c28d731aee04f46c4881f14b136261e98dbf1b1d36166b98061072207840ee8d8f1b0e36142c986531b121fdc82b908f1b7e207a6c8c0cb00220f4c6c782a11b2a1af414b8d8686ff364440f864720720dfa6e2c011010e032c8308d8b07a605746c78d871b7e020c40f89a89b830ae419e4d7185da175e10a85d720dd205618f833e8e9700dc1f5874a8f6f149437e87e28e97114c3dc87b71fe6415c87e472d80be3ea411591188d67038c811445584a20a1219dc1f90abd032e00880830676115406583d3084a017c1c88e1502ba410c70540cb80220f4c041845505320cec02f842500220e440ae80cb210e08a414b8e930e5a423c1c085930d663ab2396c05f084a1e5c395902b208637aa065c083084a032c73a8eb31f5208ac3cb872b052e40ac6f740cb80be10942cc908f0f2e1cac14b87fd0e5a378c6f6822b019637ac820818b0d622a7a396c17309222b9a22ac01108aa0f4c7068e150d7a1afc70c91451c2d115600883d308a911ee6b8908e88ab1154041833b00be1094033847b1cfa39bc19688151d5a16ac15081d51bd64454114813d01961cb43a58190902b00441e48e8501060cec02f84250722166435d908f1d563abc3cb87bb102a09c47df8ea707d2114a40ac0830676109402f80110722166484787970e563aa4708822b01961ac488a818b1b8111ee0088067067611541e480830722371423d88149b8b109402f8593211e1e5c39585ab05420754114902b08f6378a6e0c153153d205673486bd1ce91156041833b00be1094008839103c2021c1e48dc108f639f440a82a11d5a166435d908f1d561e5c3dd8e7308aa384475782711f7d11ee02f84250b26194c847879720ae202c3fb90c30b6a39dc29f85650d7a39e47448e8b08f63a1a6e0ce6f1cd639a42c986bd0d7e423c6e090571b893a4e02f8e751bc640ac88b87e69d2341fc8474e79845618b2708c4251d5240d481c8fa8902b20546f54de78aa6184a19dc0111d22418462a8e111cf205740ee82991d2e1ae474a8e99052e379c3fe8e931b8609ee13d833b05893a4e0b980831d261ac45734e799cf21af435f8e97228a3a52837c09b03f540ae02e902a9d230ef41e98e90a0c3019c7ff504586460d0a821c5930ca6423c3cb87bb1ce61152816c59b0aee196c2e2502b82e6032a7d9c4ff159936fe35e86bf1b7e3652739c521097539c61f4904c9c1f13e436d4de586420d026e2c7f72185370632386531ce239d423d8e72821b04343804dbf88f6364a6c4c5b5218615946c490dd1b2535c683f84529abb00dc816447b8cfe11ea6adc56f10011c8e22985b507c61c8a6a9c0450af60dca008c0110979353e1288286902b04f44bb40c78b3a1722008c15d018e361c008803f0a86363c35e8d950b561adc35f867f1b25031e89c80c721b220548378082959b0c040b548159bce38440b987fd13191c8e2b0837281e7094c07540c78266436404180c702b2057489c902b21de452c02e872302e620540f085a10ffa432c55b84251d02370474a80df00760994240810f01e624763978732902b39e41c98e768e8f134c0b547298cc2170a391ce0f07263842063c083018e1c8c8228d8b02b2057486e8d711b0e364c14582650e52207c4f247299b0e35dc2bd859b0b863614330832d0126277a391c069102a37122a1c1e100ce0232063c159002200fc89a90dd21b2020c89c815d051641848948fb302e61ff4063419393ca0aa44fa40c7959a0e64889401182664364041874702b2064c0088d4f1b120fac50080a989fe05a2008d0d90e8e05640418133032644e4008906f1ab9004604190d90e8e056409981932272031c1a4872300ba025c01b83eb140610946e080df01521c7439080110f1a150c82d40c78e4601746ad8dbf1c1e3a0404b80df006605cc1a58425018e1ca448e87008e47354c6f38de5012e00dc1f5842500be02a438e872120ae1e3487e41938326410c89990ee832744e48a5805d0e460e4c2128d5b1b7e383c04b803302e6031c394872d0e3e1d2c054844703251c8e02e8e811aba384401b83eb012e05cc054871d0e461c9c3a580c70882064a8a5cde7072637928a4c7bb0f191d1e022815902d213fc1b844d18e8e13427bcc2451ef1450628d81809d27109c2128e92a27301a480751358af6446a899c069102937166c7815d21ba361c35f8d92959b3a447558dc5084a) (ReplayFast.packedGroup 6 0xe146cb83b71eae3d8c2b28f4b014a331481087f91fe61ef478c840907821c0a810c3b71eae3d8c2b28f610b1e40662da8ea78c923b6274dcd971e96079c6a2805b0f3a1c6c03e8e8b83ce351401780311d623c642c4840906ed365e0f38d4500b63d841db8f570b1e191c2118771211e15842b387971e321eec22983e306ed1dc62c7864708461dc2393c57320b6414c1f181fd214517962bd83c306e90ede1db8ed903ce351466385e51e62016c39383911b2e0e5c6b78f1900561cc46ec8e9b0e26406c2d0806d1d2e3ac41018e7d033e15c41308f631d163bda74dc7311bb2079c6a28d6f00563ab403c4e8580fa00ac6b747278e4e3c647b085e51e62165c0f38d4500b60edc663806d1d2e3ac4742802f206a3d2a74bc0511b213a162bd83c306ea35bc76c81e71a8a3ac4017807d0e26406c11082031cfa067c579857103be3d8c77b82611bb2361602790da86eb012c1ba47279ec21794798859703ce351402d8ed9198a00c483e807d085210b421187130e223d2c7f9901b20ae0e143938eb10ae639f43dec80120b613c423583f50f561ef2393c5a10afa076c6c245e583ce35142f280591d2d17961db806f1d363d840f38d450e4e37640168ea700f21c4c80d83b71d523d2c0378cc71d0a3c642f28d6f20323ac40248d90a033079c6a2802d0b3e15cc0d28e7704ce3bdc7b183bb1d17077c8654e8580de4082393c3b71d523d2c03781e71a8a3a14393803120423c62742c1e71a8a0e8488a4727876e3aa47a5806f06a6079c6a2807d0e263fcc7428d6f0132011c393802701c63802742ce85009a013c75890611e313a16663901707623c648308eb11b23076c6c84727820a0edc037859f06a60264023872703aa009c12b81df05460c9c06d4727876e331c11b8163008e02640378353004e039411882ec876f3b647b08daf04560edc77b8e8b0e4e0a5c7008e85084e10bc7a58f3100ea4062745c3b71dee44340f38d451db2015c388871d00fa01e48898d6f012e3a2c6ec8137052e3802745d1131ade0e440f38d45222e3c641cb8e8b1e61445e886857b009e43f41b98eb107c6080c05551158e623c62889cd971e62079c6a28e8b89563a2a886c1e71a8a00a4017802d1d62376487ec1e50afa43be13e81be876f079c6a283b7006200b478c90eb8e623762749c07520410ede1db8d6f03ce35147b0805721da1c4482b90eb1d263cc2875cd971f5141be131906e9d270eec74943b783ce351476c8f610456015c015809721da1c4439380c9084e10bc87583b71e9543b60f38d4500fa01e409f81451c02376425587311e620e5c78c50eb9ec210bc7498f30a1b315cc82d4ea98b3e3aa2837c571034941862b9910ca087165c820c02b206b108c83e502b84a20a8a7c8c3910b950ede1db8f309b2f079c6a28d97072e012c78c4eb3828e396a757c57b078e17222f2c1e71a8a295c2f28f309d5b050472d4eab879a172a754c3b7051d3a9e0f38d45026e3a5e2558e009d2b16842e44e9380ea405a745ce171c013a260388d909cdf16b40ea4a578b2e016c015842314ae423a6cbc1e71a8a0e441cd83971b2d35ce02b8d729c2f04ec72d4d859d1217126b9cfa914af41ec03d421784ee085a2a1c0670111079e2a1803f03ce3bdc0ae8a571e6201a41de808a94af150c01f81e71dee057452b85931eae0f4c0f48067011d295e0f38ef714ae3dbc7ab4a5780ce295a549c40906e1295e2a1803f03ce3bdc0ae808b079e0f247a58e171e31150e0f38ef703ba150a3c9c653073216d22a1c1e71dee05742a18f4b079e02422a1cd6f03ce3bdc0ae8ed900ce150c0478391077a0f241e98f310f263c622a1cd6f1db201140218f191d62088410185428f273d5c2c9865304f5150e21c83eb082e2bd2231c3891e61079e54984631ae6079a231c463007e0f4c2a141e79ade079c3c98f4b08c60f4c78c841707d62c3c1c98f3100d212ac89990291c0212c46ec813914ad35ce885846283cf118c3c98f4b07a6079c6d78d8513522a4e0f0846283cf118c1e981e7007e150a0f3c0630f263d2c23183d3152635cc02181e7011935ce76c8d6f1d62088410189bb08822712549c46307a644846ec90171e621e4c7a582a514060e4c78c90dd1ae63d8c0f38265051627923c9c4631d1228e423183d308d1118e7ab86bf1ec6437478c87931e620e54231479380ce3d5c5498f4b079e401a3b8c771211d118e0338f571ece2a4c7a585390d7e3d8c86e8f190f260f3c737912108c611a46ec83e30c7e00ec735d05b1fbe16d2549c6bf1ec6437478c879315260ef47988e17873e3b64329827b1ade00fc86187f720ae019c735908f00c2017c7008daf02a6385a549ced90d7e3d8c86e8f190f260e7c329827b1ade00fc86187fb0eca2a4c758858703b206f472d81fd065a0932743c0631f212a4e3c98ed90d7e3d8c86e8f19073e194c86187f920363d9c7379047007a06946ec825b0556056454947939d0e3d5c2c785931ec21e4c7984e898cda3d9a743c3d30b1a0a946638067221607847058f192052432c7588dd905163d8c13091249d0b40ac72d4e7d806a080c8294e77807609840d24e7587a6010c0f390d29cdf159c2b28f1921ba3d8a70bc8171c2e0222735ced90ca6164c0338423084a3d846d7881706fe385e0ec8eb09c2b1f0c3e94e118b0e)))) (q (q (ReplayFast.packedGroup 6 0x159c0f38d4500621d9c75881d71dee1afc7b1811103ce35146639001094e380409f829d06ca1b64352816504b6376406f80f08ecf044403a81e71a8a3c6401885a7198e069412d86991ec61a9436c900106ca0a7604e8ea483ff07fc088400b9b5e3b64088800b03ff3d5c0bac6611ecd002e31f81e71a8a04442d3805700160a740ea822902ea3ac401785691ffe3cc4805839100fa1c4c38a901b0eca0694154824a82eb04440f38d4502ea0124028804d1ade3c646ec83a3028a02043898f671fe619946ae8f4a82eb04442d381d5047208a4152863f03ce35140ff82db05463acc0f38d4502ea3cc42a3c4a720010a760f38d4500ae044403a80711e6238041ce8593027e02043889057211e10947a586651ecd07fe31f811103ce35146638229047208cc17681ff027e0a7470041ff83ce351408885a702ea3cc403a900b04a20e440dc8767010105d61ce859301021c5486a87650ffe09242da81fd0ac206f2005cef703ce351431f81110b4e015c663829705260a447008e9b045208cc0e682ed001600a40ba8eb1009201440268d6f1e32376404b83490746159c06f807d0e26435438087ff0a8e16d20bac02903ce35142b48fff1e624004805848d072201f438987110e2a406c87c87651cfa06941258d6f04b60cac02382c51bb204cc883400b85de3bdc0f38d4500ae331480c8f312002402c24683911d0a3ac4017856900fa1c4c3888715203643e43b281a520a6092c12d81ff06560b14099800b022605d40b980e105ae1df41994e8583ce351410b82771ade06e4742876783fa1d9a80cc1e71a8a015c7ff8eb1042e09dc6b781b903fa40627ffc593073a3ffa74dc291052604442d381e71a8a015c0ea801b002601d4798839d0b263a6c7588fff805e15a473c4e9b998e3ffc0fe90191ade085c74d50198b26079c6a2839d0056025c742907d0e264354212871f0ffe3d2c05590c30b6a0f8c78c856107820dca7ffc1b9037a09dc2a681fb83f60bb27b0cfbb1e9510b6018807e883b1a9436c84e706ca1a040738476876f15642a686a682233d841db8f57022235bc216841d1d623b64753c5690b1e19246f58e7c9d0b00ac51cc05700f910767b083b71eae3a9c20e446381c609f4081441d88c643543ff842d022235bc7b083b71eae163c0f38d45218616d451c8f190ac23d2c0289041083a3cc2231c4631c0210b40888d6f1ec20edc7ab858f03ce3514742805500b63cc41c48f4b0c8e09ec78c8ead894e0ebc8074e85885a079c6a281111d093a2e015807c88c710b40f38d45022235bc01580591d5a118c75881e71a8a016421681111ade3d841db8f570b1e1c4c86a8ff30ffe3ffc7a590411d16357479885611e32014420ec41d22353ffe86a87ff08c63ac41db8f571ec23a9c51cc42d1ec20edc7ab858f0b6a430c2b08f19078228e2756ce1700fd3a2e015858f0c8e39e684e807c88c70edc7ab856903ce351402c842d022235bc015807d0e26406c73e8ed8885b0edc7ab84631c0239e47588569085939e60f38d4507220edc7ab83a31e322a4e2c48a3980a2446a231c3b71eae079c6a283a51e960e74231442d822235bc0f38d45005601642168e1700f110b60f38d45076e3d5c1d18f19073a3cc41d28f4b072204446b7802b198e1c4c80d81a500ea10b451c836507f2402c2a58553211928e6202836f0e0616146ec82671ec510b60f38d45076e3d5c1ce8f310722403a1b2c49f0932139a088c3b71eae079c6a2811107220e941d18f4b1e32012c5494111876e3d5c0888eb10ad23d842c78365085a43543ff901886cb0d9479881e71a8a0164700853f894e4322216ca39022b079c03e8d44822328e40f38d45022236bc02b807d022236bc1b28f311ec20edc7ab858f0e22435440487ff1db2192486185b51e3214fc2b08e79085a109c7a54111822a37640248a3906ca3cc41a981e71a8a0264037802701ba424c0b88e8b1d5a01fc38890f92042123409281111c013ab60f38d4500b238040928ffe9d17079c7568d44822b079c6a2804906ca3cc41a98e8b1b5e01bc04c802701c6380402c8a3900fa1c4487c80dd212640840b8848d022940860378ffe9d17012451c8ed903ce351402b8f61076e3d5c2c78649045601f438a90d50eca1ffc12490c30b6a07f478c856521660a0c7b14a3986ca3cc41db8f571ec2079c6a2802f00623ac478c8589085a3d2c3238e8b0b1210b451c4e8b86ca3cc40f38d4500623c640178eb10b1210b47a58f61084e36bc0378e8a9d3708441764e8b83ce35140188f190b5a365e1d7900a885b0eb41ba436583ce351402d8f61076e3d5c2c78cc5085a00a402580471e3237642b38d970b6a1ffc86a8365026e01fa6cbc3b71eae3a9c7b0442d83ce35147b083b71eae163c2168daf085e41f47b08daf085e0edc7ab8e8b1e96191c51cc673144110b60f38d451b2e3d2c216802f00623ac478c87bd88121fca216cf6103ce351402d83b71eae163c72d8e9b211e10b421483851b2e3d2c0528cc5147237640a0807f0e263fcc80d87bd1e32102485181fd0fbe42547584a399ec20edc7ab858f03ce351402d8e9b070a1234847842d0852365c7a580a5198a408481a8f190f7a1e4438d807f026628e425d50358782436a3dec5670f7940867b081e71a8a016c1db8f570b1e3a6c847842d0852) (ReplayFast.packedGroup 6 0x3ac63618e9b8e1620e23b4c769107939f63e184828e3315fc38c86169cb70c841a14e0181da376627d8acc9b5f1a645db4d8d814a0aba6b7c70b10551f463e8883c9abf20ac6a2c70b0d89331e18f8ffc8edf0f842734755809e407a3a4c57f0d461cbe2ac86128e2f0c7c1588f7e8e2b01340dc441d820a1aac15142af89f63f9214fc4fb02d9079e039900e83230c7c15c834082eb15cc73e411592ee25b406189668223010c0de410f80ae01e2086c1451cee1d3c0404095808e040a005c00b012a04440ba829e81bf01ac7c740dba10639f204ac11103ce351404a805500b2016c7008f310b4e151a04ac0951e623d5c06d8dd9021a3d2c08885a5001601bc6af81e71a8a00b408a871320361cbc7f98e851d360ebc78c856720b620046ae83e301be35ba086c11100160ed474240db81b63acc758804d00160254798806f022216948008e851eae331c0868ef70d7e3d9c7b183af076a127c2c382830eaa1a9c20e80210ab20f840658416821b3acc75881d71d35036e04a8f3102221694005806f200212cc742409583ce351404a8029006200b40158f191bb235bc7598eb10b12043413e80da821b3acc75885891eae3bdc35f8f630506036e3f980cb8172070204ac1e71a8a3d5c1ce859306963acc7588e9b0016044408a87130e221c5482b90f90eca0e146d782af020a0644036823b03ae3b6477b86bf1ec6161c04a815f1cb60134141832d038207f41234095801602540b880cb021e376406e8754812b221406d8a3d012a04320c8c2291d663ac40f38d451eae0e7408a8daf0e2a1d2474d800b1cb6075c76c8ef7065a44dc0c842af9c02002c7598eb103ce35147ab839d022a36bc38b876f0e2a1d24389871f1d36044411d81d71db23bdc7598eb11eae1afc7b18587001601ac72d832d055e096c6c690a51add3636196819102e2036c00a80951b1a07026d7ceb31d623a6c0f38d4503ae36ba759c00b00da3d5c7598f311f2235bc0f38d4500b60e7476c8fbb805e420c6624f918016044404c8f6184760352759c19b1d36002c08881e70b4a01bc8008eb31ade02640f5823b1ec20a4c06d851d03053d8611d812d01b53ace7ab81110b4a002c0378d5f03ce3514017819b1d363b6466281eb0ea6435414b807d00b2380274dc11106fe002a742c06f08fd3a0e2cd857d1c2f198c2e34d5b8902356a6d7ceb31ded0dfe036837e8e33156435343b1809206f21c7c261033d07fe1c887188017079c6a28daf00ae044400581ff1eae0ec477b910d052e077c8208e011ec60e3c6ec81371b2e40647584d978ae2099c03c874f03490e3e0ff8f5707623bdc527838f1d61293e02690fc871f07fc7ab83b11dee077c886800b03ce35146d78057071e1d4c86a8f9100f90e3e088800b03fe3d5c1d88ef720823d8c2b882971c0244340f38d4520a6385c0ff8f5707623bdc0ef8d9700163b640888a5d0482293c11c81ff1eae0ec477b82971c02077c6cb8daf1cb605fc1c743b183fe3d5c0f38d451b5e3b6402b8e831d6200bc87687150e920ec4700813f21190ec60f38d451d6601c40ff8f5703ce351476c8e831d6200bc6d7805721da1c4c80d906f1ec615e46cb800b0222169c1d882611bb2038c7428d6f0442080c4b54e859ec2011c78c84d78ae6135a741c1ff1eae002c74281109b2f07fc7ab800b1b5e3b6408885a70266365c78c8e9b1dee3eec75883c71d053eee1d8826121d53a6e2bd90350221365e09981ff1eae002c0f38d451b5e015c08880311d363d8c2b78fbb1dee425475880790e26406c0d282671b2d42560ef90198afa417a7ddc1e71a8a00c408890ed0e26406c83790189d37079c6a280311b5e015c76c81330222169c00581ff1eae3eec03d8e9b20823bdc38a87491c0242368918e5aa08315e481ac1df20bd3eee2bc83910b853d860238351004e02c41bb43b183ce3514017805700f21c4c80d906f1ec615e43889057034a067c29e857304063c646b785e51e96170c0f38d4500ae0e441d88fbb1e613a6e0ff8f570266002c6d781110b4e3a6c7b090199d623a162be8e849ec3079c6a28057005e01e438987112036415c0d2853d0ac215cc78c85c307620f0c1c88f611e613a6e0ff8f57052e3bdc0058111029e376413282611ec63ac42bc8e8583b6417a6cbc15b1bb136562c480511b1d11ee70981d4853b01342c38283037d07fe08885a703fe3cc403a829d076a402a14ec1e71a8a11ec78c80310222169c0ff8f3100ea357c2b38daf00ae3b6403e87131fe6416c1f1800b198e3d2c32983eb1ade4004805829d09660d9425784a71c021d9c09b81651bb11d9e550843d155911ee08885a703fe365c798446980960dc20ffc1e71a8a3b646d781ff1e3211a4017802b1d6235bc3f984091b2a11ea234c1e71a8a0e742c98daf20fa10947a583c100163d9c29c846883ff164c0f38d45073a002c6d780570062159c03e907d0e2610947f98f4b20b60f8c7b3853908cd002e0f38d451b5e015c31f800b03fe1d9c7428f3108f7079c6a280571ffe3ac402885890b260e743f983e322360f047a5842508f53a163b381110b4e365e03a8d96998b15a473e47678c7e04440f38d451e320e8c018856700fa1c4c86a8ff30e5e406c3ff880120b6430c1f185931e623d9c3328f4b01be35746b740df8222169c03a8f671e32)) (q (ReplayFast.packedGroup 6 0x487e2bb921ea46b053404452338b06086c0de5231872e423a841d08320a548be09f8080a45b12444a1427b873e09ea915c51702f548a68a4905aa44f3e2c1994e6f80ea39ba3c0c75b0f0103161cc80c4a44b3314911c763049144f689e87f4a0870e6c82152218cd217127f1c649124d05d601e85731fc605d28ffc581008a0f148ff4fe39fc6416a229c42307d6114a90fc6670b8948768fc838ea437098c5784453872600dc229874b0f72001c38f80aaa43316842e252178c96108c22952138b42484a8b4d169242e26e412089fca42f08fc12189c6a2d326d490b89da86730ce48b487e0a42f09144e652158b2e41f2909c1df0b893d5e2bb8f570c2d412e82580aaa423197c31951c3809a470a123c2290eca091a907c65f201948360ed85c4a4170f04203836ea4130a5c0f552078ab2186a7ffc05b1ffd1cb604b842f0e59481602d8384a407174c84452018b020f048ffc40706e547f63348eaa8e0f154c30d45498e0e15228fdc57b078e3a528fcc74f00f147de1da847ea3eb016409b8078a3e7025c05551f180b6193c2b1839d0b2639e2230c53908c147be82d91ed8d1e01f28f5c807203a416a3b1d01b0ec547a628591b2a3cf16840ea51e5862a0cca6f5cdeb0fbd36562d680751b29478e13f81ba8c0b17f4302855ea3c30b7c0b651df9fba011c8db412b824a04ac01351c38506470a8eec1f70479476e1a883550825476627691808bf7180c2fd855e8d3f1a7434f855ea3af0c9c28e91d5825a060a8e9c5550a961a9a84ccfdd0a020c3c0b5804706ee426430186e0a3a30c9c08e817e823f147408f8180a39f1c343e751cd8a3a047c0c151cb863618ac7cd51c9864e04a40bf51c78b0a361488d91c5816a05ba8d9c17b20331cf42924d319e0e34c41cb8f20940f46cc5039018a2b717541f04db1861e1b72503cdb1131a281c8ad89f085a3140416851b78a0246da8dfc2f3047e46fa8e1c587038146e628091b887cb133c1f28484a33b0c1c8ce503f89da43e481f51bf83de083a8b5c6090825445e288916a940f36c44f88a05131a0c5428b91bf1d361ac42588a069d371b9c74d9116a38309142f88657887e195a8dfd1bb13c1445e1549116a37b1ac47d651bb89f63e928dcc0fd236f0c3c0b551b5861e3f742058346a36736c44f8519189f246428d8c62b1f321baa8d7c0a502cd46b62778fda97431a5c5d051078dde024c1818501220d46ae1908fc29b63468c6d851a986061bc40c84fd386423f4a8d3c303234b1bc41a142c385863f628d1c3011b8145de8bb882a9f2b0c747ca4f9786323e5a8d0cebd0dae3afa8cfc7a70f820fd42678486a33b03f40b3518d8b0606f28bdc3211f8140d60618d9c9b63263481a8db112e6062c504918d22f546463788ff4a31b13ec18089bb0bde46343788a0ca2f740d44c68db112e6062c50482af060213ec4dd919f22f6283417d919d232145ee3788ff5081645ea8cfc9bb0c7e28048cf8a0d0de211948bd519f85f613d4369919d904a3e147c98a02a33713d43695199a202024a8cbc2fb21f21b4a8cac2412219464e358918f8d863a6c3734db1a06a26348c78301141626ec3798e5b1406273c28a83191b62283417d862b0dd220dc7c691919db228126d8c3010de6396c4e784fb1406030c06b8ff522f6197c6d8518f9412062c4b94f9d817a3e728c3c0a5230d1d863b0822ea31b177c2f78ff514191d863a28760a3170c7c7ec518987ea1334291518781da059a8bec5870b061b823b6c1ef0482083a3acc0a51fb90b461878ff4859f13d481f426985e645f43be833105a20b3c10782690eda1d628becfef0ed645f28c2c2cf04d1460e0768484a3030f641fa517f8a3214ea8bec20f05aa09a232bc3170c42144c32b517b8a7645e628c84bca2ef1f0c24345ff8c0e17fc2af5175862e45162879144a2e71ac48b8c3170dcd36c63158db09b830c7c6e05035a06a26328a6c2b7067940d681a914d13e145be23586b1090e20cc373516d8a223e148b5c31d228943f618690fca2d33e147c9c515063a3e4a8b3c1a9050945962d085c2a2c7188c374516189ba10628afc581223545368ad9019061613ec431914d038e26928aecfb70da1456e0c68a089adf13cc3618d6f0da145662f6833122af3e9c369515589c210628a9c3d907e1454627d914ca29f0f643108434a29b40240b58047015e03d401350fd89f243f28a5c4fb02d535166a2877ea1fb1bb487e51458d621b9a89bc21d0b0606fa899c82b0da144a607e8288a24b06a4143512385fe396a81ad03522330ae417f831f0679445e34c86c297431a645d0511587b210d2889c06d004d44363118656a20f056c0b5472f8a9e1cba5bcc6950d2e2de281ad03512e543f63058ff4a1f320bc3e38522a1db13cc7ed50eb9f1a1a54367509d85021a9232bc6570dd140d60c58a0920120c2c27d80a51ee606244f89035063a145c84a909ca1932f6409d8c2aa13b282c5008a0308ca0f64310843f0a761bc43748a0d106e13d42f687a707e94256379908d863e0d0a820c743086940d618f852f068540664c6818912e53e4628d8f9e9f1f0c743738f7f9f0e05ea3d9c7b308613d9e28983d91e313d8e31586e89eaf154c2e14f4b906e3cc67c68fda9e331ba43d984349def0b9c10f4ed989e61a543684eb39f921b426c6cd8d07e5) (q (ReplayFast.packedGroup 6 0x4d863268ed2a6bf02cc07d8166a5e70054979535d802a004c069535b808602229acc021003a03429a8d1b701ea4d448e85357817a47429a9c4ff01f64d4a9aacfa7104d4a8628e92a0a53b0c2c94e42e7864a0b9a5c1c69517054d4e05a8168a6a3477c344534f85ea1b4a9a6cfdd23be49ac85191dca6974c1c95e46858b521a129a4c0ef1f5d4d1e3069282a68b0f3c89052e1863a4b848a242d7802a0084081425fa36e477c081420d9fde0b5c12f820c9faf3f5c2e99096a08b0c048225343861a0bb29a0c5850d4d4afe2de92bea67f160c309533d8042007406a4bb58d322ed27bac3171ee94cee1dc808a9f3b3e247c28f9ca6731bd4891533785e24cc28a6c31f229906ae17c919a816f06ac05b82209f870c8c7e1533584ae0a8a999c2ff06854cc618b825ca65f1dec996cf8522894cae2e08678a6530c848a6433f863e0adc19f53278b3e157a992c46b09094c8e05e92d9864e4b6216ac3231ff50976154833284170b5412e820aa64315f40df42e79f123e1420e82e71f394c7e7e491449f3b0c747ce4d8b80a2362a98ec5790d454c6e03180d4a633005c00e8088a62f088c10f8e118092384298ad2e30df54c4e31085130d623e14372531186423fea987c3171f99083e179820ea61b424c037806307a94c2e0278284a61308f40369092a60f006c00980baa60b145c18e8178a4570c7491543b1860e0ec2981d2f700860a12980c39121b10ec607e83b123394bfe17e9090892f131424b52fd83ee02c41ef52fb817605ba97cc4251d95358675e8e69041235827bfcf95063a145c7bf52f7850a4ba40de52f58b06185287bc6cb21ed04a62a98614824704a40918026a5231b2494852f38026035296bd2d71aa54bc68a4844e8f031e0439c51c589fe0c1c8e247418fa2124a0d7c307020206ba39cc2f3066905263a0873902914a6e18384ff103e1f5c30e929b24f54bbe34580ed1f5d4bb67e48ef687634ba41d88284883b145c18e841ca5d7209476c441d9f123e1420e52e9850a161c14452e78d5612b285cc7a70f820fcc26784828dab0bec10790b90da9177612885dca363144c8d852e585f63b62971c4fd0c121b82970c83d0e8a498a96fcfa706694b761f490d8845f0c6c311822ea5b7121c2659162a5b3147409681869f830c8c7e052d7850246da96ac6fb1fe94b4e28091b705021b8278cc5131e314b462ab855b0c654b3e377860b05a1028e26e80af01454b363588f8ea597136493d4d27872a349a964c18300d60612963c305020202cc0b352c581124b040208166a58742940bf52c1807e022295fc5b90abd4af601f808aa577005406852798e8a20f49344ef786364512139c27305d906de0db8ef68c0f181c93c52b9820a060a95bc2f50da14ad68508c4c9c3b036470e52b3835208828dfc58305191e063c091be835f06bc14252b1820a057a1a3c609068d3d8e2898f62a55f05540c15287a50e20fa20ed269083a05e27cecf951f3a48aa8b0c4d322c1089e2748fa48237046c11352ad80c6023294ec0b925394aae0d485df0d163bda344c0cf0d1135be34a8d6ea38b04048e252a980da0352953c18501324a3a7f8cff10bf14a9607c8101004d489e18a82ad244e498a951c48121c54a8609581828d130334013425584aa1a2294fc287051201340de473b8e761e0a3b0cea306321d8294ec4ff02dd4a6e07c8026a53305ac94a816c86770cec1765297809237ba94ac04701754a4e0b6816b008e428a948c25505d90896112828ca5130c14944528f8306061403580d4a51b02241ea432f9f160cba945c04b06ed4a2610f826d84da0bb2943c70f06654a16288817aa5070c2c05c8222a5030c2c05c8fbc8bbb0c9c17641f583ea17728cdc5ed233549fe0d881ea844b0b9c112527d8d221fba93dc30702d549e618281b724ef07c410f52758c5e18c42af519586364652065c0470195365e01c8d968e970e4c3a543e5898e0f92939c4eb090d1dc61cc87708f27164c3c94e8983b63a2230ec0150c39471e2c291c6a2c70c6c8b152718a0a3eb2918c05b2461476621e91d8a3eb00b48fa4f8f8a2e3e3a894c307225144961829124871f00e41c74a578736295a830c03520c111c61a78470849f066412752698a2e49a286cc03d21b1478e2c391e29ab700ec6ad42178092085a756c0731d5943061a990c08fcf01843f3526f864642b2928c42f0c8a165c11585d10c5946462c292509b0f01446c34db1860646426a9c5011b610f2e1e58d52a1670144859526d86464732935c16d23be02ea812c517104a20c47c48f850e1e05ec7ca822b204949a618e86e6a38f0dbc27f91c6a4cf1424292515186164542932c2ad066d498e288810b02f13fee3778ffaa4c31bcc29d525f8a4a497681886e6a4b706145035113847a02648894ef7860a3bdc143525985ea3b6292bc1a903d510361ff840d09cd49562bf9202a4a70c9c0c144d7a036135a928c04f06ed43fe2bf90fea49f1b5c926c5390de9482e2c0920aa497096c35252498c76402a923c573007a491a7d1cfa3139d491e6ad82671b89491601e857320a5490e0ed9232a483007c2af52398b2e48e290ac423242940563339014821b15cc0864e778ae639da91fc0ef034948462d39210a47b0f8c91dc56720b548e6217907ca46f197c31b520f8b4e483a919c0492465) (ReplayFast.packedGroup 6 0x33425bfc6950d2e2dfa2a3cc7d193a01d4040813f0a8e309aa0cc79d03ae076c0ec86cb0d922f4c5e38bcf06a616b4a0c855ea4fb0df493e85f48f3b1e740ec81db17a6075c5e386c90d8e50c435f86a117b150c60ed81d90f3a2f4c0eb8bc72833161ca0c4bbd8b4e1b2c212863d04762ef2642c3c115251e761bc81db03b232143ce942d87222a4c9f5541d85be0b94a0ac53928270cf4850540f8d96169c31e8633047630042128ca90cca32f23cec1db190a1b2c3ce858d0b2e32dc0e1863ca1af41ec1c0479d83b6075c6428c7d00b6435c2c385891972323c35d80310f39435e0ed81d7190a31f402d90d7191e00c4a0d8cb90d761e7665d942f091a48143ce871b00fe12a409f8c26a1af076c0eb8c7d0d921b1c9fa85ab281e32ea642d0d727ea16ac64286bf0d7a507466850f58ca6191c6374c85a1ae4fd42d581d7282a321286bc39d0b26016c0eb90d718ee44fca0990c2a1af50b40eb90f52286435c09f8c2b0d7a33449f8c4a9285d435e1ce805b21ae18fca048cd2a2871b2436393fea1eb50b464a90f50266051409f8c0d2022308a87ac39d0b2643d4902839d2286308c15093f0a287123436487e72286325aa16c1d7285a1afc63b542d83ae0e7402d803121e650b2a17c6c9228550b62c990c30d7e504e31f941288c70134231542b8d924bd62d484a50d6d2fde36586c700162fdc10d92f4a7f3159c1d18842a0e741cc1d285b50ca64fe2839c6cb09ca137c26c8c9b195e1a14839542999461ae465247bd80a20bac16f87bc8d471b24363827f0d45509e2d28c9c8f7b1ef49008222a84b04cc85354238d623352993c6cb0d920d4c9935421805600b45ef541f8d7e32baa0ec58928371b2436386a0a8331afc5ec5417875e2a4aa0ac6c70d724de46415413a812321a926c6c724992d763108b5ca8230fbc82d540f8d761a8465c442d874610b2a06c39d0746322aa05cc99072e2f72a04c2df05ca1b1c19e86f6a80f31e435f8ca2a80b32c435e8c7aa807321c35e8cd483cf129c0f35401a8020e641cf8c8aa803326c1ca8c8ca7ff161c35053fd8d7a32929fdcc630d7a31ca9fcc64718ce169463753f78a961ada9fac6cb0d920d442c4855ea7e708a431e53f18d7a325a9f7c7f527db1afc66153eb993a323c1cb8bd2a7d3159c2b28c94a4530fa42b5922908ad4bc696e83e925e14f3618193cca7cf019c0ee808ca7cb081482953e380ce010c0ec808ca7c3414c3b1c76304994f7e2998364a7bb0e4c1f4856b211e000482d53c9862e13bc9e453db89d6499a9ecc62306cd4f5e0c18a06a7ab146c1918182a7a700c42b58800834f00e42b881a6a7a322cc4d74a5f879e443a0b2c68b14a21a6c0b286e114bd4d8e10293629c2309fc70850d78062164c86b90c2a0ab415403c53cf80c6022a8f5c3ef006e47ac3c7537ba6f645c292ec50924b94a8619192a0a79b1bc436e53cb848a1ce29e4c2f524ce497c3f187eb1f1a1c3c95b86bb06651b4634a84f508d6141436f87e10fc61f047c684830da21b3c16683e70ee94f1e1228330a78b0ccc81d8528a7870c0c3778346a783167c1c353bf8a5240ec99853bda06214a29ddc2a90f090976178825ca773030c820477783de1ddc8b15177a1da1a6c8bb417d863a05f2965c31b24bd493e335924e818b017c06252638312498a7b1c31b1ec5484e2bc92128e4f00f4393516f8a1e45ba74dc3171d3509b613e92cb04d906de2bc81b6a04b0c4c81250338a1240cc2924073894e01ca9dbc2871b0a0a129dac2d90545046607b8118a73715ec9cd5263862a498a9d9c07121550e3616789b880e701cc1c650b18b5a157a774d30702d9343e20890b09a1b34341ca8d0e9dc73b8c1cb8ee8844b08941b853b1894e12fa9d7c3090dc14dee9bd883ca4bb497429353ad8a1245c2170c2e105b20a1a9d5c52920760cda9d4c021002e02ea9d3c847274b063c42f53a38a021b829d0c31706cd4e7e433844710c54e76952816aa737012c88d4b8989da13ac5c44b6389da13ac5b153998b06186a08cc47502314e5e27684eb14214dc69b88984a72b14047ee809924d543862bf90e10c354e4e2bc857d050d4e4618492d2972313bc2758b90a71f3fb4368538d89061ed63da8782844b0144112493189da13ac498538b86121a7c370525f8a12497a9c4c9690316260a903c54f240d406627f841284a704149c341118b06044208cc25302311c1e2a5870682ef142c80c817681a3005400980d0a51716041b750b18b024a2a0a8c15702a242c29c3c50b203205e213bc043255909b613b826ca70b141429253838b0a1a82112c3050096013c1125381a6ea262a9bfc66707a94df627784ed15c94da69b489a2a6f71f1c29353798aaa152c35052df85ea4b7c95b46d583de1a542f986d49f73496417a8fb8a6ef3e341675375930a08fc4c353738a160c5439ec5270e7a05ea459c9a3031a260a452c8b3114a0b3c4615371859e266a9b7c4ef09da13ac5d6536da6da062c0c7898aa6db259c0c68970a367142c18a91b2a6d34da44cf536b85e60bd44e45369847e26723c2c3170f0a45129b3c55d0aa21a9a3abc76d0eae458a9b2c4971fb52ed68b18fc923352e167e486d28d47161c3514b8397062ed45c24b838d2e2e0a9b1c07f0e9e414a95dc0632576022a035c06b02614bee010801725f5))))) (q (q (q (ReplayFast.packedGroup 6 0x30441c086c90d8e1a840308c1106f202340d886cb0d920b7c36382e918320a2461081bf0032010c024855f177e0f545ef90430b36305a1c0c1b105be1b1c17485830b0e4ba460a8c1907d22c74590869b15fd018603087cd20f216641c0442988521dd22ccd079283912a616f82e528250e0635f8c8680c31664a1c8cbb191e41e404686c909be0b94441854b0d6e12342548c2700c22f4c1e78e8e80c3018463e808d006204fc03f871120ae0e141c08597281e32da441c599287232ec83c8c7d0f9a02340d886cb0d9230ac02685ab27e250bc2af9241184e51045e9813f119612cc4414c2b98fa323c34581b105be0ba4144912718251f363e69439228632e23e6c7cd0ace158c9f48c91249e32623e6d0790b3202340d884df05ca4c643fc87f70ffe3fcc82b90d52286320c5dc8c950f9a2f641e790d327ae311a3e6c5930062210c61592052462416c235850d07b213c43e653ff80b600b40a2807ea633164c36486c727fe4c62a21d3d718654c6604685b50c7e493466950798b3250e414c8cbb192e41e45ed803119aa49343358c7323e2002a83cc08d0362137c17283cf21a64f5c6244c2196322c4c34d8afc8fcf010c0abc27d02ae4c640814599a8861f9c2cc845f27fa056c355837909be138c14b84ad097516663f39443287251143518599287202340d88c2121a6055483c85670d722f64a2487f720ae511aa24c63f011a16d2a23c599240a123425c853919a541e6a1c8c2102aa1a8c0468cb9140a12042318c129843023426f82e527ae310426f82e5011a4f5c35190788fcf1f9ca1c941d19791f9ea2394430c7e166404681b121861fdc3ff905721aa1f9c35e8c2121a62f1c878c05b21e1511ea1c9445a3ee323aa21d24d2885434e02183cf21a5510ea1c8cbd0d5650fc3519402a1df01348775441879e0564047543f997a1ae4669495b92b618844a15439879a2e72a16c87f0bda219a5cec1b1011a26920d9c62b0c462e72046c391011a50b4a1c8e6d036650f4a1a940aa87b50f41cd8397191950f65e88393179506ce0468391287239b40d9942d179e322c1d08c9b287750d4653543987222a4ca1681b305be0b94a1b943928760d0ca1ac539286950ee3638ca70cda1bdaa1cc1b1285a50dca1c845d1d5550e6046942d286e50d4a054e178b36385aa1ac6c7286950de0d884e509b210549198412a86b19b437a542da86a02340d9942ca86b02340d9839115265036a068bcf072a2f2aa19c66b068550c69b6897d13f606244cb5071a0e22f441ce8c9a811b019c0465407a802501aa12c1b10f7a361a8f0c4d923c102360218391036202322e3c6690b8d506664e9407991e0e4c65453fd85be13640b5532783620bac16f81b9037e160c11152f58b1242c2951c6c923ee4bd464b51f78d7a1ae463b86a3192947be66686b9199544fe2e886410bf1404635c8bd8984750ac5ed479da1a6057415145478afa4c9a0d9c39121bd06c60d8839121be06c43ce81db03b22f3c64e83a50746326c6428c8a8363151c0ed879d184632740d88c9b18ce075c63c941919a232840d9913a99a31b2c2d386330cca329a615c059027e10b2611d0b10b0e075c0ed8c2318d6318c35f8c70984742c42c385ad0a8e06c4a0c81d703b633446118c2b03b6075c0d890b10b0e16b46688c2309be0b941da8e8fa7ae3102615c0751856308402c913f227647dc6404c2b8d7e30ac91790d50ffe44ec8fb8cca99a33a3c611cca9283e31ea2a3cc230f3a075c0ed8c8b18ee323c85885870a8d308e3ce81d703b616249fa90b10a7b16ac63c93fd193906c63ce81d703b606c42c390b118f2327429e8c8b27ea16ac9fe453d8362161c858879d0a7a327c0ed8c9d18ce194ca0c843903b21b2c363835907aa308c1f183eb0c36086c5f54c238ace00c482d878d0f221eec38d84570102148409984c08a7b076c3ce81b10b0e42c464e8c670ca610e40ec86cb09ca1b2426c85df0a7a104c1ea8c8b07d2246c5cc853fa11219ca29ed4190f3a06c42c390b118ce076c64e81d718f24fd42c687f50ffe43549178081184a04cc0a29011181d06c6a0c81d703b614f40d88cd10b5a42c49fa85610a7e47bc32685b50ff21ffc7f990d5185231dc9178c22a3df323c613803107d201648f7527f98fa31dc6418c0b0c9a4a8a668c1b10bbe14f4a0c879d03ae076c63c8c9d18ce06cc9f74c29806239c20d8c79d03ae33440d8858924fd06ce3ff90d50102051c61e41b199a214f4a0c81d7280e160c0d981b118fe32446368cc327de1fe43ff8ff321aa356c9178081182a5094614540799a21e740eb927fa80e42c636586c906a642c2668c79d03b61b2c3648c9d196a0d4c2d6927e8a7b50643ce81d703b6076436586c90b1a4fd429e8cd1193a32d41a9927f8b06157a668c1db03ae1e74a0c858d27ea076429e8cd108721b2c364858f24fe160c2af835307aa3284493865d194d49fe9f68c7e99a31e7436584e509be136466886530b22319c6398c6d06a6160c3424cd18f3a076c3648c6b193a32d432583530b06480c65b453d8a7a19443268c6a8a7b139421c84d90bbe104c2c686cb0d922dfc1f4853d24fe157c1a983d512352dfe63b8c8f0a8f1afc64a453d89ca10e426c85df0826163429e854500620fa482d878d0f22201438d85f50a8e16445bf8ca32856) (ReplayFast.packedGroup 6 0x48d2003c0070d0a01540888cd1194104463518684800f1a1400386a300aa319a003c6850d46001c2b185df00aa023464591eb17d644ec3fc8ff302222f3c9e9871f011a06c416f8e111946356c607815b04fa118c0b28c25027630f238fc1b105be0b9463c8c3d067a09de19689a2822306c40338a5e800f01543518c8b000e327a053c299068a50a2014c6b91945001e0d8923317d600dc4668c9d18ce001c650808d22761fe47f9923b07c60e043358ca6800f06c40038bcf022207f49198beb006e233464e808d0d8e197c1c083e324761e3439091f317fa09dc22c86f5194d001e4668c9d18ce02343658007227648446504007836248cc5f58037011a1fe43ff8ff30e3e4354014807d03fa001c05348cd8b061b2c36486690b42157c968886b10f6188465048cb908632d2464ccc30d7250ac0054029811a06c48c68883005248f2421c58321611a8e1da90de8d0b015464d85471952210c02a8c9b0a8e32a41a986cb09ca137c26c85870d0a1a8ca0248838d961b1c9cc4843995e210635c87fba85632c23e6c6cb0b4e18ca346c5a70c79055e03181b109b2055a1c0c6cb0d8e4cfa126c3eb125909264a2864b18d9055e7d2935a80c32e945ca892d0b6e157a02ac061286e02340d886cb02ae32343468c0d053a0e04647859327d21f345f49233192219342da87f70ff6415c3b28c65049a43bc13e854b0e2a07f4124822900aa108c31e8c9280ab433c02a81d4849b30e463282df05ca1b1c63b833d04991f9e02f8425219d1f3605283810362055c3468c0d053a0134993827d16fd1a360ab81b105be1364076868d192248cc0b7468d82ae0e046478593011a0184646868d0b0e1f3464b8c95191e03b414c86bf24fd1f360ab838128891a361c08157191e1a348fb8c968d1b1b2c364868d0b56157a346c0610702055c64785630b260234646864d0b6a1fdca1b834b03621b2436388d91082233c2f386ff0d1a17863508c948703055c030808d036215f41c08c8d0d961b24465855f0b36324c2118b10870306c403081570afa486464686cb0d9216dc64c855f0cc2324c21188d082af0184a1b834b011a06c436586c90d8e055c01d83810ad61f342be87e707d22c3c59088cf119a416c2af87890b1a166c2ce85b7163e190c2f08ccd0d5a1bfa3f3c7cd0afa0e040ab8061286e02340d8941b0d961b243638caf177e120457f8b2911aa17b42af85b7164d1f361c0815700760184a1b808d03621b1c3e685870fce164c3488caf09022ca458e85ed21c51a467388fdf0d211f9e6548cb907d2120458e47cd87020184a1b81b10d961b243f3884319520fa44678b1f0c861f32421c7e707020184a1b81b110860fa43268b1e9087164c1c0815700c2023436486c718d2193c42147e7870215ac0ab803b00c2023436486c70c7e220c2c985b521c61fe42408ff31ce21f9a441c63f070215ac0ab803b00c250dc1bc808d03621b2c3648ca907d22c3c467905b07aa1e340218805037a07f488487cda11232da1c0c15700c250dc04686cb0d921b1c1c08cab0b06184c31f87cd1952164c421d0e309021f9e3508cae8703055c0309437011a06c48a187e7108610842b78481162623544418cb516360e02441c1b10d961b2436392330b062fbc2af85b70c25210e0d883eb163a12046618883205a32e23f3c061286e450c0ab81b10b261f9c1f5827b163a194c2408c708fcf055c8a1859301da02340d882df0d8e0ba421084810d722ca487186970c7e2c045fb829905111a462c9864d218510860d88cc324662fd21c0c08d03621f9c9198bd500b600c48f6884282af06c41c0829d00c250dc1bc808d0d8e108465781570d222fb458683d511912c360d8829d195e1b1c5ef8b0d19552f7e2be86cb0d8e1f34309469183620a740308caf0ade50dc04686cb0d921b1c9198cab18d21a442be8a4f177e2f7c46c859897bf1b2c3648cb3281216dc2af869511a92efe36388c996261a5458c469186f20d2c3638ca907aa164c3278b1311922c6458785b50d22179c7bd415788420e04030815718d12c361f78aff96421a5458e4157809a06c40ab8061286e2bfc0d8829d011a137c1728b0d19520f4c73a93d7187d2c3663d8cab05be0b94363859327de193c3fd8765067a30fc126c32d161a2c242f9824c977300dca084aff83620a7465786cb0d8e160c30990ef18f61f3435f8ca88f9b199c659442187020184a1b842107d20fac3e68aff163715f404681b10d961b242cc83d311952bfe0d8857d053a023436586c90d8e1f9c9198cc317aa15bc02d803100fa1c4c7f98801242a33042cd855f0d2a23623f3c57d011a1b2c3638bbb17e200c4309865b242a2fca3e6c3eb07d206c414e87cd0fce06c414e923318fe4fb465a47e797ce2fd435f8bee8f9b06c414e806106f2023436390ef04fa160c66187cd1841108603094370362108458e47cd8fce0f52210c061286e06c43638b210d2a0e040d88061286e1b1c59084f3011a0a743658bb90f9a32e42c98421198648cc2c1861317ea18fc13d44218ace164c32685b50ff21fdc7f990571ce24f740008421083e0e142358e151f5d220e665842316351f360d888cf0d961b242be85998b42157a1c0c061286e06c4608859907022c740d886c716421a8c835459983620fa41f58c1524662f7a1c0c061286e)) (q (ReplayFast.packedGroup 6 0x232e29b855b0aae249c27d8a57119618cc49086211c95295e493855b0aae0d4c31989210c423902465c537124e0d541ab8a571196139a49fc53706a60d541ab8c4d1c8a394449f84fb09ce295e28d8942927f0d4c7228c4d0ab6155c012801f06aa15741ab84b5095e13ec27386b70a36399c31981311cc23784211922c8d2313ec298893f1ca20d4c72286910d9a14dc2ab8551004a007c1aa855d06ae139c28c851b128612d435b86a10262399c7328de109221a544a64943924222bc21284231efd24fe348876291ab13dc8ed48d18ba23fc2348c5310a6e1b342a883530aba0d440038c39189a30f46188c3f0d223114211893f0d42233634a8c468d2300f4330865d18821a4462145318a6e14c443148cb9242156c2ab88cc8a63156c2ab845908be232c49c892d09f614c4466c6330c423112465c6cd08b2156c2a8845f0c26232c1a885f30bda23a44a2830b09f614c41758007043d14c622f855b0aae18cc1a9801f06aa0d5c011853109ce3914730851b085e034c6c148cb9cba310c298453791a214dc1a98c3d072a0e4c4668c408a6f1d8c465453186aa0d5c298853709cd232e46587bc91a30d4461c87631c7112862508764919b0e442ab855106a6234471d88cd1c8923464688391072e235467d85510aae07842e448d591a20e5c1c885570aa217242e1866d03c233d2468c3910aae15441a88e391c66233633685c291970d4c1a88e3907263912464c5570aa2170a441c3a31a4d210e128830522cd20067c28f628f7b1a1461f87631ca11e7619481828ecb155c2ae86b68ec714d42978fb08e3f0c5c19946a38a0e14144a146858a7214b42998c4d1f61035692080d486d312041b445cf8ada4d8a149c2930b9d190e2a585530c2d16ae0338b3c8b4b015c1d2807c8ae301642b8459b80b600bc84145998ad216d22b8c02f027e01fa2a3c3011cb514f617d85ef09de1b4a0bac3eb02e9118e2b58bb8834315c4131832d0ec60682210c56d27c91066049833d06061bd21f6c5690f25092e2e990970c2506c601e8800822313e49e6408d9b2a01560038c85022201540468ca88223001c1e38a92811b023402a8c7b2286507a046c055000e4fd40d88d8b04fe16ac0469075284a001a046c00727ea168402a81b11b0e1ef4654405580aa001c1e48b9c80ab001c02a808d25ea001c9fa85a11939023608881b1000e162404690ef1b1609fc02a843927ea16341a8824b1946303c2b290730ffe43548fa82971849092e97a8006822306c40038d8b011a09fc02a8bcf17b2151c0888bd2811b015400393f50b4216b429e40558496001c9fa85ab0d960d4436485892112168420c8055011a333435e8c80811b015487a8439000e02340d8842307da4854591829d2842343c339405580aa06c465a8cb72466410c5f744198362001c2c490ef1b1609fc12586cb06a21b2484493f50b42106402a81b1196a32dc6098c412466050452b8bee8833092c00393f50b561b2c1a886c90b1242248f783ed80b6015482187710aca1082125c6cb000e0d44364858921124fd42d080550362361c5ea8bd317ae43d42118a210c1a1fca0abc4250846300a044d4031979018637984be80ab001c3f981b11b0e139426c85df087202e420c400780aa42c42b080750b5a02242a38061000e02340ab8c8f00620fa482d87910e3640042538c2700b201ec09d8c4082af01548588587036239bc114808900c2001c21c9437011a1b1c0ab824b18e21ae4a158c72849730a43c8871b0f1a1d941f480310c9a092c590808124520e060c793c882af4a8c02a408982ae01542a380891969055e4218054811342c42c388c880ab018403b8007087250dc02a808d0362322c04483d502ae327c9198beb07d62c3a0abc05519160224003843900c201dc1ea9437011a06c4053c3e9161d02260308055191600c40038439286e02340d8857d0702327c2b583e920b61e34402808903fa029c65083ed0c7e417a053c643221102262be81b10d961b246f780190b3101860038439286e015404681b10d961b24044857d0a8e322c5e780432642029c1c08c9f07d20fb4650806102ae088a1f6c6cb0d92166c2af89390cc2329a1c0c0550a8e001c21c94370702199c65340a780aa02242a38c67000e10e4a1b863f0ca20e0464f408980aa02240538bce8447109c5fe40a780aa06c40038c8b193a0fb464f8c6707d210e4a1b82df05ca029c63c82231879029e02a80a687db01546458007087250dc04681b12466220c5f58c6703fa00dc1f58d5d0f1a3fcc39087f923e62ff41bf913b194102260038439286e06c4044846307da2f545e59233070216945dd863f0b1e09ea2d2c353000e10e4a1b81b10d961b2491985830702157c31f858d0b4a09ec5f944639196022604483ed808606c417282e900d20ef40e4879d011d088e19e832d1611022604483530d961b245e98bd70b4a157c2c38bd902231ae46114089800e02245e583e90c86187c2ef8439286e06c43398b1e8113001c321861f0bbe10e4a1b808d0362010c2318673022201a4321861f06a60bac16f82e509b2088c044823d1cdd022604c8089004e03d40b542238bbe0bac16f822317d20fb41038b4a88c702340038439286e190c30f85df08723194339811187d20ef45cc4007800e1a1402a8111193a0154a1d416580ca) (q (ReplayFast.packedGroup 6 0x9400f8131112e12042ab855d0d6e222c4618006911722b4445810b0d623822461c23510ee146c0c4884a912f08d443b851b0a32120421a8897000d2296279846b01de45da240c435046a21dc24088a5123224a418b84af12ae257c28786b1228a20e441e8fe90e8a3eb46f781051186146c92948a5846a21dc27d92d1004643f418786ed068e4a62240c435046a21dc1c8887f22f22efa21ac23510ee12c48dd9367114a12046a984351232255c4af884d121510d621a88a5846a21dc8dd84b50962243449188fb124a2136358850f1d3510d611a887723764d9c27d8481086a14b4146c28d1771120611a887709f64b441a983510cc21d8c16f8fdf02b205aa21ac23510ee46ec9b3835306a2120478f8f5307263ce211ac8dd0c3e243c11a850910ce217c2768f6c846b08d47e183012356213211ac55b0aae18f4968843506462374012801900460c048228fd90cba06fc05d92992222134c26c8185020608d413741bf8646154400c8f8b03e2087c94482b7037d10d64878509086a2374968861f1e4230fc65d83011a2622941b38311063a0c6c19e88a703e20a4a452cd13114a148a15cc2b91d41243e46e88a190ce10f4435432f865e498a443cf111e520e5c69d46d186a60d442238ecd1d8a0e54764443591ba4b44332865f114210e430f8509086a2c9c7ca4435910e1b44284888711ba4b44332865f114210e430f93a106ce149c48788ad05a61f843f18f850f5e1b9448883d9086a10c437e80bd091e4b6448a506b89a612b2443c88705fa41aa40ac2fd1029221e30f88dd087241e49688665110e197c450836706223ff283cc88711ba4b44332865f114210e430f90790a120d9c293831d0fc222b47c287dd23ae245283cc61f25a2237421c86650cbe221c9d088a185a2344a443d2d10cbe199430f88a120f24e94443888aa0f30c04835d2d10cca156c2ab8e5b0c79228696886650da2224e15c80928da34b4432f866511ba0b4421c8dc523ae21bc43f88730da2219a443c509062e1ba444382d11141221e44388371f1a43b44494fc38ab6155c31e4e758a8e18f246ec8dd07c64b4431f835306aa0d4473a84ff1f86406420a865d1e223ca47a2906b0b26159c77d8083246639ac01881d91a753f0e96888dd0c3e156c2ab86650cbe18f4168854710fe21ac42f84ef0a0e3db618b8b270dd123ae69288eb1a5d3d7617f8fc29eb708140d04efb8ace00f473548dd86aa0d4421c901911ba4b4430685df08722c8c43f8efb106e3e3427786d305f6214277dc61f1f2a212a5c2c2fb14af2e147ca48dd88724b4459185df0c1a19748228a5710fe13bc46e86d294af4b4432e9045104a3e1430f85090dd20c5c42f48dd85ea0bec46e496592ca295c7ae86bb1de9295e35c86bf1df5259677c8f6d0d7a3d6a49ec48114ad23ae1ca8d4291c73d34467c8e312ca23ac2f8893c918b2314467903f11b1417e2ab855106a6007c00c835120bd41d602a821ea0e70c74819506b86a60d447888f29072a3d1282fc5c525193fc616386d29fbf50349f54fb79f1a1b3a452c7e10fc63e147c68f9511493e2e02a82eb05be087a6e2cdc510bd3dfe17a919a9ef7498c7c591e49e6321ec222886a9e43212c0c588469dc7094497b4edf90f611344314e8f86a60d447478d31072a34661ce8d189d1f0d4c1a88efd11063c8273ac35506a2198c32d90189bdf2284931895e9b8b06344254d95a0760cca6c7c43d0a4d362e79887e29b0f1f842944d278c120b42689c4ef09da24f2686c5070a1622d2668d0f91fb5332e27f8fb086830ac41a04cbb8dde354c2a8855d233246da659c5510aba1a82642c0551b1d320e34c8fae9903008c61cc501061e0b441a38c3898ff16bc3624b2389fa2c8a61cc60b24d530ae1878501184f008c9354c1398263b8c689441b86aa0d44306841a8ec307bc06187609847147c5df4c218d5640aa60dc43f230130663059276982f0af40494c03862e300a60ac30f02dd2056158881492030bf44804c139a1a0e741d18ede98230e5c67b4c0d8d2a2fda601c2f1265e4cc25fbc2f522b92f9e17c8fb721d92efe36385011f61241612882b52251120634a8480920309441588288919710f481f428d851a3ec2240c69712010a3617482df00aa1204146890500aa31841a88c991196306a482c05518c20d4c65382e506a205640a7815b2816321c626826327ae12cc482428d851a056c1434481977e009400c83511932120460d81030d2a1b1c16f805505d20a1c15988d8977f0d4464c856f177e2f9c1c88bde97cf0d4464c805518c200f46e281b0929b155c2ae894d0d6e508a482c5570aba1adca11890497bf0d4c6538351003e0064045940a977f015463080250032096c133810318352ee61aa835719a6139a20dc4ff0172106a5cec7e316ff3e348764b27a062148a591c35506a245aa588c4f90d8e0d541ab8b10963f3dcc30a48e391c624e42f988e891c717b42f788e2963b1b1c37b4b1b840a4912588c51b09cd2c3e19491cc961308245844b0d885e251244bc897122a062445e4b0987de238a57fc2050c8a23a252fd0e70909295e4ab8699121524fe2058fdc9197120413389008d231a5472c45318d9a1bd2003c4fb0d9a14c4348893f1196154401280190aba0d443b184b505d20b7c00386a10dee05ac08182b1050d) (ReplayFast.packedGroup 6 0x21dc384886709da106420d887b01aa08d428485270fc23e143d7916310aa426c05e914f10d506fe0df8bbf0e12106c1248467094211320dfc6650e12106c2ad85510c2606fc42a887b285a106412482350c46119c7a341bf81aa0bfc0df47099ee60352332c41b10f603541248877046a007c0118f3110d6034c84d88550cca18946d3846709fe02e47f241bf837e3a821aac31f06a91b4e28491628da30c6c9ec441b8836128688c80d4883732ec12488770832142436880d50e2e106c68984a10a4d1b4606a8717049221dc65d8f2123ae106c3518d130832148c250c7e31f1a21fc7ed88588833035412488771ee622821aac2b12055035618083550a02309c18083550a0203543709367049232ec18f82b10831035606a893f06ab09241aa91a301aa009400c80230982116c05d91110e2e040a1aac24906aa2144124887701aa10e48d18f210a521f8c7c686d109422362368c53d05f63b644a944a184921bd460b85510aba1a842ad8615046a00640e0893d1ed23b7475a8aff1ec90d5637a9044844740c436f415786361dda06ad1a302ae03541aa8222889b092443b8f210a3a3cc411a887b10d621cc310876508990d5612488771e42332c28e84ba8447088c43d824910ee055c9e1835506a240642ef80d51996140c2504435886a22b4725842f1af910d611a88ad084610946bf42238c7e092443b8f3102ae035466581570c7e088c11a855b0aa20d541a884d30826185482f8e4b086a00941908f8104bd19be7f990d88447088c431444d8d623d3a111c2230cde23242268e8e8cdf055c00f91211f6511361248877088211344a2422382ae088c43144a190a221fc17d84ef051b1c24369422386aa0d4480c830109fe092443b801f02d64484111824d888221aa111c35306a23a3c333888682af092443b824d273e09342ab855102ae172415b8351051a088c78483531e46055c12681e11a660e5c1808e49067a0c8c50342238ab61544111861682af156c2a884a102ae185a250c28d049a08d41a983511e463d1c7848f3d072a055c7f18ece851b234414685df046a1284327909e8943235c468824d046a177c467866f09423a3c146824910ee24e4368890f03b2020a46bc8d1046a177c467866f051a154400c81bd0106243c84f88d68cdf1bbc33748cf91a2055c46748d18aa209342ab85c90db30adc8c5428d849a055c11a8f3f06a23c1c1468ecc8943238448d85f1124d0a363228939124e0d6c4a9424d8aa20d4c00c8351049a23441ea828d010607640de428d8ab61544146861711c60b44468828d049a08d425086d91e7e2444474862111c924461028ecc8db31284146824d046a1b64768890f840a193c47446d989420d4c1a888d107aa0a34126864111d208241028d631d9243345868d9a8943156c2a8828d0c2e09344688f3d11c603544878f490db23ec44888eed0d7a1284005491191c61b642a883030aba44040b548e3851a093412486f511c5243e35f86b91dda243614c800a91c7156c2a8861711c5234600c802301760f4c2ad8551051a185c1268391049221dc11a835306a230ac4678f231e8e3c246b58d330b2e00dc433885110fe41f4283903e851b092443b824d06a60d4465d88d107aa170414648d58ad647aa468c3d302ad23161188292851b1424462424d8492228443b42239976186a0abc2350ab6154433b86730dde186a06ac4df09b2155c06a8157079a50d446a87ed0519055e06a82df05ca1b1c2ad855102ae09341f180d505be0b941a9801906a224344688391044523461f18055046a0d444688c9318ca314c6478641040a23a422d88e091a3015411a835311a2243c6508c550c82163c77d48d18ad6015465b8c5718d6191486c820511a1243e2b58055046a007c2c9890f189e31bc01e86411cd5243e2b5864f1df639ac02a803100762f0c9a28c06921b015411a835306a231b464f8cc118b2324465a86490b2e00f42b983951cd5093612684d91fc9235616f82e50cda0d0a126c019004602ea111cfdf27ce0cf20abd4330c29035626c86c7049221dc11a835306aa0d4412684130bbe055c6568c9b01aa2ffc217894911ca1424277919681ab055c1268353193608d4656859706a2323402a80830d8e156c2a884d906aa104c30a863f07c60b7c2ab855d0046035472d86671952501c77d415785be137c172801f004621ac0ab80d303060a5c19e4157846a055c111424d846a0d4c363824910ee156c2a8801906a2008c30d80bb11aa327c6608c9119562fc4211824c91ab006401180bb00aa1b1c1a888d5121a020c6468b0917d9243621e886692170154041820518d123564a4892d0be62392124c2350ab615441a98cc70de61bc429a852f0a72242c30a88d5119e3ec464f8cc11956108c124490b85fe331c29785350de21bcc2ad855112163dcc309490b9f6223d6175907491bb0e641d28d16918708d41a98f551ed6108c79d48ad846a0d4c71d8d7b084e3902111c23506a632841118c9a912f50f464d8bcf0742322a445cb1f0c25199642a80c3109510d6311862111e908d62ad855725a208d443b84350de639d2240cfc9059d10d611a887709f610d47d884810d9a1994659828c8ccb08d443b84fb05be05b402a82eb25a2006401186650cba087c46a80ba886b10d4423823510ee10d4297851b0a32)))) (q (q (ReplayFast.packedGroup 6 0x19ee02a858301060fa450045838c9e15ac01e82051bd5154602a86c71956316465a8653007a15cc1cf85510b06430c3fc901b249606922c1c591121915460038cb500aa1b2c364858b198615442b0c58d0abd154602a8c590ae600f486187f91fe6406c0d8869903490186003808900aa1b2c17586c905be137c17285a103be0a5c14c855f0b96487c86585610af61984336821f00c215442c193d718860154618820515e5160e03684d909ca104c33d8583287a1a8e86f8c8a8cf7001c26c84e508261b24365855f0ac20a643518cab195e32c433d8cad00aa020c0ca83490ba2165437f874d16351a8e1c983a100da160c86f8bce8b070b7c26c8b3d219a05ba2aec20717c5154602a8c69189e31bc6368c6518e231cc0ca803d0ba20fa41a485950cf61f5480e92dd06d20e8460485ab1789018600380890b42077c90f85cb0cda136427286c90d96157c2bd84130cc2437c0308c6918de319c2a88c6d18ca108c1f48b9480c316840ef80890b960bac33082e5047a437c2ae805505be487c10f93691b8201820d9c1b316ba2d6a2abc05518b60814660455198ca0e4c63440898aa232f404481df0112437c6538551197a155c2d08eaf1ede502a2abc557091a50bca1145578aae437c044855d89be138c14b82990959156e01e8ff3203606c434d81a48aaf154465e808903be2c522a8c089053215445ee8cd521be329c63a8007073a164c02a8c610b5e1b242ab8599287e19243278ccf24aa33222abc39d00aa318402d802f21e51546044854182ba147e0ee8090811302246538e9f0a3e32f425294028a3f022465385ad0aa20b94174854100e60a8a044c0070112321c02a8c610d960bac36482df05d2147c65e85a10abe15e42bd85772726334ca058cc918ea087c13182051671147e643805518c202245ee802f073a15a42ab8c2f0ae21c4c80d851f0349155e15094028aa30154630808917ba00bc36586c909be0b9403681c700ea01c40e981cd030e329c9208551197a0e742c9925b15ee2ad4250907c8aa3321c02a8c6101120b7c17485790af64e4c669940b04c62bf2044cc870112154402a82df0d8e0ba429b8cd3050e07848348b048a6f1b2436385368aa3015463086c90d8e096c131931d19a514de2bc86a08113321c044851f80aa3184363825b04c61a946694089997a02240e48ca70b260154630856918ea1b1c28f90dd193200f41ca81a50ea6406c80e87f920b616d43fa83e30c7e43fc664451f997a321c35f8cd2829b0104032814d0115116e36386a5188e0d5e5d08b7916f50d4e1019224849b09346ee8cef026e36e2126cdb519c204d4674423581aa294c1548a5081ab0aac1568afa804b001c2c19202803f005c863401981fa459a003c0250032048400c80d5000e0d5c1a986ab004a41ac7d24007800e007c2ad823508b61284490824d11f912867b18f871d45116e00f88f1049a23b211ac007003e1d9418b823510ee156c22d8923124223ec27582f1206646cc21393be88b709340e188c6849b08d443b87650ab60bc412693be800f009400f8765062e08d443b80070ab6006445788b909d64f6c92f87e10d563e1409088b508823d8c453835111560bc49df4351856a3832012c02501ab08d443b8765000e34348b8883d0f8e007c18b855b24be14a42778439273e3b7c591887e804b1ac411a88770eca156c9e4895f000e308a011c2a505cd007e06a80070ab6007c01180d3004a21aa06ac0d5046a21dc0038d0d0ab6006421c845b0a6e149c3f08f850966128443940d586a214dc11a887709d6035437d8007003212cc4a6851f199514de11a893110ed12863b2823510ee001c686917286a31d9418b823510ee156c00c84b324ce40cc3f08f85046a21dc3b280071a1a45cc4ad42358aae157400c84b10d6e1284003855b046a0d4c29b87bd115e24943588f8f1242250c2138f3484930c9c08e82b52055001e00391d7096e00642a891b702b20c3c28091b9000e0d4c1a893671aa61b84124866b26fd154600380d50ab600642a8855d0df21a8473289051279001e2ad84a1000e2c4429b89288ab700642ad8f9110de156c00c84b110e61a8c28b8765062a156c2508a07003246ec23586b1228a3a6c41c8fe909260dec47e46a38ab600648dd84b10eca22e445e884d11551a163588e9a8ab721dc3b2831701aa371400c91d710e61a8c43786b1228a3a6c41b88591f1a46e492c887e894312d400c441d84a2107221ac7c30f5110a6287846b09d6148c3f08f850f921b9c372849305a610a2012c23508690066012887700321a1429b85570aba211c431886b095e1adc43986b125c2230c42587631622128200cc02510ee13ec06a801f0032217c42381891096146c5888fb110fe0b7c0b580ed10a2022c2ad886290a3035442f8317095e21bc3bb88728ab7156c29c8bde8eef1a54279916e804b035442f8023003e1ddc42393c910fe2efc42888730a3a034c425886b061e0c5c1568353004a21bc12f84eb067246cc819887b085e32044568e270cd64b4a428c3170d62497c275886e8eef03549d3476581aa217a384c2f1054e0cca332c62b2065184e59391628ab70d4c1a88896894308d41a980070f7a30f462284231291113626c84df0a75106e34a916e8833146c27d853a8493035437d41bf8922386a06ac1bf0492) (ReplayFast.packedGroup 6 0x15462b8c7d05be0ba40f58073050e32e41318afd02a2437c7ef415198d6015462b815115e20814101815480e7437c02a81eb18fa31ac16f82e500e6310419e832d160d01ce2c68fde80c341843478e8a805302240308073005212445e9815d0922147c5e9449198d6015462b802f249a14e431f866b214232d419582050ada4f820aacbef04f232d2014c2990a82437c0148bdb0b46137c1728557178100a686f8541053200a40aa82e509be155a0aac08900e60a642d2848d189230f42488539183a055425f45a5811201cc14c8055249a30c46248c3d0c7e16442cc90e5240900a61ce940d194a163401445a3a81a1634808459ba57a05b22c6c6c90d8e4e0a2abc29727ad01ce03080730aad15769bb877c8aaf155c26f82e5052e510a2add4012831155e86f854998d631a41cc8c668a7f01546188c4518823a9c5f0407380e614fc02293e68a7f01cc0a880610112015486f85490aae156c0418fbf18ae31645e18c55074a2d1c2b187930ce61fdc82b87e70a7d156e2ad90710ad215743fc87f72036415c3ef8001005e2f445e78771219e2ef45eb455d8aba32ac64d864f0ac3164c2cc455d8ca60fb42cc86af053232922adcca9196a2f4c64e856d0736166a2abc54902a21b2c363858104f2185430d865d0aae32a45e98bef193a410c65b4557800e155c31f86c920e22bcc5a286050b1a07142cc8b2d0ff218ac80d8cc517e5155e02a855a8a93054402a86cb0d8e15242c082790c2a18fc32e85570ab7020c5e18c5517c6410c62d455784062fbc5dd8fff17d5152602a838b09c6152462c8cb5193e15463298ffe8a93138c0ca804b00aa08143288c5718aa158c02d87710e46155c212853f97f61b2c2d3823b0c79138e02a8bc3040a2f521c5c90b1955065602a81950aba31620cac20504062fc20a8c05505d60b7c10e827911e901ce0308055032a315c6548c8f0ae601cc0fe856117a60e842cd90df193901ce0308195191e32a41c5808909be0b94363853f07260e8464e8bd300d2057427185490aa2054403981832575054627284d90d8e1c1c0a884148aa332dc6548c01084e08ac4e945498cba3f5a271c2eb05ca1524271823c8a9316b4406453f80c206546478ca90716022436584df05ca1b1c6208a07255e14fc31f864b0c2a3f3c65b453f85ca137c62093d724b6015462b817517de00f42a88cb70a7e15241f1866f0f71154632e8a0a8a9314fc1f18457242e14849d88c9c8a7f1b1c38390cd00e62f4c90a8c9c832b0e2c04480550d961b1c0ca8083191a00f42b984e3195a163c324853f0a9244ec77d87f907c6406c30d81a50afe2e846574549a8021b2436388410ab632ba29fc0550106323401e82eb05be07f410e87df20361fe489d83a30a922f420cac38b011214fc2a8819509c719743e64151800e00fc17484e3013205440454195873e06542d2803f09be0b942d18c44832b06542c7839f0ca6015413d8be3007e015426f82e51862168e92d8e8727ad156e2bf86a0832b163c1cf85670ca61b2c26f82e50d8e05d477d859907c61fe43fb901b248a07f430d857f0b46205c92d8c47007a406c0d28ff3036206541a486c70ab61a4c5cf86270dfd168e2b3803d203606947f981b10d322fd22a8c089071614fc1cf865300aa0bac27282df09b21b1c2a88415043a186432e85a3006216942c7921504f6437c5f545a580aa316c0ba8bf28b47168c5eb455181120e2c29f839f0ca61b2c2a885a320922f5a2d1c055178600f42b386cb0d8e163c89d8efb0ff20f8c7f9901b036249140d281fd0c3615fc34c8bd88aa302241c5853f073e194c02a84e509be136427180310aa2168c32e8c5b227648543ff912f21aa16b403e805900e6307a2d1c39f14151546044839f0ca6282c00386531ffe00c41cf85670cba154489d87f90ffe3fcc80d90d5036206942d2808100fa03bc02c90df17fa30946078099008e037a2a8d0df194114fe02a8c530a7e080c5f485510a922f2a2a8c05518a6194c2a8453f80aa314c329853f179615467ff86a28a7f0bac16f80550aa214fa2b0c2eb05be01542a8c21d0a9300fc9f3453f8ca614fc5e5854921be50022a4c1dd15e514fe02a8c53074a00bc5a387df0cba406c64987f90b1e16621c5c06100aa0bac27282df09b21b1c10f84130aa2314c6478c91032a15b4102838b16922d0c46f8af30bce07745e58299005e325c3ef85910d5a15221c5c53f0a96323c64683a528020e2c5e5453f991e1b24363853f0ac2178229fc007191e01546298c91040a323432982eb05be087c36586c90a7e2d1a2b0d40128561ae464b455189b21394209806100aa154433d858b0ac21d8c2d18083195e160c42094008b47001c3b1864f00aa1b2c36483e9073e2e642c1867318ba157c2d186b918bd1d8e003805505d60b7c10f86cb0d92315c654820507d219445a18b4b072619cca13855e8ac3001c36586c90ac119ee030855109b21394209805505d60b7c10f87630cf616443b287bd07d22d0c102829918bd1ef614c8cb08ecb0e7c3fd94008ec71a2c02a82eb05be087c03082a509be0b9462b8ca9040a0fa43288b4316960e4c33986c5193a187c7428819030a3e147ca8abe8cf71364272841300aa0bac16f821f0cf60e7ca0083a317a201a40ae876307de2fb401f81dd011d1d8e48581dd15e9)) (q (ReplayFast.packedGroup 6 0x8fc3c0421380aa084a1b6c4ff06d923662849172834301540d0436980760da246bc563227d220e1cf888291a3015474b47e780aa3a2239bc0551b210596020816489230f4c24845ab83ba16aa133c3990fcd069e13381a682fb145c0be45b980aa382a201c4030b710ee61dc8736841b0bdc106478186261e02112d28b0449168e18385a2919f06349b942c9831a46ca105c2c90415036e18d91b0806b00d406d41b78aee06da464c31f1ff5088614e8220918f0b9c3bd48c3a2da1f8245ec1f1268d22e66ca8524916b1b1c9a148af89ea4d3a456d22b04563e52455c0352096414a31cc2430c723e5a453c30d18310e2e212838a914306249134887831a13bc44388979fda4e12443c4ef256d21fe28585fe90f73e348d648778a1613bc29246e98a121ba2439c501182921be73f8ebd04063592435c14319b5219e18b8863a1da3e9c38446e58dca0cda012c32503e208f418582ed04ae0964012885f815e02cc0134859887e445242ac97f088a25da3b3c52110aa1d9c54d4855888a112c54a4851932210f44c7484b946610f451042eb80aa0bac47a821d0cba155a423c323234d0a2612882b5051121063089282901b13cc37e47fb87e6133c24247f5865242b23e6cb271ec51a7e2f9869e8f7b0ca400347b986b613c4245479985e24eea3b2c2ad23c91d8e11f88268e771214076927a87ef13c41ad83f68e4f1a648b74723a1da3fb436f407385f617cc03946a3860213ec14f86a302d51bfe28285fe890f1a6424346e5a0761492359c41f08461bf441b86e48d474f54335926e8d3f0bd48ab83348d271844940468da1ce121a012c1f11f7a009410e414b82961cec19940078a3642b40038182829305240bc4689855a0bd40c48f7a8cf74ee47514219862e497a030c3a100c1084e109821905d901e602b814700f119be0368f608157081c055466b8132011c0034615830a0b640b6460589f2146c187816b053e477c85681830132001a0d8c0391fe6406c91f81b080ff04dc03f424f80de403a070c0e1049e1ccc08945ff89d614921b6c36d016a10522fdc46b0a0a12522e3c5770b8d179e0258d0f06ee17862c286e08b73175404e83e081bf0e6c0404007800e037a2d2c0072541168e003939c8b23001c9c5458d800e4a92091c0070245046e003811a8adb001c9a8455f800e4a6a2adc0070d110cee003833a8aaf001c8894549800e480a2a0c00722a114fe00385fe8a6f001c93a412b800e04aa28fc0070bf51396003860489c7001c34f41f3800e07ca26fc0070abd009e003802689530e8496e445ba016154c1f0438b873240e43f3428d80d21e620d0c04d1b2106560a786b2811313bc284925f0a4a0b1c9c7407389de14241464029a1be022422d8089034200a403990df0b5e015416f84df05ca0ba4033819502b2054c14293d7071630c461a8c050952098485284e2832b019c04481a1005201cc2d784df05ca06549eb838b257a12a629f8c3287170684272419589ca4fc486f819523c200fc7434195832a137c172925b27f6311426f82e524b619241c584a918790e2e02a8599071512a626f82e524b61fdc82b8fa917f10e2e62886bd18bd02260d08089005201cc16f82e5095250542d790df0ab65024022838b09cb1b2c34644a980e6437c83880890a7200a425441a1811200a403990df05be0b940d084e5282a41c2272c1a121be116e03985af005201540f586c716320224a04863f05be0b9419e90a1160e116c52a82ad18a231e47ff8bc688b70c5c2588b13162a4c7c92c41a1811200a4039805505be137c17282e900ce50740d09121050a13940a993d708b513960e18090834316bc86f855b008a50240d0823b0717457c33941a1a1be139417285af0ab643742a494090c7e0154175823d0cba147c1cc8c7b010632bc1c581a08a3f015463c8c5519463d6c64f44e5987a0e6461f44e389be0b9492d8b77187a31142178bf8850f11ac132c4f322ed06562c8858f199901fe017805900fd029e023872680e701cc014808900aa1b2c17584e50d920b7c26c86c7032a0a1c98e94352812199c10f85410a3e138c29b82650e62104c053808318f6098c65740a7814e155c1d08c7704c632522abc6c716322bcc34b82051985029e02a8c5318b20e84053453780aa0bac16f821f15fa2bc41c583a1073614dc1028c53220a315229bcc91220a327a28fc51f178a14dc6344541800e4afa29bcafd07420e6c632910518cd138e02a8bc71786138c90d8bd8850f015416f82e9050d0656039802900aa0b7c1748195050f14dc1434195800e0224014807305ca0b7c19e86cb0d9213640ca8065163a155c2af85bd0a81155e26c82df00ca16e42a0d02902d506560ca857b008a446a0cac5a1000e02240148541286a0b9416f833d163a199c26c84e50826198436386c900aa0bac10f90bf0df21b2c174855f0b7a0a8c03391e70d561adc11e84b1219a06545318b41167e2cdc1568d6e8a830b9416f833d00aa0bac27286c909b21b1c12d931d04ca1cc4a1a8b1d0cce087c2098ee9000e09940ac80410d961b2495f808e8a3f01546318c4f04c631c2132c0550a3e314462e8265180d147e836826304ce302a0aac57702a9065602a8195189e2f941048c6c8923019c0f0902882ab199c30a407380524ff4039815900820546033808a80e7) (q (ReplayFast.packedGroup 6 0x393c03080a7877e390a030c5b91c3200ac6dd85a100c20f4c8658e6280c3000471b8393248d00ae05380ab1c9e000471b8031074200ac6ef805900c23864527829d1c5a398c09f856f00f61c4c7f9905b07d20fac00592431aad01860558e4f0056377c02c80011c6e0e8401885a100fa1c4c7f984a90016487c733402b805612342d0807100c24004721406180e2068470c80e3000238dc0558e4f074200c402d80611aae011c03e8713029e135a06fc0011c6e19a47108b1b001502ae755866d1ccd029e2488cf88057000471b849119f200ac0538e4f07422692053c0a71b0200ac2488cf90c8e16842e3800b1c42000471b8397006228e438987112036415c58d8fa91c323a0c72f40a78056124467c85a1000238dc036837f0342388472f8e19011a393c75485c71c86002c1cb805b0b2e2c6c82c8384811b0dfc72f80011c6e00c41d092150c8d00ae01580518776390a016d0151ccd00ae2488cf900b60e440008e37005601b41bf81a11c42397c70c85970ae60e1401a87951aae3fcc80d80a6805712441c883cd1b0233e402d80011c6e00c4727842521ae01f2000c00100a200b401583c919f100ae000802b00a31cc472a402b805a0f040158e4f01561fcc70c402b80a2390c016839100020dac0468e4f01563864015808100da01c47168d811bbe099c83d922e8157014472185511c4102361e0802c80ff377c3358d80805738840288e43000216240408e2d00fe397c0468d57005647c400585490d7e398c8c891c30d06084c306823901b10236721808d1bbe04fc2c9802d07220f046878e4f001644f406f408d8002013c0718027029e18743f9408183ae43ba03fc05b005a0f0472787712086158c1a94051875e00b60008d851cc61afc0cf8e2d000236147318565009e00b402881dd1c4233e4017870322be0f8c00584210c9e08143a8901b100a1fe42fc85450b69014601681dd00fe33e2016c02d19f2014403fc39d0c8d01460008d851cc6013c0ad87032236457c589854b0a9a130427b86950d322c642c88afc805b16ac000ce2100fe38642c4906319f202ac72a8dbb005a0144005800123e2390a000c0ab1caa066c72f858f00a2002c3278563000236046dd85ad051a02342da8e4f0ffe4354040419b80a2002c0558e5500fe38640008d811b760dfc0eb8e2d0336390c1d78e8483370e742c9913d27fd02361d6828e80a301fc70c80011b0202ac72a80511cbe0dfc11d85a70ba6075c71692370d7e399c1388e6280a302ac72a8dbb005a01fc70c80511c9e0e9490a94171c850146028920081030e948fa80811bbe051414b8e2c80ff00046c080ab1caa36ec01c808d00fe002c0cd87f9203633146878d56833733e472a819b1c860e7402d82611f7619246ab8e5f013219ba0cdce550b5a0a340ea85ad0476174c31e407f99f2395401c819b0c9e10843a9901b21aa1fe41308e430b5a0a342cc807f0b1e377c72f920906fd0a361c8828e84c30e742b0408d9caa0114046901b0ff20984005864f051a390c2c985d10b3238b41c881dd25590a360368de284c315a48ff8e4f0f26390c2d6828c811b33143ef84211aae07f40058411219900060558e55000238642b4808d04c233e41d983c51c86393c13390e50f2509860468391000238640558e5500ae3eec13083538c5a355a0eace5f0b1e19242cc408d800238640558e551b7600e404682290456397c0ea800b06a6098467c43538156395484385d11c5909860558e55000238646dd803908421d4c86a864f23ea3ffc6ef8ead1c8507560008e19015639546dd8039011a08ac72f85a7045215a42c082791aae025c662820311561d4c1f190d506e6004c02281d519f207ac8fa83c2811b098467c8057011a002c13c8d5706a63eec2fa8649073a004c72f847f1c85098602285f504c2355a323d0df1c8517d62b4809706a6080c455864f07c6407c005426184f2002c046c64f006710841029222800302ac72a8dbb04c20004019802d1aae33e42c4805103b2019c0469233190a390c00585a71cbe10bc92893e3101e0e443cd90ce84c3162402880ab1caa098467c81d900ce02346428e430b4e017c72f842f27c60e44867872d0f2e355c405923324a2002a130c0ab1caa36ec1308407828a04dc71683c3852e377a130c26107860ebc72143c384c20e44087871120ae47c46b982670016397c9078e4e84c3043c38890571cda437c72191f104ce002c2038e4e815702ac7498e42833f2a4c70c40ab9c42067c6c08dbb0bea393c2f283c31aae00cc0558e6d04c23862055c5e51aae025c1e1857b07c6101c00580ab0e3a1c94404875324a2397c70b81db034638622fac3c7033e15ec2fa81e11d2917d66c0842519f20e6c501419f80da067c4688e1884c3080c01c910b19f2016c8fd81df1c5a17d490e419f9b76388401c857b078e442c67c91fb03be38b42fa826106de446c1f1804b1aae080c0cf87510ea61c8486a90548c5b343c00545f5828a1cc46dd45d1a1ba1afc731444f8cd2428c8ef861886c71afc716400387d21744323858f073e159c1a48423089e4f7473890d906c61e54001803b1c3249f46dd829d1cc5113e21185d10f121e3440488050f7618b42fa844f063613bc92f48e58026403a40ec4ef0d2e20747ed48e3861e4e8a470c8c723c9237e15488b88f03) (ReplayFast.packedGroup 6 0x4adc35d91e483631bf40d84267895e12d4133827b112908e6279823884f714441a7834b0d6209842494271869204443458e01042d099e25788710a2208bc130cfe91072445a12bc69509e6120a11cc349069e0d3434a8e7d0fa508be1a7834b021612520d8c7cb0361086e17e908a842f1224262848a84271a2c36241af84a20acc0d781c7004d076e0f882db04ae087c7de8049004d07660ec8f17072e3cba0ecc3a3073a3c120ebcf891f0a22b20eac3f919fe408a0dec34d069e1bf20d9c4c5098606c63588492834f43b4132882f09961f1c2ff41a1861e14049a6419f8cb220447ca419b8a36048c0c1417585e64f1a0aec62b06cd043e1879394821b06cc73040e9a1021b7206fc4d3030502ae3158760814f05cc4b3409786363e6a03fc23f03de0c4c03f408d90021dea03fcf630c563e6203dc1ef045d0186358800080a349644128f8522e900ee27980379d66445a01ac0e909cd00ae27e86e08007019c0218587190900060018391000238dc0158e55072a191a001c0031c4100b62c992308007000c67c80011c6e00c401b87ff21aa28e46c0806d005a00ac01a83d50b5a00ea01ec747030500d60018cf9000238dc01b87ff21aa00b48788034806f00ac72a80011c6e44ec72f85a7007a002c2e980370c7e014411d863680a300ac72a80370ca6393c73385390c7e000471b800319f200c46c08a390e263fcc91d83e308cd00de01e800b005639540008e372276397c2d385670b6a164c7218075005639540008e37005a0ed4727800319f200c401b807d0e263fcc8269001095e212c32e8e66807b00ac72a80011c6e44ec72f85a7000633e4018802d0ace193c2da85931c860ed403a8e4f18521e4438d803b80fa00de02c9001094e377a01ac3b51c85000e016802b1caa000c2c9805080073884016802b1caa000c32980348007000c01680011c6e00ac72a85670b6a39ac3fb83e320ae00dc72783e904f6002c6ab83bd1c86099c6c08817219a086c70c4037879e00b2001c02b1caa000471b8037007600f46ab8dbb1c32076414e92331cc6002c1b1802d1892085c6e18e5f000601461de8e42800700b40018035879e393a001c02b1caa00040018e36805b191c710802b1caa164c0008e37006a33e4018802d1fe648ec1f1856700a21e4c8618e4f0c7e118473340518b26016c3fb87ff20ae4354902842d091a04cc25e402d9c421fe43ca8713000238dc01a8cf9006200ac72a8567227628e472f8d811d0a390c02d85930f260e142168e4f091a04cc01684be806b000471b802b1caa159c86f8e430b26388401a80510f2a1fe43c9913b1c9e397c1bf8e671b0214e402f8385091a12da028c0011c6e019c01a90291b7638840158e550ace0df47f9901b1ab6398c0288e2d02ba0d1452a81b11c31014603380011c6e00ac72a8567208e386473380430b0e06f464281fd0b4e4de472f86cd0dae19242fb800a806b437c7218e21005639542c980011c6e076470c85830016077471686bf1cc6399c36b80350ff20fb49278e4e806b3fcc80d90d9248a0f8c0fe90e0805b14e4733402b800238dc2d0802b03c2076c0ef8cf91c3238b4018802d07220e5c1d08e431c9e12ac7548ddf1b0204fc0878713203641bc06f87ed1cc500b60288dbb000238dc01581db1c3215cc0f08cf90062077c7168e21005a390c02d80351aae01ec3898ff320364364210924500c20f8c00581fd1c9e44c490a8e5e80f7000471b8031147215c403f4061800238dc01581db1c3215cc71081e119f200b4721805b006a355c0188421248a002c0fe840b2262113c72f92391b0100b60008e370056078467c803103be38b471081db1c320184389901b08424914837800b03fa00b4731406180a236ec0008e370056078467c803103be38b471081db1c3228e42b88d811bbe3aa43358e4f02ea355a028c0011c6e00ac0f08cf90062077c71681db1c32051473b875321aa043c6c080511c863aa472783a1021901461cb93fe8057025c0308cf9000238dc0158dbb0076388403d8d8100a21e4438d810e80a33884028808d23fa002a046c06119f201ec6c0805700a2025c0158dbb0b42000471b856b079a432c73183691ab6365c1f783971c32355c721804900ea1cda03dc051012e018467c80011c6e00ac6dd803b00da0dfc7548e5f1c860e5c02d807b0e263fcc6ad8e63011a002c2e788d51c32355c0248736811b15e402885a1244101460308cf9000238dc0158dbb0076393c1d080a706fe397c046921500a1029e7278061014e38b467c802b1b76000471b83a1021a38642be80971b02015c4d2896902be0eec3f38e4324320124212863f0e96355a053c06119f20a5c6ef8059000238dc1d08097005636ec01d85a100f61c4c7f98d5b1cc6432c90980a71aae384470c84a9001640b41dd8e5f242a390a053c0011c6e41842318e19001609fc8f1860b0d49025e0308cf90056101c6dd4061805636ec2d085b91c3201846ab80a71b0202ac7108d811aae393c0008e3707d6025c2b98203115502ae1e885c7001608240008e3707de00ec8f987250ea6432c0d38e62814f01846ab80011c6e16e470c857300ce16840158dbb06fe388472f80a71c9e0f442e3800b07de1e3c403901d21960da473140a78406000471b864b08a6029a030c06700c20f44887406180ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x227c24684c511124f0c44e888f10aa1ac431084d0859b0d3c1a68525068a1f841668774836306c4436434789de225c7ed4345869e0d3445c82d30f6d09c635884aa84cf0c3c28085e710e6013c8c883770b02238a0d8c00510ea12340028349069606c41388c8909720ef41338bc884e3123400282710971099e1a2826684e306c4275850f069609c41a2852506920d3c1a587e10fc61f243e08495026e12121a2c4eb06920d3c1a5813b0282101c2fd429d87de20da138c3af07922f320d8c4eb0361099e0028349069630ec1338c3681bf0c8c06f8acc84cf0ebc25c42578fc61f0412b422f86920d3c1a68434800b0ea43518849075208bc27b8acd01da099c14e800506920d3c0b084d70f7e1212117c267053a0d141b983a9000a09c41a383530d461514458822f11190d4e13383a9000a0d241a783530f521f0c27d918315990d4e1b983a906920d346c6434787520d241a6893b055e1a8c05288c107e6058426b87a484e30a741b983a902221a2c6d885df0a1e00141a4834f06960d3424187bf0f8a1f2426b87ab092a05841f8810527aa22c2133c29d000a13cc278850f068a0ea41a5834d04ce0d1c1a9893b0d46151c13888b111e61efc061862b0f5e10da1a9c3a9000a13cc13393c310f90d1e4a393c31255099e00284f309e20d141b983a904ce0d241a3894712560c0c08891b5238e3c421a3c29d0a1e0dcc1d4834b069a0d1c3df87af086610c405e862124de0d4c45f4347853a0014279850f06e60ea41a5834d068e1f3c38684310c4209c44b14347853a0d2c0d9429d868a0dcc1d48005053a0d2423184fb0d462b3418088bb01da118427884f3126625741a3811112820d4c34587b10f82085a230c29d07521a8c45d816109f62b34076800506920d3c1a68008868b0ea435184bf08c20a741a288ba897f001423084f30ac111861d486f1053a12fc4ae43738752001414e846109e60dcc378895d0d4612fa1b9c00508c213cc43e83a902221a2c181846109d20014278829d04ce0d241a58acd01da085c3df87c906e606cc4994373868e21841b9886888c315441d486f1053a15844ae834508c115860d882d30859154614e8267097a151644983a889af0d3c1a6850f0ee913461a7834b069a143421891cf0925001614e894b000a09ec45b44bf84f62302002c6a3000a244a255c2ab0d85118e14e850f0a2e118635188ba874f16cc36041b1869e0d2c1a6850f03610a7623083a708720ea428c886510da13dc351853b10921bc40b0829d10f911861d3843907521464133846309f6498443c43a7874e0ea41a4834f069a13ec1578acd014a03b4436843589e2102e1f9843509090e9e23087c50f4621941d484fb0a32099c1a4834b10c20e9c2d9840b10f1118643683a909f62b340768349069e121410b84f30d16044443e440b8de6117429d425786920d3c12b43538a2a0d4a1d4c00510b90a367ca84272455001600283a9051a21a21e1c7b5042d0016208800510f20f0c376887c8787117427d853b0a32349c205895c800b13ec002826706920d2c49b893b062e10b437686c71fba46dc168893308061d5428c84e709323c121d4c26710c10dce2218878851b110c289834b069a0f0a0dec30b201202bc0b580b30f79003e1a4834f21da1a6c8334005800a003c25888450312475c424400f86e60f8c205895909560a344ae86ed04ce12f41a491bb236e4264481815b05523b92002c005001e12c47c88460801f003c002831706e60d241a781bd117e220445b90fd0dda0ab427888a305e6354c199868b27190d8e1b7928b0b0a1b6a0dec26701e3475c25e400f800a099c25e800f23ae2302007c267097a001414691d7116d002670a8484800b145c0b0831706e60f8c1338349069e0d2c1a681bd09ae1dd41b1877b0f7e0ea424280ed000a12c441084691d3e38c2002c00f00120014262848d266e03c448e8112875312fc44841bd84ce145c0b0831706e60d241a7834b069a134426b8775037a0d8c3bd879f0f7e20dc384926911fe23e424184850d7204dc1d444d787c6099c1a484f109ea25444aa86ed05a24a2c71c44d184ce145c0b0837307c60d241a7834d09a21dec3ba84f109ea25444aa82ad0dda0b449458ee50566234a268c31706e6134427884f512a2255415690fd06660bcc47344d18a2e058418b8373069e0d343ba81bd104a20dc93484d112a20ab413f833312aa0bcc87e88e689a30d341a781610eea1efc27d83490e7513162058894897f12c4255c40b129512a62ef868b11c50dce31f83e306e5124621f8430891323941b84463889210fc48f4461881622ea1b9c32b10d2144c1b9445389f60c2c804866b02d5102e18b842c84cf12bc2058267109221f44388605062210b2227c0ed01de49ec484442d869e0d2c35891450a1e1d021dfc6fd077d102e2058411851a21b2205c26710921a8c42e44078f960fbe3e0848487db1f243df43d18bbe238a1e2c6211e310dce1a5834d10d2217443c837307874c3c31087b2845f14440b0834f069a2034117436382c20d3c1a68362877f20dc8a243b3855a0eb617a91e4845f1f2c117437f855a3ee21bec69525bd0dce4348865087e21e21b4c77525d50d8e268817886a70d2c1a684310c4221e21a2c16112960a7628b8238851b0d241a7869509e6419c92c427f85ea) (ReplayFast.packedGroup 6 0x13bc2938fed059d161617d844e8b070bec284844e8ae3144c7ba456f8d92409a2b5c1a91ef906f627d81bc800b00143ea4567800a1fba2b2c0050e09158e00287008ac30c2c2a844d78dee14ea25cc4690e062082255c5391c71114e2ad92fc86a7141c54f433d85562072134c50715cd001e25c800708a6001c19e89f90ac227a4154831504d228bc25c8353107e1c3c0ba84ab13850d4e19e89f9062a09a426b8a2e84d312e41a990fd13861bb419e89f90ac227a427c86c7236e3f741878d5305a230e407680a50d1615fc2ef809b0d4e0aa40748269047e0c944eb4007867a27e41a984b9000e25ec0c484611329150628d85408ac312e48dd835309720c2419e89f9000e25ec0c485511329150685d84bc88a73e444ca435386a628c422984b9095715040e389ac86a7270c19e89f91462114c25c91bb13d20aa418b8a2517ce08fc1a9445389720cf44fc897b000e06244ca82ad0a360c9c856818308a6270c1a9833d13f20bd411f84aa8aa313ec14f816b008e02622a2c4fb060e49ec14f81010131066e2f7875681330c9c0cd8099215913a618f91a689af3f3450e44b989720d4a262c43d0e45076e29f81da897328b42848007067a27e40c6818f132a25ec2628a310972270c0f7823f23a202f48e58a1c8973001c0c7897b031a265451284d713d212e487644d79ee6284c18d92c71f4a467426980af0236060405e8a1d09a318ac21e8f66898b001c0c7897b237227a417884c5138608fc15484ab904e12ac3bd44c5944a13ac2848f731426287425fcf63087a2c9a25cc82509573e147b18a1c890f145431280c31d461d0c42c44638a1210f4208c3d91d46030c315904084eb03bc2434007800e144c50e40078822265413a8a2d000e1186193860488670c5c1218f7722c5001e208899504ea28b427d843313860c2c804816b016602bc1938006886711844bd8411132a09d451686a313f2146c50e848513ae1fd43c380cd08651186208899504ea3e4451644338822265413a8a2d09f6168c4f486a313f20c5c5188863144910b615693aa84eb09d45178a1d09721884222836706360d4a13ac4b9143a118420889950956182c471846313f210b44eb8329114e07c445a884104ea284c4f484331b1d12ae25584b989d62892255c411132a118423189f91386287424289d706520c5c17984ab142610f49d0861f034112ae230846313f210444ca84ab236e03d47ee91df068a02c408d44ab92f6125615688b8890b0c5c1798f63047e3dda231c41105aa2652230ca3108c24f244fc442d886e10b2230ca25089e0be438b89e8889f3b647f685fe86a70d4c4eb4437887a18ac9d04435888a18849d044338fd61c3c99b442d9ee6284a20ec5ed1f6d10461a989d709422872203c2a525550fc629b930887df07c41928e1325220fb67c58381839e14fa1b9c6f30a8d0d4e0e189ac867b0c0418f833d056e26b21a7c73f106e49a498286ab020a0d521a6c31f056210721a5c2b125fd095623982548693062499b42cd814a03b4439429d864614741b9911c830f1474095818684f7231c9e5422f861e0a748e3840710e506ce05880b5004d003e2bc857711c500260f78096800b003c1f6800510e20024422822f109249b4208885c801321c400484ef03661424424851d064644740c1886d024a09ec42b82cd01da0404216855b0f7e21a44008852859b147419192c910da09ec42b855f10ca13bc1f740098012063c42e4009859a13bc2848008859b0e0448942579b161492004c2570a4900160078871000a0fb4004887d07520b341a58881116e13ac2848349069e17fc21a87e301da03bc3e088a909061a2c480434b87520b341a593c310f221a422293bd1f250d2e1d482cd06960fc2166c84903162112004c00507da14241668917113e063c1a6893b09da00221a6c50912aa13fc0c7844f08690b3600283ed0a1246dc076885d086e063c422429d809e36148af88e280130ab41664005800a0fb40078871053a0d34076850902c20024436434d8a120d241a7834d236e245c9368acd2222230427484ff014a058449d87750f4a0d4a002c3ed06561424002834f069a10cc23091b712aa13ac3db86f91895118628480ed086f21b421ac349069e13ac52f85fe88670fb4007818d10e20a7642491cd065210cc14e8852886746dc43e429d86920d3c076886d10d213ac14e8f62885b0d241a784f30909101e68788e287870bc434c83c306650fc61a7834d02c2142c3db43a98a3a44741918fdd236e0dce33581828473141c465422f8a16058411c886c83670d3c1a681610a16062c3db41b1859e08fc9aa40f388ea049407c80f2801f001443a81b10366003c43283a9236e03b44368759045d003e43e8373001e0fb4282886507df0ea41a4834d0a4640fc3f1884f0f4e0c2c8d783f287db001443a43a9887a21a2007c87d01fa0dcc436800f10ad0dce00284ef09ea24d21a5c0050696253c278893486a71f6c4a3434b89d613b449741b3836206cc43e834b09de15821a5c00512c2001440f890704f6253a1a2c3290ab605fa13dc4f3001d06ce0d981b080130d241a7834d09d600220d9c4ff1f4a46dc07681b30ac210b413d84eb06360d120d9c00506920d2c4a789070d3215840d983ed042d0d1645b856d11ed06c60d8800511321584276888d09de)) (q (ReplayFast.packedGroup 6 0x18ce19081f105fe43dc17686330cba3e2a0edc259039e076a136c69915dd0876136821c8f47188453b479f89a643a2110c611044237a23cbc47308191e5656591ad15811e4e09f8cdc8f2307c417f91371fc11e3e2a58de681a34d6406881028f1b13bc2768b668eaf1d5c72b478988961b423c3c52510021f823b8d1e9018627d23b7c6fb0a42119c39e8e508ba314842e84761862e22e23abc3951c891d2e284937a8e93011480f47438e861d241ca8c108e9338f41d18cf28e8738c471a839d19e11cf639e8445087a285a39eca210896283a39dcf8d0e8d1cb64e687259d4627d2360ca23087a286232cd0851c551806185816a8b0f142c39e44698e0611a40b3442f8c020a0e1db88e284e71764112c0a107c1074e85b8b750d2a2dca001cf73272e089400180e50a42499c3f5870f03a6161c392939724ce1fac38787e11f0a3d8c99b89e483a7000c29081850d3a08940728f73272e08643558501061605ac7b880f905020a0c42f812f2056074c17185cf1ef908961128f73000614842c3873a844b3dcc00186c71c261cea0f9c9dd0942288a0dac99321da26220bbca11087a286a08ccdbf12e9014e4fb89ff21da277a00cc85f1ee1000e08c80530a421be47b9936f01ca1cb408f85090e9214943f087e31f123e147c6874724d24c1435581050e86089407e811f06160ad4144835104a200641429379000639bc86581d91f4504660298f730966148437c80e5256a0464709874282334dbc96c85090a4a1f8c7c687470fc23e147ca8f89260a1fac38785210df21d2408c83bd076a045432c8cfb1ca204fc21383ad144504667228f95085e27d49e48a2280a7148437c80e50e86014c0bb806f0232217c8ce40538a4213040bb85210df23dcc9b7830b01ca12941dd80530d4a1b0428485250fc21fac7c2870f036a07c4a1f829312c906d639d8725062e3d8c4bb870913c9014e0bb80e51ee64dbc05e874900de03cc42f832702ee0ef41d781f3036a040402941f381ca3dcc9b780bd0e9203cc0bb806f061607cc139816f09b21772139c0e51ee64dbc05e874901e605dc03781f3061609cc10e47438d4a1d0a3a4c5090a4a1f843f18f891f1a48ac3a3c993131649644cd472d8a421302360c21913fe1b044ef41778a421be40bb872c8e8325dc51189e5034e286a39dc50913ee27cc4fa822313991cb6352874682ef02f47b993970e8205dc05980af06161d240b5872d09aa134c973417781ca041434181768e5b039439681250e751d26036858c8e8f03943a1d0851cc91d067b99397017a03947b884d509a6475c39d86ab095a04140bbc17713161cfe9e4899a8e77142429287e11faa0c7410c898a8e5b086496589cc8e4b4cdc4e5471d89de13ac5154711862e1c22112c30b238e0892139c05504e51c0669888831a323bf2341c0af0d05069e07781a683b3076447546c18d2e0222341c0b30255183e01084750edd09763f5870f04b9161e18581f1064a15bc2c386fb1aa60b4430786a68b0f182c45388e30b0e1a9a309c069267506166a988e30c161bea092c51d065206140c181250ab50fb627584ed15c50ae6222899081cb475c30981f105724db419091231d421a0c0c583ed0a6203944c043eda3ae0ae4309936d1d420c840f8830b0ade0fb41494683a3ae0ae4309936d1d420c840f886830d82039636391b723be22d4072826f02051b067b9830b0d811a0e8eb82b91ee61c84276936d259e1c5c284871d0e4a10f44c845318a4214c215cc61305721a0a360c98f1332264c388899a8d071a0c1858f730e0206344fe89f713e6112c38889ff236e3f748dc80ed014a1b044ef47018d060c2c7b991d7131e26644c9844b0e22266c8db8fdd237203b405289890d831a6427585210a121bec36f82d10fc6177c8cf46838c260ae430981f10d82063438089ff2372229c30588e30b0e1a9c341832511691c06360818d1ee627cc30985090e023e9426c8e128e0327dc4ef8723088e12cc4f846c1a3ae0c2c30981f11ee6262c4c789930e0249644cd91b90c16238c0e193168c271b0438b86128e23112c27686950bda4174415882d105e1f0c3d587c70a46133426583f5230e49ca309d1d70e221cdc7b987210e5a184c225871b9332062c4bf4613a3ae3dcc39084ed0a121c6c30989988e6f261c0c5896c8e5b475c3888f730e421cb421e871b13211cb68eb86c10a124b3c388871d1ee61c84276871b0e4b33444cd471b83161c6a390c9750316263a38ec96f0316262238dc4d112ed1c468d186c08e0b12cc50344d18632030c2684701905e1f1c4c886db8a0e10f436f44c58a0e1312360d1d70d821b4e0c68993130e3dcc4c785091322088e21e82231ec51b068eb8f73131619664e6831913ea030c32c46bf93e627fc391866f887a27d232cc9cd13e613444fa46498da6112c593401986160062323c01d0026040a31bc1371b9107ee01080e503f518b65548621153d17e63768d268bef1a64362433b839e0cea2fac3290c09082e7f7820a87870a9c07783c28bcf40ec93345d188ce1bec72845cf8c1e180426f45a78dea3ff2051c32903e20c2c2d3803d068a156c08d80a3030900f608b80f50079171e2a78fc48b731d2498b45b585b24a9a2d5c35b07e5169e185935e8b3306cc7f3458f9f9243b2134c50b04d115962b280048b13) (q (ReplayFast.packedGroup 6 0x3e34988808926e1075e3f5870f0fc23e147c48089000608ac9828f9524d2041430f86ab064a070c0d085210df2075c3cd936b1c1a0a9438f4299864a422a115c003060208ac21c843d0532140437786dd1bca1a2c15286ef06421f9438587e11f3a08cc63f86768533000c3f082e705621d02115c22b2622000a115c30100060c843f08f8905ce4c147ce82b1020a0a640fb80890a424a6426a84d3095a1a94260908504550cfe318833e8fa70bcc55d47cfa026040a109c21311c51de628487788f370b1411a8e2e8a630c842988ffc8cbb02f432e477989da1492039cd5f1fb5000e001807323ae1c82268c4ed0f8e1de48c4421ba36e1b1c180831f0436404c12f4003800601cc4b6818b23ae261a001c7cf00061e6c26886d914b11f3e039818b0f36000a3dbc50913362614428903e8f371b648eb8ab709da141c25f47958c56392a0aec3a926dd039617d8509089e2842002c79b000901ce072807302ba2d845b284450a521f847c28f9323ae2b120aec79509d62e8c7b1883d0f8e14a4222815c8f2b0c6c332831b174a188c81940e580e6000c072879511922d9a3cac0e500e6000c8eb88c9174e128457240e580e6000c0728b610a0e13bc36685250fc21f8c7c48f851f1a1e549829269235a0414355835516a103968eb800300e60c6c27780e50cca2b82072c31b09de128454a858725964e1c3f186ab020a3e341aa91ad16f901ce00187cf0f6e039421e80730db22c923e7c7b7087a02244df47cb946e0b3c4e347b781ca02243db87d513b91eee4df858914451ede07280890a521f847c28f630a1226fc81f8a228b4f14842d347959f1a475c38b87948f1b1e8c53f474b94de0b3c55844638bda17c4538433f8b6e19da072c463087a000c18184ed23ae214439e89d3063240cc377833f01c9118e001830308c60ea419f87b688c713b400186ef08c60ea400146e18a0e1b82388c44b12fd1b862768d8e8cbb10f432e407b848201ea359c32b0469086e18f821a8cdf0bcc7bc4587831621da2b2c18f0e210bfe0448006843b3a840f8832105fe0872243c5130d650bae17282ea87a30c3430586e0841b1a2c1e8820c82f313bc0bc4437811226f21f6c2f3092905e617a84948007000c0bc83ed031e25d21f6c003141e02240bc87cb13a1000e001843d02f20fb40c78976885b0a9c17888b887db13b4001843d02f202244e9866f137e0c4c17985092079075e4ff8073137105e61a5800282bb13b42758baa820f121c54640038f7605741f6810723ae1e340bc81d7062a000c9e487d31669075e5628acb0a1216242164179950228f4284874b0a4e1f8c3f58f8d0e1e09fa083c15d16c615941f68437062a05743dd8003020e1f4c59741078f7605741f684370aca000c08383150f9e0bcc59841078e96142c29387e302c20f6437e867d062a1f847c48179020e233c02e87c10f4e4e842ca87cf05e62ccc46d81d68acb0fb421b83150a1605840ae87bb14ea22142768527119e4e843a587e10fc616543568f890f4e1f0453c817900ba29dc1ec81d708de1bf221bc3ed02ba475c3dd8a3d062e1f3c179842d80062ae21f6c15d0f7614245a983ed16b216240018b2a87db05743dd91d716a62b0c18e84ed24ba1ab453985090a4e1f8c3d387c10fc23e240bc810702120d9c2ca858711de2d5c5aa81d789da02fc313856522a61f6c2ef80a511c621cc34580ed091505760ae91d70f7610dc3f383ed085a075c6c347e78f7610dc0ae85090a4e1fac38787e10fce475c3dd808926ea10b23f3c1d724c91c9638783b2886f475c3dd843709da2b4c2508b86886f1eec21b85090a4e1f847c487248acb0d7c1ae8564886f1eec8eb85090a4e1f847c28f6315a905760ae91d70f7610dc3f384ed09422a523f3c7bb02ba475c21b850b0a4e1fac38787c5119e030c0018a68886f290427684371485101e20383328fab26d43ea89d08fbf2a2c548858914c91f5628485888fa70bcc3e7c2ad27891f2e24289bc8f8b0c4c11f87388f7f13b421b415d951a29cc54587bb09da0c6c0ae476385e61d8a3ddc7bb031a063c8eb8a3d1486141c5208223148906c617a81b08db749647f686da8f77475c3dd818b15aa2b0c569850709da1f323ddca8b14e62a342688a3e8f23288431189d28f13188c5c646e38a12088a337c9d3047e26fa1a5c66f13e507062c6887280930704026804910e5022e28091df02da4c1c0454291804e040c04d88728113000c04482912245076e0f881da8523000c04485210522475c1a5935d03860734849879085230a44750422b876a39320dad1ad133503964cf862b135102260018089063e4cca044c0032232000c38b878900061bbc38e80e50d4a1424842852501121f843f18f851f1a475c3dd86e3036a47a43df822b1c3d1efe4b689dd13aa069c4e541b5836a266a3ddd0331f2a0c6c4c34089a59602244ee47b7933e26a425089828f1303943dd8f731362267c4d386d189da1e22231c7bf0f6e1b445108463142d1efe4cc86d1130d1ef651b8f9713351eee00182ff22991ede4ed89870f6b0ce44e947b3801e170a2e7c6c705a214042e747b19a7637f409b8dd48f53193c7a646378c6e37d22e7c0e90b9d197628391148c671ae47a941db839a076c1764291a1360a443194025839a0092319c32103e222d431986310de9) (ReplayFast.packedGroup 6 0x25f4045897507ee076424184cfa3ae001a241c05112f10fde4c081d90a3613e437690fd217614ec25e84f90d8e477c7ee810f206e128c8a041d992f213c418b81d907ee26020ecc4fb0d8e1bb487e82671fba46dc1688d53260e03b4201868b22de001c28c853b21760d9495e866903b2281a1fbc4f509f61a5492c8051105620b400387c30f5612bc503835b0906085c26780ed104205ac052830b07ee17cc4b543ef83de08fc28b83ee8a83022c4be85410ac225c44ba855912cd161e8a28833264915664bf8977261e20dc3d3831507b2145c0b09009014a156400384af140e147c4bc4559815625e21d3d1170d6220e438583a68a8f1a547d7454192ea25fc4b8830d12d617c432b89768a3f13c41ec843b0b5502ae27880aa889713c439344318c460f6421f810687df18ac0618096877f0aa43b1410781863c62045c08b12fa0b9c08343ad856e208a173c6f3198d022e4be8107011610c44b882e7077e070c0f883251f3a1dec1d686b3060a0fba218c97d0862022a21bcf6312ed10c61df896d094225da1dfc56112cd0b9e87e89808117130404541f785ba07dc94c42cb88be4caa137d35d279d083e28f8ff4815711ac1df408b92fa041c137896d12e2022c107896a811702ac28d89810d8e1bb418782d10a8230e485d8fdd0832022c905809d12e619a49ef8742815725ac11f8967015625da137ca8b14ce29d42428a94841f13d422541eda50e45c2083c97d04de13a408341a1822236c42bf86f10c2e15648cc8dd8820f09bc165810714de068453f8a8f090a2a820d0c10703862972083c1a103da29cc18781070aa228fa083c107151507b60d081ed14ea299c18987c50ef61d747c291451f2e01ec54b9323148107b60d081ed14c2188c1218e1c83db068412285f11fba02943c08430834325c421b830d0bea151c4b583170be24f2c3bd877d1f123e147f7922b1f2a02f430f8325038607347ce82e723ba07b416281a1041d151e51d866f14850c36122896a859725fc260826f12e20c34165855112cd0b2e1678517062e25b43118f97086620ec165822d8ebe08b2260c1c312d1123e192856e88e30a64162443194e6195c53b43559dca359c1f58ef2859f25b4121897084df0b3c13786f4859f09bc54c8aaf155a17b4218854714fa188c2c3426f92ea10c4137861913020b3c537874b0be620947c48f850d4629249829269020a1aac1aa8aa50d4a1a42167c98104de17b427d82af06021a8c94c80a5013611c44b582fb059e20b43ad876d12d911c64b58967059e20941908f9c84df25d44c084c109ea1a8c524826f08e229fa137c6a31492376419081f11f3a3a844128fdb1512123c14088cd04dd130626086a312cd161e72e824b1cc113062608549930217b427a896d1f2e20dc7c686cf0d2a25e229ec6230f45130626081bd12cd13060f88321130217b427a8f9d104a06ac3678695091f2a1c6f68a5a810307c49848fcf1fa21524040821e88e3128455043858b6216cc1c2444b847e0c4c34f4431930210c44b8443d90be4022218c43112fd10de533866f152910c64ba82f5233620947c2930f12ed0fd61738a4287e74ea4983813087db0ab437243db8c42283a109c5af0cce084a1a0c2fd068105be2c6816e83b70c9c18581f103b50e361218a3687030aac4ef436783ee0a62142c251056606a414292ef22490d7e27685e684331ac410c435da14e4cd408142298896148c3f087e31f0a1ebc11489f483b7076c2b7838083b70c9c1858fbd1f1602bc0ed433d800639ca148c6b110390a0e076810501bd09fe2eb828284530f643108fc71f9a10c424782d30df9075e358833c8383477c85391b6801b1ac49654003801a25d4001852101ca07040c792b5011200340eb8501061e3f7494c93a903ee0a6412f41d7831e4f2450c41c181ca00344f941a1814a07020aec2f30ec9039607281a1001a1c8421b8a170752057450c873d141e14f428390f881cb0394006898f063a00340d0873d142e14a43f08f851f9a283a0d0d1d70342003439041a1801a25d40d080e58752003407284368343000c9888003001a02240728b4d157e06842c340e581ca28620d0c7e31f1a1f845a68abf235a0b9c1588b3a801b475c00640dd85e60bc44db400d83ae00344b340c98a424ce2006c00d26da017636c9388801b075c0d0800d0e221742006c1d703421d9c13f87e100061f8c3d38367071a3f7405291df1f0a49a43558f950b2a3e24915930500ba04141908f9d0a1605842768229091a0d540e6829101ba044c39987350e56003406483390fb6226c552835f0ac5003600683db0eea0fcc1fa867d08e20d742f48566871b0c847ce81f1038629321b3c3210b4d09fe28584ed0ece149a0d0c1d7071a09fc044800302320c7427683670c3e0c940d0427f811213b408c831d0a16149c92e87df0fc61fac7c6870f04fe26021c6c1d700064c44044850b12d604642c4898083af075c1c6871b031602244c285f108961424276903f0a46266c3f18fdd0f4e02948ec8990871b1de41c680030386260a1c6c1d70a421dbc0eb838d0fc202240018f851f2a187c19081a0871b142c3f18f8d0fc23e1404487cb1f26112c3dd422b871a27fa0ebc0890006075c0c5936d26221eda0ebc779011213b40eb822b131614244c2831707d908ae00181d70fc6)))) (q (q (ReplayFast.packedGroup 6 0x692035d07700d5187627f861d0b4514562f68c1a89ab13548aa413f827e1452312c1390f2517ce76992f91b41156e0fc823c830f14a43168a2881e70ca407991c50ab64bf40c345e78b1a059a283ca3f148a0144525400d95ae13ac00644d1871a131e2468e72871b1c5c11542c98a160b2426384eb0cae286c31284450cf50b2618c91e901861e4483942698a0e11043e6422b800e179c11585d704d20bfc1c6818d059108ae134869113e60224183800301fa059c8dc80a5137208ac2f9882f06961342348c003237227fa31bc9b90b0a27da2f3c2690bae025c2f3838d26fa000c4c78089060e03f40b380a52702264c36a89848bcf266c1c6d1b9000509a600380970cca09a42eb881f0719113e0618a2285931c7428582c926d6030c50d844f14450e36044838c84d309a42eb863709d6179a31bc4a11715179e18c877084d3175c04b86650bce2bb42758ae704d21e1a2f3c665103e1a442f384eb1325179e04493750bce18da348cad709d60c6c348866520651a463158ad48cfb13bc2758aee8ccb207c9b6465789422eba31bc3130e720cdc1568a3a85730ae44cc462d888a286a2ebc9cb01bf037c8d185d68c53230c9c245d78bae037c04b8629139a063440f8ac9158a1b6c56346298bae4f244e645d793ba46e406f42c1a7860cf206fc9cb012e0b0406f45ab964e445a160c737130e142c160834d8bfe2752160c7e1069a261a14ec4ed02f1037e19e8f73136a273417982c0812f025c06f829d13963f044e644fd89fa276a14ec29d05fa037c4e5429d81be025c4e640df853a18a404b89df01be3d744d040df853a037c4f685ab0c52025c4ef926d000e14144db81ef0c46175a06fc629053a025c4ef926d000e0c8c18089e709d61ac477b883710721f047f49271020a037c0c1912b01da134c2a39293278627ba314c29d012e277c1918301067a3f9c27f86118fae2b348538647258517a6010825e8b5709044db413f8c6e051409f8db68a2b33b468a813919c9124e3158788853b185c14e4487890e124a24ac7c70f5a3e0c291429d812e0a721d4c62b0f210a7614e84950a420ea425d449592e20a7419e831b0a120c248eb800713ee27d43588ef709d610a441c92cb088a3fa44fe91bd25c604d41a9c68b22dd0a7617e91d7067a13fc18d800713fe49ec4fb80ed0eed039614e80e485fb0bf4290833d09760a7627f8acd053a05b2110c4eb092902be2828352812f025c4e58097015e088227ec44513a502be195852123720b0419e82f3015e26d2160c509062e25b40c78495044713ac4ea4221812e27749e4818f0c2e25b2057c2210581025e057809713ca13f4283862b13ce088c2f489e31ee626da27ec96f055a0cf42d58485136e0bfc6f4868b076102be04b89ef015e16ac4f291d7000e13f44db8f7313c61b6c4f344fd83de08fc358935701b502be04b93c913dd025e05791b90656025c29084fd05820cf227ec2210679025e1c6818f12d625dc6c481ef12f2141c3158223012e25d405e91c90abd0e361c684eb07d90e36189838d047e19944df43ed943612144e0438d8a1240f41f682f312d5088630580b9253a4acc11042c189fa184428a4179a70a4cb43f040af82f20224003838d103e02bc16081af0c4f01444d5438d871a4f240c78f7312ee25e436d8974871b022400385051302063c19e80b90e3a0fb41c6860d256626ca0bcc1790c2f3e94301c4d31f3d0df611f89c0835f288c50c86e3145505e619583130c0613bc0bc818f12ee36244bc86950db62fdc4ba90510abe187400e81ae82f30c4c1be823f1b1205e44df437d89de0df450d897902f3141c0bc4603a6d60c4c51189810a0e063c38e84948bd3142411f81ef0baf4d5c04b45d1888a288a057c0fd233a49ec05980af09a6046c0c0931b02bd16ae0c7896e865f0c5419745a78d2e1b0c40c881b0f923e349b245678c4e18a42b3432f83120cba2cac2db01d516262bf90050c3515665c18ef888630c7421845498d6245141568eb08823145c208451f863a112a28ac30925a9095634e825489030aa4581441d83d60126187850122fa01221d8c6b11d623bda070c1611f0a1dcc93486ad01c1076630186a683330ad407fc251076103de07b80ff004d065e2808fa505a21c646a9408b832e06643b9400b811625f40ec86a312ea002c20e86f30a3213ec1578373095e14ec0528a070872259c4bc8977022a25b428a83d92152147a20ec975001612044bf896712f225dc18e841c890313ec28c8480883b13c43788fcd130220dc34a841c890314ec2578464801725d4240800a8a83143c3588fad1fd63b62240c00706e61a8c287897912ce25dc4b68161063a0f6431584808017002c4ba441b863a1dda0d0c69705f200da040c6191c05002e1578dd901da1a8c18081a1000e106c2a0832100160204750441b94922a94558831d09e2106a2a0c54912cd06861578db10342085610a821a89071ac47aa41078c56041a240c4f10d6211ac3b486ea88c713e4378853a80171864241800b15521204524400b890613d4231800b14da18b45c28a46801713d428786b10902002c51d8a43148a20a417d83d90c4232fc1b4448395462aac5258aa707b2144c0b0831d0155120627a831d222e0fdc41b8a6b0f82151a0ecc1d912e10da6235836887ef12048a241d98a82) (ReplayFast.packedGroup 6 0x17fc275869921ce4d22175c2f108650b3653d834715010b066018a72822f13b408b42bf85ea4562146cf730019094e279825285170aac2fb428389e6151a132c30b0b9d097609982c084731d9c00540e586020392115c50f2379046608c800a843304cc316420184b613420eac133067906c620281d481d31b24074419f8782446a0cec2df05d5064e1a3800682e308ac4e341178a1616aa070c8c30dfd021e2c289ee801b468c00640538e1617da006c0531372014c08b803d0cae00340b88053010e2e2408b80cf0a1212cc29287e30f82277c4fb89f10d32111c1ad87b9059a42e2006c11700a6021c5c4803d01c214943f08f85000e445c003800d1586070c5594171810e014c4f9411780a6045c4ff808713e608e44fa4117810e014c7ee803d236e03b44f980cf02e2045c4fb417193ee27cc276800701c2277c64187c102e10386282850b15b102fe1d18e7880a7067405f818d00a603840c98315031a0972070c05301c1067602980871379064e37089be81c3033c4db40bf80a600f44c24053817e038427680cf00a606340c987830f8e1b844f24193831a1f142eb81c3134102fe05f80e1007a033c4c4835f266d02fe070803d019e14844c482a9017e266c0d88282817f00f407080bf236e3f744c9811781da029408b870482f714243b0411789da111c1ad81130fc6148c26684cb0815044e3d387c10ff503860708087272e033c02989e281c3021c01e898e80a70bcc18a818d00a502fe003803d0a12021c0679397043206344c4808b8d0a264a043c03d0116021c28480bf13161f847c4872d0183070c4d140bf8bfe27da045c08b010e00f44c289c10a160c542ff80cf04ba26da045c26505e6021c067819f091a022c05f887f143502fe3f5870f03264792045c133019e022c05f80c10ef502fe28580cf0bfe02fa060c1170a51022e3f087e50fd61c3c04580bfa66e279a045c50b062a3e240bd8f850dd210ac9d6816105e6022c05f80c1066a479473d84eb0eea11bc23681130e66158c2b38361033a4cdc07086bb0d7a08042ba419f800e45b43f086ff033d09a65ce86fe84cb021c01e80cf0a12262499b87830f8e17fc4c94087807a021c4dc818d1309021e134803d019e142413289df13ea0bdc14689ff051627dc15f8a07010e03b414382fc810f0afc503808705fb12cc0034087a1da20bc3e386df057e281c04388250f9213bc0b08369083e0aec95885fa857f1104391428d807a14848db8fdd01ea06cc0e393d084cb0994134c03d019e06341348988851700f44594269831a26442848521132613ac34280070966281c1348283930e070c9e84265807a262a129c69b21da41942454249863a0f12115c339137d045e7c48f850519014e28588de807b014c01e81170456270450889d514560c6c1fb84ce8457092408bc117007a025c0298a1b13aa28ac7b1887b106d045e01e809700a614244e08a1b13aa3d8c41f870f022e111451493c3077e27da08bcf63107a18ac9ab8494807b014c01e856d1382286c50882391455014e029811704a6133c23580970a1208ac360868505f2150413282830d7d094e0298249821e474208bc053161e001c2b68509022e1ac434286bf060209243608fd31039092628487230852288a08bc0cf136e27944f1823913dd014e029811f007a4cf427f91cd05b205b403681b280a7045c01e809709fe142427580cf000e11ac34c868500a62b34076826522de0c6c4ee405380a64bb44e6422b8a1213ac39189dd0f9a288a08dc7910c5618844ed4117899e045c8db80ed007a025c275811b278608ac07984fc84571424275822a823703cc4e64117807a025c2848684807b4d4c01e811708a6046a01ec329068a060c07a803d09b61652115c52321ce320a113c3ed13ed067e60189e682e31f8c1a5852281e70c6c39340eb9e963d8a067c0cd019e13ac075833d01e604764bc818b132503ce075825b09a203cc73940eb844e033e08e80eb019a0cf412d84d126da187406791c881d7185c08e91b9103e03ac28488510c6e148a08ec11d23460bf208ed1a3019a096c2688ded271103ae0668171023a1994075833c81ff1a5401b40eb819a0474075818d04b627fc4fb89b905f61a5401b82b501fe070c115411d81d6096c29091a309a20c84158811d068103ae07580cd02e219948dc833c81d703348dc825b09a237b40c5896881bf18840cf40cd84b6033404b838d0a0a092406f867d0b06149206fc2490e3a096c31680cd01be0e3412982b504a2092428285250fd603ac38791290f8a1a2c44389c884a718b4113825b0c5a0afc06680df06320e34246852101fa094c25b80870515160e3f08f851dee037a1a8c05508a9033606683510b06092439f46378e761f8a2c1c351019a18b4124917b0b062b6a129c25302bd0d4631686370a1618b4124867b06a118de12486370d22089c18a82f30a161494011c8b900461f82348c50b0c5a2e441a8c5250fc23e2418e925f260a1aac08283508cf713bc2758b4e8caf03ac285898a8c6f45ec316428b81fa0c1c12882b5260509268dc862c823b4bfc37c40f7a0321e7c89640eb8c6e27fa066c3290c5a094408e8249056a07340e791cd1f3e474426d80cd01ee057c0758345008643ec145462d8c5a0cf22c1cabd0b062b5a316c25b09a2073430e41a5805e)) (q (ReplayFast.packedGroup 6 0x468c01180070112033c01e40238006468c1878023010f4ca49c44023a346000c0118f730e36021c42a818b0571021e0678509010e26244c38967130a0cf42549194810f000c0c5831d222e0efc4b6883b03de0904311822c807b0c7c18791b71fba1b1c12f821b04fe07ea011c1d5047225d408b89668013000c8ef8fdd0a12008c9b6897103aa3dcc05889b9007a001c28e8125025606044e69169017a124c004403d8006008c4b881d51fba02c49b689fd23be1424091832702fe02f44fa84450c420332011c9fd0a1200347b98089272e27cc11480068007008c18b8509007a000c0ea8087117a030410c80dd0442279a011c0230182000c10c81330a42277c07284ba810f021c0608003043227b44f384eb086a2792043c0230182000c10c89ed13ce277c28485ff01ca1f844f29313000d008e01e800303aa038445e80c1043214244c4808713be03744f3831d007a13ac01185fe810f000c10c80c113ce03040018219007a075445e89b704ba021a070c0c1000608644c489ed13ce13ac07040c1800603040b88509062e069a0b8c0c1000615943c187c70a5210e40b881d50a121dfc38582a705e23dd430f86091a4e084c33941718006142406085650f061f1c2ff877b1f0a28a49878a1a8183083400180c102e200f412e81c3136505c6060800302e203940998e7282e305e4284800302e217fc0c341718fc23e140b884eb1452264c7c98a1a82e305c417b87e30ed61f847c282ab007a05ec0d68993133203bc34c8192835b00f419c81c3136105ee0e189a882e305c44c24179878a000a060c0c10079015607e82b508aa015414c40c981920032070c33913c9000e00180e10c5a0d844c083470a1246b427793c9000e2094417897101ca3e247c287c712ce48ac7ca8527084e25da070c003007a00341c680a302f603848bd81791311038601e800d0146148437c838d0a0a003438e85250fc23134070417b800600f400680a3071a0da40bcc31d0e3a05e2001c00306c21b1c01e800d071a028c34980e10fc24e5c93340e1807a3e1470991171311000e0bd80e1071a001c4bc89770006039427593c312ce0ce44bf40e18a1203844bc897709d61bfc23586b102f21f8421482d30f92121a070c03d001a028c070417b835a0e344b8897905e20aa4275817a835b088c12d835f061e140401e800d0c160f4421781f1114e4c5c8e981ad091e137a111c5210df6088c1c682ff12e225dc4bf896b05e23de2070c257051a25e4070896684af4e5c9c287e11f0a095c006911712cd095e01e832103e23e748d189668447354c12d91d3044600341af4223807a07c41928264832746147e6403d8326088c01e40cd892a20f43ee403d8a12064c01e80cd012e095c2b287830f8e0d3212bc03d1399064e0c9848d04ae09a48d1803d019a025c16a82cc84d3033412b803d012e096c29080d923461e3442a8e4b036a119a12bc29d04d200f41a4825700190a7601e829d051a25b214ec03d16c6141439e85270fc23e14290846701b2392c3c889cd261e276a134c0cd012e00f41604193807a0e344b6403d807a064c111c2230199089e0ea830f25c61a2c19e4193807a033404b850903260bfc13485ff044d09a63f087eb1f0a1c3c7b1856513e9088e09981d5012e096c0da41a78e3a10b20c9c25b066a11ba01ec03d034e033404b80e50325069e01e80cd012e0bac13481a7051a25e20d3c03d019a025c17582690d9a107c50d87bf142100f60668223007a001c072d26d01c900f6111803d051a26044bb93c31ec621549de403d819a088c18d8323053a00f40d3429da59e0a72191c52101b2119c39e83a91c95088e066822305d70bfc1914223819a025c111832305d60a341afcc0312e10bae12b82ea864700f44b58971090a25da175c9ff14321efc5114257819a025c12d850107a21a2c21591b68447142406680970446036428480cd012e148422784670e7a0bc421987951441088e146897105d625fa0dac32309fe0c043088fe6819b03340da8986841b13bc2848256836b0334111848b0402259c4c4820d05fe26144c88f63090a20dc4c58f8d04ba06d2106c0cd063608344cd84ef06be40ca106c0cd0916259c10089890636088c229825d130a4e04106448b819a0c6c006845385fe05e42768f73131d0f167b981d4853b4dbc0bc41a783aa0a744ba40cd819a0f14146820108a6175c4ea896d034e2772229c4a10e810f1638e83ed0c52001a1a4c5d713aa09a44ee40cd88a6088c9e180cd0c12238c345848b001a0c7428583490942175c4ea896d139a0bc411043498446114c30488e327860334345848b001a286c18e850b09d617fc8f487e10fd63e2438783c5022a0d244f2448b85fe4a74215c0ed085611be4f38c0313ed114e1f68007063a4e5c0bc420d83de0c6c77b82ab02f220dc1d884c90419088e28482231332261c8b1883d0f8e0ae429442c98e8a20f48a242238592276c11187b4889f27f44f986d11399111e0c68988819b3dcc06644418a0a1c8a215c4eb0dfe11ac34643df85ba0f7a20fc9ff04d227da205c0e702050fde186897e87db000c044800c878b1cb44c543bf801a25aa1c6c2ff00190d1e4b7834713010da61a3899a86c318b44b7435f8c5626421a2c44f13b90d06354871502d10b6e16d93b4867b0aac1d843358a0a) (q (ReplayFast.packedGroup 6 0x6ca07dc1c3004503ce19284fb091a07dc94c81970ade027423b852f09cd03ae4fb8699074e12d44f8400d80f63e4427d830b1ee600340b5407b800627ac03d8023060246ac072c003135d0386358831d231d02ae18b827a80f7000c287807a8047008c07091bb139603848dd802301561a8c6ec80ed01ca26244f383190eed039605580e12376008c8d489ee815703847c880ab01c246ec01189df00a2279a055c0e12376008c4f7898913be0584288831913ce445c41b87c1015626dc1f789e4815746dc0768f7321fa278c4f680ab09e20f94121858707ce4432070c00313b2468c01180e1019e0c1c07e828901b61a2c18d84f300124c7c95b40e18006033c8dc8a3481b7000c51340cf800627aa057d1410306025e16c9292807b13ec28d88210b6a05aa011c0231f22000c4ec803d0006025c77b40a3a1da289a04bc83716fe289a01ec003004600f44ec86a313aa21344e6408b8a1e02ba01ec0231f22000c0118a350a1e00f403dc0a313f500f6001831b0a1e289c8db80ed143e18ac35886990dd620dc41c883b0f823fa43af8faf045613c40828a1522563dcc9e180bd138a01ec519403b8942280a011c023007600de287808a804700ec01182a90d2e144417c8685006e445c27a883f14221c3c7b989d50ec6270201dc03b019e0c0404b803c819f262c01180cd93ee032627981a08077096c01182f900061b345c18997000600ec513403d804600f44c389991326143c2c79162807b00f401180c9139a37644ea80ed0835032601e802301920abc6ec80a501da14440668f7305f20a1c514819b1381033617c828714522ed450840c9807a008c4fb84f313fa13ec7ed8287105a03b43ad882102d602941859169137207bc3f8405d80063f6c87684f5175100f600189fb063e0b0c4d74023807a008c4c3851100b900f601e8023133602c628880af8d0a28aa01ec0af09f600f4011825b0dda43f47ee8d5305a2100c2bf86a70d02140c3cc868506f902be0018023132e1444051c0030d0a289a01ec023007a143c02ec68513a900f6011850f0116017428886851451008e01e8023220e022418080978de60642044c0031469008e01e80230146022404b8b6f16da2b2c34c83a7096a2d7a04bc03d0046028c044899b014600f401180891fce02947b981610a1e096c51b89c90f7a0bdc1208837210a025a044c4ff01122b32051c03d0046000c9a984ff159a03d47f380b1004e028c0e38af88147000c7f380a51ee6265c0b080030a1e289c51989c522c60bdc1208699106e025e0ab820b0761008e01e80231bb203b48d4809716da2b2c28f8b66812f00f401191a91bb203b418d809715ca112c5774097807a008c8d48dd901da025c5db8bad08622ec204bc31b0d3245bc27886d916410226378811101ea03ec3f480928047000c51a91b701da000c51389d90046285201ec03d011200242fc89fe81133dcc8b480d7131603644e689f5023640d2043c1ef01b500f64ff91b7001b03b4006402389e203ca006c9f71316147c4f9400993f6000e00680030012063c0c68967099e131c006c03d000600240068089000e06340518993004601444cd4023801a00f40518022807b021c01e8097001a3dcc05789d313aa13144e840af801a3dcc04384ef0112001c28280af143612fc50840af807a00341858087012e0224003828701da180c0b5408780120034044800711b20034044800906563dcc9cb80070a0a148441b883d0f821f1c29186c102ee46dc977818480bb090c3cc403d80060024369800c8047000c004818d001a264c04480070a0a46e434284468013008c0048003019200f41809091054a021c0ea818b1ee6033c02e8989136e039417d80070d6235bc4f34087810e3dcc067896f00bb0c0484882a500ba0394148800680bb017400140878a6202bc06681db010d03364b780cf06020c840f8821d0c0e4a441f840af87da02bc277811919a1021e067896e807b008c01e80cd03aa3dcc067808713bd033601189708193008c00480c9019a0384072809703ae001a070c003019a062c1008989130e26447b188371f1a43b408e40cd89de03344b680eb12ed0336100896e819300f404b8023010f25c426781d7001100f6011936d0005008e8d18009001a00f40518f73131605841a58022807b00347b98089000e141427789f3139a12fc4fa4023801a022400389f708d63dcc4f9830b0a0a13bc220852313be1f843f180fd233a1dd47c68289014a1a2c85c83e70d9d00260048521004600f406480e5019a021c25d40cd8192277404b825b019a26040da81d4819b0a340d740c98006266c0c591a3130100f64ff80238a42008c96793c3001a0fb425d4023a36e03b418791df0a1200f40118125000e021c4b881d51ee64b8c31689b90d16277c35882ab05ee0306138881910363e143b591850dcd021e051800c8047000c8db80ed0a02262c4fb936d063a008a01ec9cd007a133c4e6803d012e27d4113862b1ec625c441d828d23a21c3432e89f2807b0c6c00191b701da14044fb936d004713ac006808907a20d4c00340098a12000c0048023060228dc01e898103aa062c7f387d70162266c2d280070ba2288c3108123225602f4066403d946e142414680c926de286432489dc804727fc004c009004603948d18e728047000c8d1830f010e) (ReplayFast.packedGroup 6 0xec0af8a07021a263450290eb069d087e0118a0c83eb1a941ab8e58812700ec3678695172d008e01180930de227c20ccc36705ad0436049810d0de20902086ca0d0bda2802049c02313e213ec12e82d902d60b8c0cc815f0642281c049810d1cba07d410f8a4f1c46193c72b410d8c7e092c086425d9ffa090601189f08333008c0cc89f083eb07d42f685ef1685008e01189bb04ba280c4d284850386273a01dc4f309ea2e5a011c26904ba283401d802312e6219c50240238076096c011403b93c207f412e826b131a090401d89ce84d70c142a880cc84d309a412e8a03131a12844e781c3134909a623080cc84cb1ac4003425d819a0cac12e80f5097909768eb8a0684af4b840034241937627840148e12828b09340a2813d0c4908fe54993b68473143c35882ad033508be8dd8022845b194c7ac41ed862e07b2114c3e10bb2156a113c021060e18749d485e68447068c1048751100a235a110d30f0231086610c89ec843b144c08c40fd856a03f20f4c1e90b9507ae8b281ea8437153c9fb42198d2e36ba109c40b09cd03a60748d60841b0fac6ae91490245082e2e987070c79081e09a8dc88403050409d8db683f7339409a8cec83eb2e6c2f88b4883df0dbc94585e083db0bcc2ae833283b30acc42141d79cba43fc73241779a76109466c405780ae1094748839b02ed0756257911a836b06d4380888311b900ae549930b005506d638081b507420e4c69441b59a360e6c77f402ba2be0dc486d802a835f0d9c7099298835b0cac07a4187830e4512092c3050509040e09281031332065c2308a3683370c5c0f64197833627b434b819713fa040c4cc8a2909e6496441587c3016225fc9a484ce8337040c4cc85450249065e081815f1331040e092810312fe042600684b1000d040e08180070216065c0848a37031f0aac0c74103832e096c099819b13fa04946ec82af008e040c0848a370d2e0aac18e85170a3212bc8c790a70d56069e86f84ac820711d4081419b821228dc0cb818910ce28a20a5c325067504260cb819b13fa28a405fc0ef0d320a9c0c4831505e2145c99b8e9b02921df43bf83c302961abc084876b0e1600c4135828b0ae602fa0cdc4e902490666181908c832f26c40cc81c3032d06664f68125033606240cc419b93fa1c5c4f64199a37625fa0cbc9db094228820c9cedb26c23b5a0c8c6b104561f447e3418f8a1e1ac42d3418d855a1e120c5c10b222e061e3e8822a82ff3e147c981188253152c0944145849a05144358ce6828b05146da8db282f71bcc72d415fa3ae057a0bccd35027637ea0afc007001a1a8c25d404982f2045c02482a501f9048609b84a1023103f600680fd060e001c22a812102be12cc9f14179855a00220bbc425025505c62bd85810cf1053e1d0814e82c307742a1415b91c60c3c6b88fdc801746ec001c0030015055e001838a829f000c91440c58006031209bc00313b104ae0018450824b000c51941238006115a08fc003132d047600189c48233000c50f4117800625f2087c00d000d03ee67d80f7826e36f207ac4fb1f4a02c2079c6c90d96137a075c57d241902de30680b681d321bc10282071ab1032627d927a812f0034003811f012e4732058c00d000e12c4024405d80ba2b3c34a8ad080bb1a5c13640539f9a20fc38781748093003400380eb0092014c02e91d700061a945c18e6501f607a49e8405d80921be4029c159236d01260758049000616bc4f580c900ba289c029882a809303ac8db800f23be045c88d80491aa60b448e987b30cd2056c079404981d6012447186670df50126075811723a61ecc336800f0d4e19fc2e486d70d16477c88d91b701ea008c7ee800d000e056c0a78049036601d407b40498c7e3f74024830f0a021b1c0879299013a0d940e180e9019202c2075c00302320474075800d000e1a945c191d71cca0aec9e8402789fe06cc01383df02d9047608c80eb01f7032407d41198df203ae8db815b236e05640068007004646dc07a8117045e477c7ee85010d8e1074075811918260d9404e8075004d04660018b16822f003417e40fb80061a942ac40f38192000c7728ef31a2a0e8450440eb8006120458540b19d76366405884251d7103a600189fb138a08fc4ec40cd80062822064c00313d60aa44fd40b1800646847348ebb1d6e340c1d092f08147028c59486971601028e34a86991609017600189eb014628d202ac1f509bd008e00680070962000c01181c3135d008e00180231ee627ac4ec8a3500ba20947c28f63143d008e00191b701ea3f7442f81c7135d003600680550046070c0cc4055801a0c1c01181f100a901ee4f789890836279a006c00d01f62682006d1a3001900de287831723250036066800d00f63e4401b80b10d2e0aa42888315232502c6011807b064a03247c8899b004601ec19280c90161033603d8f9113160334011807b001a0c944ff80c989f60c3c87e85f90dda07dc0748d5303b20b42006c00d0d9a1bdc352869701920aa477c82bb0c4d032603d800d0d9a1a9437b81d31f22262c07580c9171d03ae7328f91074e12d4503400d801a01ec7c880fb130500360068023038626ac2888684801b00340758b9301e63f72075c07b1f2203ac07d8ab281d703ac03d40f3a36e03d4011811700f646dc07a830f0d8e03cc0114117839a))))) (q (q (q (ReplayFast.packedGroup 6 0x18c1c482fc82cb1164162800301aa3b020aac0091042038c28d84fb0c2a3f74031833902be106481186a523ae019400182c501aa421475f4065882e10541ee815520420222031c06300ca0594960882080c7146c8a0818300c60b6496241438696051c0a18cde8697340c0a08dc68673158400442e19a1e022203ec5cb001e170a017c02f00f9098e78e8f370482352203cc069223d003e0ef800f0afa15ec2bb85790b7a16fc03c80830696078486f832d03d60d241238263106a0ce432289ed032e0b847c086f686a70d1c7194339867234d21a5c00f00f215ec2df81e121be0bda196c34b1d890bde17b8f10848f3b8477382411a2101e60f080090b7e437c0ef857d0af615e42de853906ae0d6c1af90df05fa0d4c322824700f2090479b823b0c69091e68a8d0119f635241968205163618d4123875086bf0bf42558ee51d1a34940a3835100b63c121adc5390aee437c2bd831a86af16f4081435386a6352a03cc031048236947758e991c8a41bc3a7807886a73c7c1208f3886a300bc8fc8420869f14e4004434986923c2219cc3391e150d3624f8386869734241208ec886933c8c1208d32868f33d41208e3a80e71a5c03942bd99e20974718400f8b7a040c2df827b0232283c004800f0d9a10e42bd85770b7a1e7c27b84d70b7e09ec2bd800f0afa15e415e90df087207840f542bd8d2e279415e82e11f01003e2df827b001e288a1a2c3450442097468e43459e0209ac695415982b212f219ec4f922fd0cee6778e2904d6389219cc24104d63c9219ac7990fa61e12198c3310442097469243319a5e09ac78241eb83d63c9c69b82411e190c8e134827f1a6d0c6e6a38f3304823c6a0f5c1eb1e06097469041eb84d607aa18cc25f19e90c161d78370842f012410b42fb85f60c1471a82211c790c16134824b1c610bfe0c7813500750bf67638ecb0482342a17dce3b1c66089c72342f79a76090479442ed8cfe4d02116c65104590bae0f883251c261f3a166c09105990b3e167810280ab14fc02a42e388be00220a7c651029d0b561fb8970804b00940c142cd8b960b3416a41eb9a5a088469b41b78352495c0db81ea85ab33c467b822719e50b4e34386b6859b0b3471a82411c790b3612f827f1c610b1e22c8002858710142048168858310fc081412ba0fe04aa15fc32b01ea000c0c4898e857704ec72b42b99c02052215acd3f1e820974796417182e23f3a07fc4f301fd0a760a489928523007c8558ee284c3002428c8007001a25c44fb80090a32001c358851b1316140c08582611f59008e024802302261e82146c11d02050a266ec8008850f13d415f428581ea00220cdc50f0d62066a03ec39100f904ae1c8812a82470e4409142838722423a011c3ab004509fe1d1802284f7110c011426d8876008a135c3a1004509a61cf802284bf0e74011425d8736008a125c399004509061cb8022844f0e5401142218726008a10fc3a50045080600e822683f708040fd40578736015a015c3090055014e18b8052843b36244b641f783e207da106c3c71d3907d61cf820c83b713d428a414f8062053a0c3c317030d03ae2d080ea836b045c2c841ab85be0d420cbc117275d061627d882100823e820bfc345133505ee7b9800282df1164004411389e2044a0adc6d912d105263bb82830d2a13cc16387c3226504de27b800880eb16b403a8519200104866a29336823f0ab41c0408f802e0074047411d8b66008a08cc4490045045e27c8008821b008c3ab8e3881fb160483140e586f6008a06dc17106ed033e28d800881831e5c272409f88ba002204dc9ab136601444d1408d865242b4004408987aa06d4011404986b6008a004c08d01fa0304004809b01b601240448051099d0126046809b064e03040048317043a012418386c70bba033c34580e1231e001c35592d9025a027c81588c52551033e04d808d060e1b1c2ee8327018209440c28d530df64b8c28086c703ee056a04dc0c100120c5c10e81170092047ca1880cf256a03b406d8fb902920224082809b064a048204dcfdd0182002418b821d00920234128830705da026c072868b050230848c740e58a0203040468307030a354c98a9298819f03040248009023e50c418a91b701b63ee4044408d8232033c06080b1022e036c0468089114a133a046c0e50206046404680c10162070412f8fdd03b6007419392c281cb030400480cf0162045c15382f1062e0434198824301ca070c09b410d818204340044119819e030400480b1022e0a9c178811f286247943bd817f0182002406d80cf0162045c05f811e821b1dec7c2822081c3143c8c9408d811a070c072408d823a04dc08c80c10012033c0588117054e02343b140cd8a220382060c6d901c9024e183816e80770aac358850f0181008e066810912e6024c086824102be281c12b8241019a008c28c803b141904360498023048203347b9815f140e0c044dd8a0525ca20947c48f8524563e545018fa30c4205ec0cb40938482057c4c6403b8de246d42314025820a063a011c2410602033484a8a0b019a043410f803b0046024c0d589e0804720b43d58825043e090415780a502be043412584f518362b7c7c28f89007609040af8a0700460434014863f24563e5c05e81f50c3200944e7424b9f0a09040af8add1f262e5201dc21f0482) (ReplayFast.packedGroup 6 0xc84003848922724f04358816a864300a40de83210036456c1b2432184aa06f4014900b0aa6190c3078018849f1ff40c1806f049e0ca41c1836484db09b4005430b8486261a181c04105ef00fc13b42eb8246452498041d58af6075213dc27b020506b60058103087e27d2004c1ad001101ce0398008815f02bc00442e99fee0022173ce0f0011021e043800880eb01d40044185830a0022172d17f001107560ea80088193032400442cd8bf2002201ec03d00110b2e1d68008858f12e400442bf88c6002215cc2cb00110ade2558008855f154400442ab86e60022154c41900110a9e226800882230444004429fa7be002214dcdb100110a4e87e8008850b0a7c0044283855e002213bc8210011099e28c800884ab14bc004422f8a5a0022116c4af001108ae3768008843b1bcc00441f98de200220f8c53b001106f629a8008836b14cc004419989f600220c9c193045a1ea47a2402fa6021a3c01741218846165c090416b82d6066469c82691a81066613f826b1e8505ae78a8d23043e3c3a084c009021246ec26c816b00520b1c00485390d8e313401483cf079a2f7409d8147185e321c84e943f05363352084c009021213640b6816b008e1b1c32390a7268a00a422c86a50332000a059c00909f60c2c0b58009016606d418581f1064a404c21e40b38012070c11780b3058a06f40fc81b521560ba4172942f0545083e42f8160836b00241178647036907e6004830b09f605ac004822f0c8e002421e8009045e0c2c00b84af00520baa0e7d14b001106d6004830b2295041e083800a82c3402400440b380120dcc1858321234e3dcc0f886d90b720abc0598ea1045e056c0b08293052e066684290c9188d063e6a38f4d04ba3cca0a5c1c3038e4292095cced19f604f468a412182560a0a08cd0370945041e08c810281eb12c400440f18b96003c2e640b586620bda039c6ed020d00961558072801702d44f1800b0e2e27ca005c0b513c600248dd8003001600944c782ad01ea286436380f10ef6479417989bd21fa384c081863913a103c605a89e3001246ec00182ad01ea28643638025131e002c12892e1000e145c1838f8522e21aac12a80f106ce0a640e681f9039e052c2c684e3237e06d2078c025131e002c7c480f1245503d60058025131e0c547dc8a10801702d44f18025131e00240c4800a816b009400480b513e60afc50880b5001203d400189f305520bc4012898f0a2e3dd41ed80be816b0c048a689a6804b0c9c0128a190c0a0022012d1d7000e07b44f180090a3602d40018327004902d68eb810e80770aac34b8261019a03840c780b5131500de0048037007600dc4dc800d000e087401b89b9062e0ab4090822b139104861078267130a00dc4dc82ad00121bb40818639136a0034003830f1382002427c86c7026646dc0cc84af04ee26dc34c812084ef07342d142678012099c23089c884cf00dc4dc8317055a08ae7dc89c0841f270401b89b9041e27249b5800d000e002401d8ed910621c3c1568317066608760c491d71309083e01b89b9001203d44b5800d000e083c00484af055a002427c917f236a0c3c6a991c7138226f402492d71dc9083e4e08d5305a215fc01b800901ea25ac27c800d000e14644db86a7076e03bc340820f07f626f413384af00920f8416b8dcc841f0cf40044121855a048408e80be806f00dc4e4831f060646940044037801a001c00489c123ae261418e851709e600dc4128f850dce1aac1578dd9008e1c5c8d1831f06ba0adc4ce40379fb61c5c4db400d806e26e400689b71382205400486f10572272201bc037136e0cac0049175107a1d140f6898524c600ea0f6c545001100de01b81ed12d500de01b89c905e200241878551114226120f6c00d050900de34b800d13720aa401b403b81ea25aa006c03b001a25aa01dc2ab03da002401d89c9108e03344c2403b83da002417c8e01007507b6004868b0d2e04444e4416585ce00220aac1090011041e27c820e81e3283c06189d081630c7405840bd9dea3b941138eea81630f640834087896a12bc04384b50bf2000a043c97902b6001c043817b0a0e445c41b8f8d016201444c040b195224b94532408782b6001c358850f0a36021c548814901da02c44128f850f921b9c11580b586224ae2058d0ed01922a0a043c51b000e1ac40018051030e04148a08183017a0ca47b9821d150229c40438aa281533eac0078728812f00248dd8003012e02660c489a2812f018c4c14065a61e18847e540638012025c0af8063103e02c2031c551012e02d4183815f058a025c27f851b1ee60b7c18782d903060c1c05480e32046018c22c845d02aa057c1a08065013203c20aac3fb0b8e00d2078c2d9060e146c0aa8182813309dc074899c80cb146c96490070599018e183809701520b6428d818301c6408c18790af00c63dcc27f841923ae019204bc099001208bc27d8096813300242a28165001202640af80f102ca02cc8ef8003133a26cc4d389a313420a9c0f641659fba03c4001815f0d4a0b1406a865882870d141a440f18012057c19c814326d217d407884af0137026c003414386720024057816502aa13ec949816300c6000c0af82c50285059619c800909f642bc0b582d7253102be27d851b015d02d605a809882ab05541a7815f0012059441080e32046)) (q (ReplayFast.packedGroup 6 0x40dc04e85a30165019e0588155004201540238109036a08bc1098163013e06ba02ac01b02aa0b8c25e80b1013e06d40fb822f021200840ae82851fba0b6418382d70d4a034c02a8159042611cc02680670cbe08f2033c23d0cc6162c29b4055803600840aa8285060e0b5c06982d90162027c114401b804202c400d809f00aa138475283e122b6154c009801d036a08bc1a782e302aa3e841a0867080ab004c00e801b036a08bc084809f05c605540ac8213097a3e8423992950c0e074429b8054804306d411781090342019c0588155013e000c0f381690192006c010809d09ce059c0a281c30589059e24e81308177400c11e91dd05ba02ec0b341a1a6ba0054058809f045e06d40d081f3093a0c94114815883e7019c0588155013e000c0a281550386032416241a182aa0b8c25e415d813e0b8c1634067836a05541718067223e4af40b440b182aa027c0018439001605740d081650312273405889f48343261c04f899102aa000c0b2898b1ec620dc41f8f8d0e1e0ab43b1898505261d1a0aec15d034205944c541a182ba26444c3809f0016055400183131ec6121441b883f130a3e3438782930e12266c4c1898909ea0bd44578407256d057604f800b02ca07d40f98155000605740d0809f00160664171843904560d8c15b804913aa104450d415d813e002c0b281f502aa000c9158f89006e1dec0ae41f3857a0a4c9158f890ef6027c0aa8003076607ca15ec29302ca027c0aa80030343068414ec0c3038907d621c89cd082227d20bfc26103120cd2068c0d1019e0c9c14b818281a3001c0aa82c5038609dc0768fdd02c2170415282e30c7e421484e80d1006e05fc6d58da91aa2367c0fa82031b4642cc6c9417f82fe033414e42b58e0e481c35b41d383a60cbc02e429b89ea13c4515425f931606fe0288992800306fc00041eb83d644d415a829b04be092c69b429b9a5a087c7934215857a0b0a0f4c1e906a5068618e89f5144606241568fb9143505e65758c0303da2e02088c1a105f626440aa8003020e0c640d082fb132205540018179031206b4141871702220a6c10a871885f705e4160c30f055d0686160800a82f305e400582c105f60684574810706060c66116825683430bec181800b0582041c511899109ea0c640d681a1065308b400343199efe1c9441842fb8872057c17d43038606057c21c82fb0607002c160810702aa000c511899109ea08b400381a1031227d20d0c7170342279217dc6f705510b7e13d8976857b0af412e821f1c790b0e71d83191c8d079e30080bb04ed06fe0df8dda8367191c89041959bfa09a46ff4181819e494a0a9c18103060ca497940ad815a37e201fc19905120c04323859a806b00fc0258267025e049c0a9819900520b1c01a827682a71c0c0ca804f0b1a06cc0a9404b821e12f201ac04b0802446c2a7803482a7457c3c540e98d4a421414682b4811f03a401b403f83ce054c047803f21a1079e0f38088857b33dc1258cf2848f0af4181824704ba350a15ecf451e52097c69d424784960c0a0c2c185065907a615e822104d633ca06ac2c501aa091a0e5ce250442389a0c2c185044209ac68341859a0a09747614017802e00fe01f81848287194c0fa414181ea050486f8143226a067e02581e8828303d486f81411a5634cc1258d3c8283050410f825d1e55050679e825f1e4503d686f834705f60b7c0a080f50396000a07ac2c301cf06d41178703009e10241fc819f02b2153c1a280e701ea11da0a0c34b036a08bc099814106921c0c20483f9068a05621a5ce3f04be394a1a4cdd704be373a17dd0df05f617943988276868f0d3c6a34345809e039c7d0434180fa0664009801b02b2027c1f085db206e153430085c90ad6191a19ec57b1006405a190c00301ea12220b5c1b5045e0fe40ac849902d50b7e16f8f131a3a097c78042df85be09fc1138d2a860b0114182431b87f6116a17ec83505f90c560cc82e486073cbc10f8d2e85fb0bf4322826285f70d3c18d42df9e56090469e41e9809e09da0e5c0f506de0dc42a7854d002e11dc11781b5002a0f840ac41bd8b3e01f209ac1351e5e3c1413f8d2e82d70e1c8078555003a11da09ac135044e097c692415989ce042616f8108826b350c1208f16815b37dc1108dfc815302a40f38135015240bc056901f069e07a40444135860602b4054834f026a1d5402381e7011205847ab4135867a02b605481bd069e00a43338135015a128c9458089205e00548ad40ad815a12f209ac1e7015100ee4ff803b13bd02b633380a9069e03d40a9928b011202b4132816a815305e494580a90cce09540de834f026a0bec74f802905f605641b241c5930e27344ee89d5062a0dfa0acc1330052071209ac133097a02a4099866725160d3c01481bd04aa08ac09a815901120d940e2c5d522b6100c30780151f4105660489121003600748ad84e702b211cc0c281cb0a7e4c1a09ac133019209dc30085892696421409a8dd31b9609ac6714135828204d467540a9820e0c841a780a9038a1d2417d81e98b4201f20e2ce3b068e33d4719825f041a391a054c0a902f3055400140a9820e0d3c1a080a900fa172c0e2811b02f237ec0f4813d1ddd0d060998321069e0d041a28150867b0cf40de8600868b0d3c190830306834a2c044433da36e1862190d0c1069e) (q (ReplayFast.packedGroup 6 0x12f42528d4d201618ec01c404384fe087c78890c11eaa1ae49248f52806700c42d78247005216a4021827f043e3c447aa80330c65010e2d782470b5200a469d8d4d04d2349401980398d72352a019c54b0aaa05548e986a1097a0dbc08b82e907fe0d92018c0311a8616840188d43006634ec01c8d2f051e00c46a1807d0086196c6a48d3b009a3362021c0311a8600cc69d8e9d1a4a05041f4800a80730de474e8330806700c46a1807d0c7e010c69d8029026e013c1988d2f0e62440c02c80e5027e33940f2849b04ce030468084e7031e342c33a803907ba4fcc019404f826e013a021c0311a86055400181370b42010c0278d2e808700c46a181550006168403e8d3b00520de4072833104ce03042bd910300b244d4549939b031e019c05b8d0119ae08247fc8a7114d61a546a54031805200c47a280570e621ec4106833d1e52010c2d08059867a1f6407282670182048425640438052083419e8f290af60554063859d01e2039413380c10936103c89a8a931e9a019c6b680b7010608247fc8a7114d61a547a940318062010c02bd0df0169010e0aa802d00860b7c12e873100ae374402a80591e6e109c6d28ecb0cea09e46b485a100da440c46881df1d3247d477582030e26406c1c7405980b2196c0c78ecb06a22a4c74c40579d3a04dc2cf804f869a07c2026c42700a9010e016873103f603da018d0df048d00be0aa815a805b00bc6fe801b005a05bc0188dff008606f46fc4043806237fc0178dfd005a05bc00d804319da09046fb85a10fb1010e0aa80311bfe00b40178dfd03c20282018c02f1bfa00b40b78c2f02aa08bc0188df9044e05646fb403182aa00bc6fe802d02de0f8c617815d077201a430991391c0a4af400a8043053e35546f8831b0446380a016c02f1bfa02b402b8dff003630bc0aa822f036a0f3c0018de119da07ec0a38df5005a37c413e804d05ae084c1f0915b1d4a0edc70182e71c0a381c3208218805b0554001802f1bfa378405683cf03f6013c6fb801b005a0b5c018924503fa4a546aa8fdd03460202018c02f1bfa02b41e78ced076a37e402d804f1bee00c40ff8752805b02b40178dfd079e33b402b8dff045a001c0aa80031bc2051c6fa81fb076a37e40278df7185a096c140809d1c0e1d343a986b920ae407401693f926020f6428684791f5a11f48a340ad805e00846fe4057805e37f400d83cd08c900be0178df700ae02b42bd80cb1bf209748318cec819702b402b802f067a37da056c057005e37dc6ff821f049633b46fc90dd0392381c35c8e0880af00bc0278df6805f048c02b83e3015a0f4c67680cb0b820eec6fc805b005e03ac6f840cb815a37cc09183d319da053c7018167024602b41e98ced045a032c8628df8815b048c1ac843904d602b46bb8cec8197016c06980578196048c1e980570195048e0a181570245050e6ff8d55028637ca0abcdff0ca637ca091c439032a37fc1ac812302ae0aa498641579aea055c1de8df8824710e40ca8dff19da032c01883e3209a45240914167a05a3812065cced04d60d6421c800b07d2380c116811100aa032c862808881970eec32d8df90846381202bc1550872015c1828df7032a07840484057887237e4056824b079637fa027c22d02aa0f246f0804f010e25e44bb80070322040a027c3c71bfe0ebc6fc8593078237f40aa8ced03f6051c0278df502ce0f8c09b836b00ae07c46ba80cf01960b840b5d0771f41032e6fe91611c0619347ff8df104fa032a0b3c7f306ee37c42c08fff0c9a380a0aecced076a09fc6fb815d02d60c840fd8de082bb0ed4073827f1bed0536817814d05ed03d60ac82c6807b00f409a85cb00fa003c2a9888b05fa03d20acc409050a09dc18381b0829700dc03fc97112da045403f40e580aa039400341458d6215040a481391add04869cd84d48233108c1108d1e813f006c04f8a93082e4a5c1089282813f006c1e3809e81a70f8c09040b19ee64da204fc5b70b76027a057c22d012102860b78090813f04dc26f852b0bfa171204ec56903490236328864b1ebd019e17382e905d9015602a801b02aa066403382e5010e12f2033c055198e019c18b82ad00aa006c154819905ca001c8ba80e1107a1a2c3a28d5324c606fc575406780aa006c154819915aa0b94003818b1715015604e8055043a019c046809f143601440c58b7103da2b5204fc69705f20bfa046c15501422a32033c15512ee015400380670312475c4c8405584560554033808d00aa2a8c5d992e102f1015604680670456055404f800700aa02860288a9c813f033c19392c900ce0bd40aa809f0472300c001855f1509027e003808d811a02761158a22811b019c18b822b02aa0bd450d8fb91db2027415282ad104a02348eb83f4813b0bd418b8fb91db20ab481291d71485023653b8b6b06fe2da2033c21d13e9015615692e103360bd4575403d8036040a010c465003700f400d8063033200840a5816880430d3c01e815505c6006c0848199019e027c02a92f3097a1e7401084a280ab00f40aa801b0332033c04f80550f3a02bc99e8f7100da217a02ac1990cd642d201ec15505c6006c0cc80cf011a1ff430a803d008e12f408481990d060462010c0cf01420894139915b0a9a154c33885c903860c9c947401b81620aac00d81b5004202c402a804700ce) (ReplayFast.packedGroup 6 0xc0418f825506850006133810f0022004c000401180220074000801104ce001c00f8017222e20f43a2817d020a0954043800e803f099c00f4001800200441338007005a4b8400084c1004d00b60088267000e040c00b817312ee06444bc4027802200761338007019e045400b92e0800300440209279004e004418e800104ce001c9428017000600740bd82d5038607342af82351b31009e06780d704764d7483b8231046e155c2698fa0803f004418e8007059248aa00bc18904c1004e0e180148023099c00380cf04c2259c18b82ad01c21a2c00882551aa500468ba873b106d000613384bd0002004411592d70bd230e2008c0430002004400a85c1003601d40b081dd05c1004612a80010036010c00a85c1005a007c03a80111c8a394472b80c51b05004600080150b82006c0438075008600b402a84d3002203f4687819f002642d40184011800200542e0801b00ea022400b80010036099c02180150b8200b433b80750112078c008863f09a6009c7d0820101a1009e013820127521a9484283e31ea60bac78f4027810a009c0e1820a803f006c00f8054805b033c269907726ba3e84687930c803f01d42f9400184ce001c067800100d2010c0008255045e0164094900d09ba18641b682a504ce033c00f806b052a0acc85381cf05de0b7411e801d22d2015a00fc0430002095411780590252099c2e386b7201a001c0168061054a099c00380cf003e0134283401f8206099c003810b00ba007c7a8405d819e040c310899080b3099c0038f7302221cbc3c786b709050006117825500860a94133800725ae354c8db82c50382474c323900d21f640040e1800122d23dcc08886b102363d3a000c01d04ce001c00081030236007c7684043852e010a026c04d04c1015e3528267000e033c0e98e6504ce001c067817e80870954021404da6d625e407f89808087010c0b784d309ba104c1e3867909a613740b78413078e064c0814043845e010c00a82c50222025c9c886f71ca1010e00182b304aa099c00380cf05720b4401681110d4a042c02e8f528083099c132401f82223dcc13080cf031226440298984803b040c06780d701b214f408a82cf1b39005602682ab003e0c1c1878055003a0054136815500360b1411a86a501463bc200fc01521be005400e846900aa09b40aa80910006006c02080d4802b005411690c4802b0074026815500ce016400f82c5060e4b1402b830700360cfc0cc8093002a0d9c037804301e5015e0aa801f058a0c1c033804d00e2066402c92c500c6424c2d1801b067e47741b380f302e2010e2dd8088803f0134033801b067e08b40388059003a018c0aa8083011e02cc11a8043061e0b6c00f806d026206e431793a90102186c2c08056808701340aa807100c6023c0598007003a066403e82a304b201cc021408f80c60c1c81590ab052206ac23d4083809a019c00d833f045a086c87d82d301e6020c1838e13253d020e033804d045a006c19f90fb1aa61adc10d807102aa007400180b3046a06ec15a8675054208cc2b7808f217a058c1264081a752023a03ec13121564bea038c3250099010e0aa801d0006018c021802c80df006c06d406d82aa01ac00f8071215602ea033c22b045a00740318199009a05540368067003e42d403780b307e501be9d980c880db0074026819903ee015400d8155058a025c18380c9020203e4238816d033a30f461f90a3084a2fe2033c04d003a06640fb815500ce08d41838e0d285e0a62033c155003a000c0318035000e3774021c10b008500760aa8067015e019c116804d00ce099c00d802900da007400790df093a02d420691030c6219d2036c15500c600d400d90df042900d64b480991305007601a8067009a22f402a801b0cce198486f8141013e01b400e8185040a00da036c19f03a900d603386b50036019c133854f0aaa172401a8473034d01a64c1896913461a244d94067859a026a02dc55f058901660e6804c80af055400d800b20a20d52026c0630099013e7b18054809b059402a8155009a260c4d1818902f6052a026c04d009e035c02a81551af2045414e8982809f08ac711404d81624da414980551306035c00d815500060a746be826d045a001c9668982808b030c4e640439326266c028898a8083025c0f4403993aa090c4fb403387b21242018c13b00590076041801d04ba046200eccfd04d63a02009c1771a5d003e0aa80130062003c00e8033005a395c01c87fd279e033c0a9403984de0132019c01b05190076009813301220774099800f00620074009802d0066010430980bd027a0432019c02d006604e409e8dbc8067081c717400f80260554048800f0062006c8b24031862a012a00ec155002601140a84013806206d4009854b003a039c1ba8168803b00c40aa801d036a08bc014802d006604d4127804f00de424c9ae816a806700c40aa801d0036040c0de883504c618844bb401d802600b400e85a100ad007601880330026152c2aa802d0b5e016409a812b0b52440401c8d4c802700c40da801b02aa00a403e8043026a11941c3900b053e007400983fd1f41016613f813b056d015e15d8d42809f006c081811d1cae01360538dac808700c411781550052039c0198159000500ce01681fb01f500c601885af048e00cc0218d3b04d234942d7824702aa)))) (q (q (ReplayFast.packedGroup 5 0x340058103006e45a42f891a11d8100c600881030c72267a017c00d0006009c015830f0d8e06640e181af001a000c0c482ad065602cc06e82c511c100ae156802a805b00340018027055a00b4015c9b3038600aa016c00d1aa6238c11680a8805700440c4832b020618e40e2402980020c9c0c191d7020a061c0034027804e0ce401b40278022003400182ad020609141798785099d00564c8898905e215c2006c001002200541958137001a475c025816f03e20b0437b400d8022009c0068103023a00540aa802905be25dc06f8f73061900a60088027020600541958155055a062431c8f73006e19bc4e980ab039a070c02d402780220034081811d002a05544b38991055a09ec0298065006e0c2c05980b91f6a260a006c22d000e055400a8f73001a00441798103048a0cac01389770f0a01fc0e19050804f00441798103048a063200ac01102060054013800702aa25c44fb818b13160604082819113e9009e11680010022009c0aa8029069e003c25380f5236a053401e40278022000400a815512e204dc0f891d70dee262c0088103002a04744fb89f50c423e4c13d883910761c2c409828b0caa277c2ef8251032e1a2c36282a5209e00ac0e19019008a0f5c12440158002009c0b78015005e001c15f918b054a0ac484280cd02be26244c988a51335009e025801580220004081822d0052047418f8155026e009c0fc834f05120a0c18087d70db200540488fd90562427484280e90426191c76a8f4108fe100c0464027845a003c093812f0b3100961838d4e803f045c0f74015802a172a00ec109054d006e00881d680330c7418b898a802f051400b81488027073c04a828480230054165801f0026262c0aa89710022007400d89f70d2a13cc0c58007045a00644ef86a501de00941298269064606cc6e94019802a0b2c0098019104a3e140e1804f1399006606480f9002a066400e92e5006e071c00c401382aa007400a82cb003e004c003805104be1a244bc401382aa0074013897924b220947c28013086e25b2013c22d0022007400a82cb003e0c5c15680270312264c3a3869509e6303441587c3005a070c9c0402d83323dcc300800b01da085a013c01d002a007c18b82f506663ee43bd89931f12070c91589d50186015200fc011002a0b2c8eb800702aa007c4b881ed0075007e18b801123ae001c0f6804b210a1524043401d8022005416589ff003a266c0f691d713de022c003401d8022006c0aa8981002a0b2c4ff82ad0c7e06249708007045a28ac05f89ef05660c1c06482511c5208fc19d80790395005e07682ef039d0046000801b022e08ac0f840018002) (q (ReplayFast.packedGroup 4 0x47c157898b0216445c066883710721a2c3d38fe92746177c4fa80231835005e004800d02aa000c4fb818b03da262a00ac009001a0554001801713ed002600d8009004e0c5c012400980220034081800b0d9a005400480372382286a004c0110d9a0054363800d0012000c15681030672264c0c486390056275200dc01102060cac122803700361b343638015005600e200dc01102060034195800b004e1bdc2f6802d0d2a006c008800d0012000c081832b048a00dc01686f70486062400e802b0052261a016c011020600e40e189aa8057384c0594027802a28aa012c011001a002400182ad02060a1c005401580120052011c4c3092d00560088027001a000c156800b09e2040c19580190056266c00a8023000e45d44268983106e20fc4c487c10e1e04940ba803680470cac01a822d002246dc0768fdd014a003400182ad0206002c0838049023a008c08980770efa206c0ba828b006e262415981b6802b0ab44c18011001a002c08189912382188401b8015002206a4006800b09e2040c0e182b303b2261c185802501da0cdc345877b0efa3e143e092da80570034001818904ae00340018189004e0ab4016868b005600bc018801103120ab408185170c7200ec4e582f102363dd201dc2ad06560acc01d81d901f2071c107403b8022) (ReplayFast.packedGroup 3 0x20e438588370f8205540018017002a277c42d801b0bd6178c4fb8275051611b41c285b10009006e008800d0016040c00489f5003220dc3d3801b13fe1d6460d40198022000400a800702063f3418891d50031006e00880010012005c4ef89f50a26040c3108015000e003400585ed09ea0be45da8a57139a262c096879c802f004400489f5001a002c08189f709e2005c4ff85ed060e0a1405281db0f4a1eac7c2882d1fe23f3200bc011001a00244fb89f5020618840d68015000e0c241168011001a002c0818021023a012400f8f07106a3c2a00ac011001200544ff800d02aa000c358800b02063f7418780a5002e))) (q (ReplayFast.packedGroup 2 0x266c0c583288013331c002400180020034002800900420afa004c009069e0044081811d001a041c002815505120a0c38b80470d4a421401f8f41037a07aa004c00502aa003c14483010e2e038c0094005801a0024005800509e227da002c011001a002c081800913ea1884289801910761c3442c803300be) (q (ReplayFast.packedGroup 1 0x40c00785ed000a00240fc829b00020554001815f05121c5c07690850d9e20ac385822d000e09c403d400f800a00240fc8001001a05540018a2b02be) (ReplayFast.packedGroup 0 0x8800d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33832 : (runProg 6 (evenMask 217) (s33832,get4 s33832 0) p33832).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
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
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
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
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h44 h60 h63 h64 h72 h78 h80 h83 h88 h91 h103 h106 h108 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u19 := (R u83 Z936 83)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s33832 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3800,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1099,(R (R Z4859 u8 8) u72 72),Z1099,Z1099⟩,⟨Z1957,Z6148,Z1957,Z1957⟩,⟨Z2769,Z7390,Z2769,Z2769⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z4055,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1349,Z4977,Z1349,Z1349⟩,⟨Z2156,Z6520,Z2156,Z2156⟩,⟨(R u113 Z2927 113),Z7522,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u78 Z502 78),(R Z4444 u106 106),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R (R Z5345 u20 20) u106 106),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6805 u64 64),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3319,Z7736,Z3319,Z3319⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z4749 u8 8) u72 72),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1787,(R Z5630 u103 103),Z1787,Z1787⟩,⟨(R u113 Z2554 113),(R Z7080 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1144 u88 88),(R (R (R Z4879 u8 8) u72 72) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1982,Z6252,Z1982,Z1982⟩,⟨(R u63 Z2795 63),(R (R Z7432 u80 80) u88 88),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4116,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u91 (R u83 Z1406 83) 91),(R Z5032 u103 103),(R u91 (R u83 Z1406 83) 91),(R u91 (R u83 Z1406 83) 91)⟩,⟨(R u108 Z2221 108),Z6588,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R (R Z2993 u106 106) u124 124),Z7543,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4560 u103 103),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u93 Z1581 93),(R Z5388 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,Z6845,Z2435,Z2435⟩,⟨Z3375,Z7770,Z3375,Z3375⟩⟩,⟨⟨(R Z905 u20 20),(R (R (R Z4786 u8 8) u20 20) u72 72),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1831,(R Z5772 u106 106),Z1831,Z1831⟩,⟨(R u113 (R u83 Z2605 83) 113),(R (R Z7117 u64 64) u88 88),(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3910 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1205,Z4928,Z1205,Z1205⟩,⟨Z2035,(R Z6328 u80 80),Z2035,Z2035⟩,⟨Z2841,(R Z7457 u80 80),Z2841,Z2841⟩⟩,⟨⟨Z318,Z4247,Z318,Z318⟩,⟨Z1453,Z5222,Z1453,Z1453⟩,⟨(R (R u108 (R Z2294 u106 106) 108) u124 124),Z6676,(R (R u108 (R Z2294 u106 106) 108) u124 124),(R (R u108 (R Z2294 u106 106) 108) u124 124)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z7642 u64 64) u88 88),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z576,(R Z4627 u103 103),Z576,Z576⟩,⟨(R Z1655 u80 80),Z5441,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2493 49),Z6872,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3463,Z7805,Z3463,Z3463⟩⟩,⟨⟨(R Z934 u81 81),(R (R (R Z4806 u8 8) u72 72) u106 106),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u108 Z1855 108),(R Z5972 u80 80),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2673,Z7206,Z2673,Z2673⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4011 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1321,Z4952,Z1321,Z1321⟩,⟨(R Z2077 u103 103),(R Z6400 u64 64),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2871,(R (R Z7485 u64 64) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z420 1),Z4332,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1489 93),(R Z5277 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),Z6753,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3209,Z7689,Z3209,Z3209⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4703,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1732,(R Z5551 u103 103),Z1732,Z1732⟩,⟨Z2522,(R Z6971 u88 88),Z2522,Z2522⟩,⟨Z3542,Z7844,Z3542,Z3542⟩⟩,⟨⟨(R u83 Z1025 83),(R (R Z4828 u8 8) u72 72),(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨(R Z1920 u103 103),(R Z6044 u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2736,(R (R Z7306 u64 64) u80 80),Z2736,Z2736⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3818,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1114,(R (R Z4863 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1963,(R Z6188 u88 88),Z1963,Z1963⟩,⟨Z2774,(R Z7397 u64 64),Z2774,Z2774⟩⟩,⟨⟨(R Z188 u72 72),Z4079,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1356,Z4987,Z1356,Z1356⟩,⟨(R Z2160 u44 44),Z6533,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2942,Z7528,Z2942,Z2942⟩⟩,⟨⟨Z517,Z4463,Z517,Z517⟩,⟨(R u93 Z1533 93),(R Z5364 u20 20),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6821 u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3331,Z7743,Z3331,Z3331⟩⟩,⟨⟨Z783,(R (R Z4771 u8 8) u72 72),Z783,Z783⟩,⟨(R Z1813 u103 103),(R Z5718 u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2558 113),Z7085,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3632⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨Z1148,(R (R (R Z4885 u8 8) u72 72) u106 106),Z1148,Z1148⟩,⟨Z1989,Z6276,Z1989,Z1989⟩,⟨(R u63 Z2804 63),(R Z7436 u80 80),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4203,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u60 Z1426 60),Z5043,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u108 Z2225 108),Z6608,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R (R Z2998 u106 106) u124 124),Z7553,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u91 Z555 91),Z4584,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u93 Z1593 93),(R (R Z5401 u20 20) u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2460 u44 44) u64 64),Z6850,(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3384,(R Z7775 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z920,(R (R (R (R Z4791 u8 8) u20 20) u72 72) u103 103),Z920,Z920⟩,⟨(R Z1842 u44 44),(R Z5797 u106 106),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u113 Z2615 113),Z7149,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3983 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1224 u8 8) u20 20),Z4933,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2042,(R Z6344 u80 80),Z2042,Z2042⟩,⟨Z2847,(R Z7463 u80 80),Z2847,Z2847⟩⟩,⟨⟨(R Z323 u8 8),(R Z4273 u20 20),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 Z1469 29),(R Z5228 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2301 45),(R Z6688 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7652 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4644 u103 103),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5471,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2505 49),(R Z6880 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3471,Z7809,Z3471,Z3471⟩⟩,⟨⟨(R u91 (R u83 Z971 83) 91),(R (R Z4811 u8 8) u72 72),(R u91 (R u83 Z971 83) 91),(R u91 (R u83 Z971 83) 91)⟩,⟨(R u108 Z1859 108),Z5989,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2678 u124 124),(R Z7247 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4019 u8 8) u72 72) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1330,(R Z4958 u103 103),Z1330,Z1330⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z6464 u88 88),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2878,(R Z7501 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z447 65),Z4356,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1495 93),(R Z5288 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2329,Z6768,Z2329,Z2329⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7699,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R (R Z4735 u8 8) u20 20) u72 72),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨Z1737,(R (R Z5559 u103 103) u106 106),Z1737,Z1737⟩,⟨(R u49 Z2526 49),(R Z7008 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3555,(R Z7850 u64 64),Z3555,Z3555⟩⟩,⟨⟨Z1035,(R (R Z4832 u8 8) u72 72),Z1035,Z1035⟩,⟨Z1936,Z6064,Z1936,Z1936⟩,⟨Z2744,Z7312,Z2744,Z2744⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1127,(R (R (R Z4869 u8 8) u72 72) u106 106),Z1127,Z1127⟩,⟨Z1969,Z6204,Z1969,Z1969⟩,⟨Z2780,(R Z7402 u80 80),Z2780,Z2780⟩⟩,⟨⟨(R Z192 u72 72),(R Z4095 u106 106),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u91 (R u83 Z1388 83) 91),Z5010,(R u91 (R u83 Z1388 83) 91),(R u91 (R u83 Z1388 83) 91)⟩,⟨Z2209,Z6552,Z2209,Z2209⟩,⟨Z2952,Z7533,Z2952,Z2952⟩⟩,⟨⟨Z534,(R Z4524 u103 103),Z534,Z534⟩,⟨Z1553,(R (R Z5374 u20 20) u103 103),Z1553,Z1553⟩,⟨(R u45 Z2395 45),Z6831,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3351,(R Z7747 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R (R (R Z4776 u8 8) u72 72) u103 103),(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨Z1818,(R Z5736 u106 106),Z1818,Z1818⟩,⟨(R u49 Z2577 49),Z7091,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u83 Z1186 83),(R (R Z4892 u8 8) u72 72),(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨Z1998,(R Z6296 u80 80),Z1998,Z1998⟩,⟨Z2820,(R Z7444 u80 80),Z2820,Z2820⟩⟩,⟨⟨(R u78 Z282 78),Z4219,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u91 Z1440 91),Z5052,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u108 Z2275 108),Z6624,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7559,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z560,(R Z4596 u106 106),Z560,Z560⟩,⟨(R Z1628 u64 64),(R Z5423 u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2469,Z6857,Z2469,Z2469⟩,⟨Z3422,Z7789,Z3422,Z3422⟩⟩,⟨⟨Z924,(R (R (R Z4795 u8 8) u20 20) u72 72),Z924,Z924⟩,⟨Z1847,(R (R Z5821 u103 103) u106 106),Z1847,Z1847⟩,⟨(R u60 Z2633 60),(R Z7169 u64 64),(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3992 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 (R u91 Z1281 91) 93),(R Z4939 u20 20),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R Z2052 u8 8),Z6360,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2856,(R (R Z7467 u64 64) u80 80),Z2856,Z2856⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4284 u20 20) u103 103),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1474 29),Z5245,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6704,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7663 u88 88),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z599,(R Z4659 u106 106),Z599,Z599⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5512,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2509 113),Z6898,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3491,(R Z7814 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u83 Z981 83),(R (R Z4817 u8 8) u72 72),(R u83 Z981 83),(R u83 Z981 83)⟩,⟨Z1863,Z6000,Z1863,Z1863⟩,⟨(R u49 Z2682 49),(R Z7264 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),(R (R Z4027 u8 8) u72 72),(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨Z1337,Z4964,Z1337,Z1337⟩,⟨Z2107,(R Z6484 u88 88),Z2107,Z2107⟩,⟨(R Z2888 u88 88),(R Z7508 u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z480 u14 14),Z4384,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u29 Z1501 29),(R Z5314 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2334 45),(R Z6783 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3306,Z7709,Z3306,Z3306⟩⟩,⟨⟨Z724,(R (R Z4740 u8 8) u72 72),Z724,Z724⟩,⟨(R Z1760 u106 106),(R Z5600 u103 103),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2531 49),Z7039,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3586⟩,⟨⟨(R u93 Z1070 93),(R (R Z4849 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1945,Z6084,Z1945,Z1945⟩,⟨Z2750,(R Z7319 u64 64),Z2750,Z2750⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1139,(R (R Z4874 u8 8) u72 72),Z1139,Z1139⟩,⟨Z1974,Z6224,Z1974,Z1974⟩,⟨Z2784,(R Z7409 u80 80),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z221 65),Z4103,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u91 (R u83 Z1395 83) 91),Z5024,(R u91 (R u83 Z1395 83) 91),(R u91 (R u83 Z1395 83) 91)⟩,⟨(R u108 Z2217 108),(R Z6568 u64 64),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u60 Z2962 60),(R Z7538 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z542,Z4548,Z542,Z542⟩,⟨(R u29 Z1567 29),(R Z5380 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2409 109),Z6840,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3357,Z7761,Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4780 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1824,Z5757,Z1824,Z1824⟩,⟨(R u49 Z2589 49),(R Z7107 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u83 Z1192 83),(R Z4921 u20 20),(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z2030,(R Z6312 u80 80),Z2030,Z2030⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z7452 u64 64) u80 80),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4228 u106 106),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u91 Z1445 91),Z5208,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u108 (R Z2290 u106 106) 108),Z6664,(R u108 (R Z2290 u106 106) 108),(R u108 (R Z2290 u106 106) 108)⟩,⟨(R u60 Z3054 60),(R Z7634 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z568,Z4608,Z568,Z568⟩,⟨(R Z1632 u64 64),Z5433,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u108 Z2478 108),Z6861,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3434,(R Z7795 u64 64),Z3434,Z3434⟩⟩,⟨⟨(R Z930 u81 81),(R (R Z4802 u8 8) u72 72),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1851,Z5942,Z1851,Z1851⟩,⟨Z2661,(R Z7191 u80 80),Z2661,Z2661⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4000 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 (R u91 Z1293 91) 93),(R (R Z4944 u20 20) u103 103),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2067,Z6384,Z2067,Z2067⟩,⟨(R Z2865 u64 64),(R Z7480 u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4308 u20 20),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1484 93),Z5262,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2316 109),(R Z6747 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3196,(R Z7680 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u108 Z606 108),Z4679,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1712,Z5540,Z1712,Z1712⟩,⟨(R u113 Z2515 113),Z6948,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3530,(R Z7836 u64 64),Z3530,Z3530⟩⟩,⟨⟨(R u83 Z1018 83),(R (R Z4821 u8 8) u72 72),(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R u45 Z1873 45),Z6020,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2719 113),Z7285,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3738⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z4035 u8 8) u72 72),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1345,(R Z4972 u106 106),Z1345,Z1345⟩,⟨Z2144,Z6500,Z2144,Z2144⟩,⟨(R Z2892 u88 88),Z7513,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u78 Z491 78),Z4431,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u29 Z1507 29),(R Z5335 u20 20),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2358 109),(R Z6791 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7731 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z747,(R (R (R Z4744 u8 8) u72 72) u106 106),Z747,Z747⟩,⟨Z1765,(R Z5610 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2550 113),(R (R Z7070 u80 80) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3613⟩,⟨⟨(R u93 Z1083 93),(R (R Z4853 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1951,(R Z6112 u80 80),Z1951,Z1951⟩,⟨Z2757,(R Z7369 u64 64),Z2757,Z2757⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3811,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1107,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1107,Z1107⟩,⟨Z1960,Z6156,Z1960,Z1960⟩,⟨Z2771,(R Z7391 u64 64),Z2771,Z2771⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),(R Z4060 u20 20),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1353,Z4980,Z1353,Z1353⟩,⟨(R Z2157 u44 44),Z6524,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2928 113),Z7523,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z509 u106 106),Z4447,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u93 Z1530 93),(R Z5347 u20 20),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2382,(R Z6818 u88 88),Z2382,Z2382⟩,⟨Z3320,Z7738,Z3320,Z3320⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R (R Z4768 u8 8) u20 20) u72 72),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1788,(R Z5633 u106 106),Z1788,Z1788⟩,⟨(R u113 Z2555 113),(R (R Z7081 u64 64) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1145 u88 88),(R (R (R Z4881 u8 8) u72 72) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1983,Z6256,Z1983,Z1983⟩,⟨(R u63 Z2796 63),(R (R (R Z7433 u64 64) u80 80) u88 88),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z244 u77 77),Z4195,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u91 Z1409 91),(R Z5034 u103 103),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u108 Z2222 108),Z6592,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R Z2994 u124 124),Z7544,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4564 u106 106),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u93 Z1582 93),(R (R Z5393 u20 20) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6846,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3376,Z7771,Z3376,Z3376⟩⟩,⟨⟨(R Z906 u20 20),(R (R (R Z4788 u8 8) u20 20) u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1834,(R (R Z5789 u103 103) u106 106),Z1834,Z1834⟩,⟨(R u113 Z2612 113),Z7134,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3946 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1210,(R Z4929 u103 103),Z1210,Z1210⟩,⟨Z2036,(R Z6332 u80 80),Z2036,Z2036⟩,⟨Z2843,(R Z7459 u80 80),Z2843,Z2843⟩⟩,⟨⟨Z320,Z4248,Z320,Z320⟩,⟨Z1456,Z5224,Z1456,Z1456⟩,⟨(R u45 Z2297 45),Z6680,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7643 u88 88),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z577,(R Z4628 u103 103),Z577,Z577⟩,⟨(R (R Z1656 u80 80) u88 88),Z5464,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2494 49),(R Z6873 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3464,Z7806,Z3464,Z3464⟩⟩,⟨⟨(R u91 (R u83 Z967 83) 91),(R (R Z4807 u8 8) u72 72),(R u91 (R u83 Z967 83) 91),(R u91 (R u83 Z967 83) 91)⟩,⟨Z1856,Z5976,Z1856,Z1856⟩,⟨(R Z2675 u124 124),Z7207,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4012 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1322,Z4953,Z1322,Z1322⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6452 u88 88),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2872,(R Z7486 u80 80),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z434 65),Z4336,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1490 93),(R Z5278 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2323 109),Z6761,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u63 Z3229 63),Z7691,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u78 Z714 78),Z4715,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1733,(R Z5552 u106 106),Z1733,Z1733⟩,⟨(R u49 Z2523 49),(R Z6974 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3546,Z7846,Z3546,Z3546⟩⟩,⟨⟨Z1029,(R (R Z4829 u8 8) u72 72),Z1029,Z1029⟩,⟨Z1924,Z6048,Z1924,Z1924⟩,⟨Z2737,(R Z7308 u88 88),Z2737,Z2737⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3821,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1116,(R (R Z4864 u8 8) u72 72),Z1116,Z1116⟩,⟨Z1966,Z6192,Z1966,Z1966⟩,⟨Z2775,(R (R Z7399 u80 80) u88 88),Z2775,Z2775⟩⟩,⟨⟨(R Z189 u72 72),Z4080,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1357,Z5003,Z1357,Z1357⟩,⟨(R Z2162 u44 44),Z6536,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2946,Z7529,Z2946,Z2946⟩⟩,⟨⟨Z519,Z4464,Z519,Z519⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5368 u20 20),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 Z2386 45),(R (R Z6828 u64 64) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3333,Z7744,Z3333,Z3333⟩⟩,⟨⟨Z784,(R (R Z4773 u8 8) u72 72),Z784,Z784⟩,⟨(R Z1814 u103 103),(R (R Z5725 u103 103) u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2574,Z7086,Z2574,Z2574⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3876,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1158,(R (R (R Z4887 u8 8) u72 72) u106 106),Z1158,Z1158⟩,⟨Z1993,Z6284,Z1993,Z1993⟩,⟨(R u63 Z2807 63),(R Z7441 u80 80),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z270 u8 8),Z4204,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u60 Z1429 60),Z5045,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2235,Z6612,Z2235,Z2235⟩,⟨Z2999,Z7554,Z2999,Z2999⟩⟩,⟨⟨Z556,(R Z4591 u103 103),Z556,Z556⟩,⟨Z1606,Z5420,Z1606,Z1606⟩,⟨(R (R Z2461 u44 44) u64 64),Z6851,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3385,Z7782,Z3385,Z3385⟩⟩,⟨⟨Z921,(R (R (R (R Z4792 u8 8) u20 20) u72 72) u106 106),Z921,Z921⟩,⟨(R Z1844 u44 44),(R Z5798 u106 106),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 (R u83 Z2616 83) 113),Z7160,(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3984 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1226 u8 8) u20 20),Z4935,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2044,(R (R Z6345 u64 64) u80 80),Z2044,Z2044⟩,⟨Z2850,(R Z7464 u80 80),Z2850,Z2850⟩⟩,⟨⟨(R Z325 u8 8),(R Z4276 u20 20),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u29 Z1470 29),Z5233,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2302 45),Z6692,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7659 u64 64) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4651 u106 106),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5477,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2506 113),(R Z6882 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3472,Z7810,Z3472,Z3472⟩⟩,⟨⟨(R u83 Z972 83),(R (R Z4813 u8 8) u72 72),(R u83 Z972 83),(R u83 Z972 83)⟩,⟨Z1860,Z5992,Z1860,Z1860⟩,⟨(R Z2679 u124 124),Z7254,(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4020 u8 8) u72 72) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1333,(R Z4959 u106 106),Z1333,Z1333⟩,⟨(R u45 Z2084 45),(R Z6472 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2880,(R Z7502 u88 88),Z2880,Z2880⟩⟩,⟨⟨(R Z455 u77 77),Z4364,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1497 93),(R Z5290 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2330 45),Z6776,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7704 u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R Z4736 u8 8) u72 72),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨Z1750,(R Z5564 u103 103),Z1750,Z1750⟩,⟨(R u49 Z2528 49),Z7011,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3564,(R Z7851 u64 64),Z3564,Z3564⟩⟩,⟨⟨(R Z1041 u88 88),(R (R Z4833 u8 8) u72 72),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1937,Z6068,Z1937,Z1937⟩,⟨Z2746,Z7314,Z2746,Z2746⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1128,(R (R Z4870 u8 8) u72 72),Z1128,Z1128⟩,⟨Z1971,Z6212,Z1971,Z1971⟩,⟨Z2781,(R Z7403 u80 80),Z2781,Z2781⟩⟩,⟨⟨(R Z193 u72 72),(R Z4096 u106 106),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u91 (R u83 Z1391 83) 91),Z5017,(R u91 (R u83 Z1391 83) 91),(R u91 (R u83 Z1391 83) 91)⟩,⟨(R Z2210 u44 44),Z6556,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2956,Z7535,Z2956,Z2956⟩⟩,⟨⟨(R Z536 u27 27),(R Z4527 u106 106),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u29 Z1555 29),(R (R Z5375 u20 20) u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6833,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3352,Z7754,Z3352,Z3352⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R (R (R Z4777 u8 8) u72 72) u106 106),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨Z1819,Z5748,Z1819,Z1819⟩,⟨(R u49 Z2578 49),Z7092,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u83 Z1187 83),(R (R Z4894 u8 8) u72 72),(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨Z1999,(R (R Z6304 u80 80) u88 88),Z1999,Z1999⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7445 u80 80),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u78 Z290 78),Z4220,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u91 Z1441 91),(R Z5197 u20 20),(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u108 Z2277 108),(R Z6628 u64 64),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u60 Z3007 60),Z7562,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z565,Z4599,Z565,Z565⟩,⟨(R Z1629 u64 64),(R Z5424 u106 106),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u108 Z2472 108),Z6858,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3424,(R Z7790 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z925,(R (R (R Z4797 u8 8) u20 20) u72 72),Z925,Z925⟩,⟨Z1848,(R Z5826 u103 103),Z1848,Z1848⟩,⟨(R u60 Z2645 60),(R Z7173 u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3684⟩⟩,⟨⟨⟨Z87,(R (R Z3995 u8 8) u72 72),Z87,Z87⟩,⟨(R u93 Z1286 93),(R Z4941 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2053 u8 8),Z6364,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2859,(R Z7474 u80 80),Z2859,Z2859⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4287 u20 20) u106 106),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1475 29),Z5259,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2313 109),(R Z6708 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7666 u64 64) u88 88),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4660 u106 106),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5533,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2511 113),Z6918,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3495,(R Z7816 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u91 (R u83 Z982 83) 91),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u91 (R u83 Z982 83) 91),(R u91 (R u83 Z982 83) 91)⟩,⟨(R u108 Z1864 108),Z6008,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2708 113),Z7269,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4028 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1341,Z4968,Z1341,Z1341⟩,⟨(R u109 Z2121 109),(R Z6488 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2889 u88 88),(R Z7509 u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z483,Z4387,Z483,Z483⟩,⟨(R u29 Z1502 29),(R Z5317 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2335 45),(R Z6784 u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3310,(R Z7711 u64 64),Z3310,Z3310⟩⟩,⟨⟨Z729,(R (R Z4741 u8 8) u72 72),Z729,Z729⟩,⟨Z1761,(R Z5601 u106 106),Z1761,Z1761⟩,⟨(R u49 Z2532 49),Z7054,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3589⟩,⟨⟨(R u93 Z1076 93),(R (R Z4850 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1946,Z6088,Z1946,Z1946⟩,⟨Z2754,(R (R Z7342 u64 64) u88 88),Z2754,Z2754⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3859,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1140,(R (R (R (R Z4876 u8 8) u72 72) u103 103) u106 106),Z1140,Z1140⟩,⟨Z1975,(R Z6232 u64 64),Z1975,Z1975⟩,⟨Z2785,(R (R Z7425 u80 80) u88 88),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z226 65),Z4105,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u91 Z1396 91),Z5025,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u108 Z2218 108),Z6572,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2965,Z7540,Z2965,Z2965⟩⟩,⟨⟨Z543,Z4556,Z543,Z543⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5382 u20 20) u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2412 109),Z6842,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3359,(R Z7762 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z883,(R (R Z4782 u8 8) u72 72),Z883,Z883⟩,⟨Z1825,Z5759,Z1825,Z1825⟩,⟨(R u113 Z2602 113),(R Z7110 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3884,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u83 Z1193 83),Z4922,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z2031,(R Z6313 u80 80),Z2031,Z2031⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7453 u80 80),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R Z296 u72 72),Z4231,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u91 Z1447 91),Z5209,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R (R u108 (R Z2291 u106 106) 108) u124 124),Z6668,(R (R u108 (R Z2291 u106 106) 108) u124 124),(R (R u108 (R Z2291 u106 106) 108) u124 124)⟩,⟨(R u60 Z3056 60),(R Z7635 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z570,Z4615,Z570,Z570⟩,⟨Z1645,Z5434,Z1645,Z1645⟩,⟨(R Z2485 u80 80),(R Z6862 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3437,(R Z7796 u64 64),Z3437,Z3437⟩⟩,⟨⟨(R Z931 u81 81),(R (R Z4803 u8 8) u72 72),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u108 Z1852 108),Z5956,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2666,(R Z7200 u80 80),Z2666,Z2666⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4005 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1307,(R (R Z4945 u20 20) u106 106),Z1307,Z1307⟩,⟨Z2068,Z6388,Z2068,Z2068⟩,⟨Z2867,(R Z7481 u80 80),Z2867,Z2867⟩⟩,⟨⟨(R Z352 u103 103),Z4313,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1485 93),Z5266,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2318 109),Z6748,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3205,(R (R Z7681 u64 64) u88 88),Z3205,Z3205⟩⟩,⟨⟨(R u108 Z607 108),Z4680,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1723,(R Z5543 u103 103),Z1723,Z1723⟩,⟨(R u113 Z2516 113),Z6949,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3531,(R Z7841 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R u83 Z1019 83),(R (R Z4822 u8 8) u72 72),(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨(R u45 Z1880 45),Z6024,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2726 113),(R (R Z7295 u80 80) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3739⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4036 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1346,Z4973,Z1346,Z1346⟩,⟨Z2145,Z6504,Z2145,Z2145⟩,⟨(R u49 Z2895 49),Z7514,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u78 Z496 78),Z4432,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u29 Z1509 29),(R Z5341 u20 20),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z6792 u64 64) u80 80),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7732 u64 64),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z748,(R (R Z4745 u8 8) u72 72),Z748,Z748⟩,⟨Z1770,Z5615,Z1770,Z1770⟩,⟨(R u113 Z2551 113),(R Z7073 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3614⟩,⟨⟨(R Z1091 u81 81),(R (R Z4854 u8 8) u72 72),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1953,Z6116,Z1953,Z1953⟩,⟨Z2762,Z7373,Z2762,Z2762⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3813,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1108,(R (R (R Z4861 u8 8) u72 72) u106 106),Z1108,Z1108⟩,⟨Z1961,(R Z6176 u80 80),Z1961,Z1961⟩,⟨Z2772,(R Z7394 u64 64),Z2772,Z2772⟩⟩,⟨⟨Z177,Z4065,Z177,Z177⟩,⟨Z1354,(R Z4983 u103 103),Z1354,Z1354⟩,⟨(R Z2158 u44 44),Z6528,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2933 113),Z7525,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z512,Z4448,Z512,Z512⟩,⟨(R u93 Z1531 93),(R Z5350 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2383 45),(R Z6819 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3325,(R Z7740 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z4769 u8 8) u72 72),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1789,Z5645,Z1789,Z1789⟩,⟨(R u113 Z2556 113),(R Z7083 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1146,(R (R (R Z4883 u8 8) u72 72) u106 106),Z1146,Z1146⟩,⟨Z1984,Z6260,Z1984,Z1984⟩,⟨Z2797,(R Z7434 u80 80),Z2797,Z2797⟩⟩,⟨⟨Z247,Z4196,Z247,Z247⟩,⟨Z1413,(R Z5038 u106 106),Z1413,Z1413⟩,⟨(R u108 Z2223 108),Z6596,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R Z2995 u106 106) u124 124),(R Z7545 u64 64),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z551,Z4568,Z551,Z551⟩,⟨(R u93 (R u91 Z1590 91) 93),(R (R Z5395 u20 20) u103 103),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z6847 u64 64),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3378,Z7772,Z3378,Z3378⟩⟩,⟨⟨(R Z907 u20 20),(R (R (R Z4789 u8 8) u20 20) u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1837,(R Z5792 u103 103),Z1837,Z1837⟩,⟨(R u113 Z2613 113),(R Z7144 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3975 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1216,(R Z4930 u106 106),Z1216,Z1216⟩,⟨Z2038,(R Z6336 u80 80),Z2038,Z2038⟩,⟨Z2844,(R (R Z7460 u64 64) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R Z321 u8 8),(R Z4256 u20 20),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1465 u124 124),Z5226,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2298 45),Z6681,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7644 u88 88),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z579,(R Z4636 u103 103),Z579,Z579⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5465 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2495 49),Z6876,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3465,(R Z7807 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u83 Z969 83),(R (R Z4808 u8 8) u72 72),(R u83 Z969 83),(R u83 Z969 83)⟩,⟨Z1857,(R Z5984 u88 88),Z1857,Z1857⟩,⟨(R Z2676 u124 124),Z7209,(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4015 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1323,Z4955,Z1323,Z1323⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z6456 u88 88),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2874,(R (R Z7487 u64 64) u80 80),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z440 65),(R Z4340 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1492 93),Z5283,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2325 109),(R Z6763 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7696 u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u78 Z715 78),Z4716,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1735,Z5555,Z1735,Z1735⟩,⟨(R u49 Z2524 49),Z6987,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3547,(R Z7847 u64 64),Z3547,Z3547⟩⟩,⟨⟨Z1030,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1030,Z1030⟩,⟨Z1925,(R Z6056 u88 88),Z1925,Z1925⟩,⟨Z2738,Z7310,Z2738,Z2738⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1117,(R (R Z4866 u8 8) u72 72),Z1117,Z1117⟩,⟨Z1967,Z6196,Z1967,Z1967⟩,⟨Z2776,(R Z7400 u80 80),Z2776,Z2776⟩⟩,⟨⟨(R Z190 u72 72),Z4087,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1358,(R Z5004 u103 103),Z1358,Z1358⟩,⟨Z2189,Z6540,Z2189,Z2189⟩,⟨(R u60 Z2947 60),(R Z7530 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z525,Z4516,Z525,Z525⟩,⟨(R u93 Z1535 93),(R Z5371 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2393 45),Z6829,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3335,Z7745,Z3335,Z3335⟩⟩,⟨⟨Z787,(R (R Z4774 u8 8) u72 72),Z787,Z787⟩,⟨Z1815,(R Z5728 u103 103),Z1815,Z1815⟩,⟨Z2575,Z7087,Z2575,Z2575⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3877,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1170 u19 19),(R (R Z4889 u8 8) u72 72),(R Z1170 u19 19),(R Z1170 u19 19)⟩,⟨Z1994,(R Z6289 u64 64),Z1994,Z1994⟩,⟨Z2810,(R Z7442 u80 80),Z2810,Z2810⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z4212,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R u60 Z1432 60),Z5047,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2241,Z6616,Z2241,Z2241⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7555,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4592 u103 103),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1623,Z5421,Z1623,Z1623⟩,⟨(R u108 Z2466 108),Z6853,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3386,Z7784,Z3386,Z3386⟩⟩,⟨⟨Z922,(R (R (R Z4793 u8 8) u20 20) u72 72),Z922,Z922⟩,⟨Z1845,(R Z5800 u106 106),Z1845,Z1845⟩,⟨(R u113 (R u83 Z2617 83) 113),(R Z7162 u64 64),(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z3988 u8 8) u20 20) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z4937 u20 20),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2047,(R (R Z6348 u64 64) u80 80),Z2047,Z2047⟩,⟨Z2852,(R Z7465 u80 80),Z2852,Z2852⟩⟩,⟨⟨Z340,(R Z4277 u20 20),Z340,Z340⟩,⟨(R u29 Z1471 29),(R Z5239 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2303 45),Z6696,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3158,(R Z7661 u88 88),Z3158,Z3158⟩⟩,⟨⟨Z593,(R Z4652 u106 106),Z593,Z593⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5479,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2507 113),(R Z6883 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3488,(R Z7811 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u91 (R u83 Z979 83) 91),(R (R Z4815 u8 8) u72 72),(R u91 (R u83 Z979 83) 91),(R u91 (R u83 Z979 83) 91)⟩,⟨(R u108 Z1861 108),Z5993,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2680 u124 124),(R Z7256 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3719⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),(R (R (R Z4023 u8 8) u72 72) u106 106),(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨Z1335,Z4960,Z1335,Z1335⟩,⟨(R u45 Z2089 45),(R Z6476 u88 88),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2883,(R Z7504 u88 88),Z2883,Z2883⟩⟩,⟨⟨Z459,Z4372,Z459,Z459⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5292 u106 106),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2331 45),(R Z6778 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3304,Z7707,Z3304,Z3304⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R Z4737 u8 8) u72 72),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨Z1751,(R Z5570 u106 106),Z1751,Z1751⟩,⟨(R u49 Z2529 49),(R Z7015 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3566,(R Z7852 u64 64),Z3566,Z3566⟩⟩,⟨⟨Z1042,(R (R Z4834 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1940,Z6072,Z1940,Z1940⟩,⟨Z2748,Z7316,Z2748,Z2748⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1131,(R (R Z4871 u8 8) u72 72),Z1131,Z1131⟩,⟨Z1972,Z6216,Z1972,Z1972⟩,⟨Z2782,(R Z7405 u80 80),Z2782,Z2782⟩⟩,⟨⟨Z194,Z4099,Z194,Z194⟩,⟨(R u91 Z1392 91),(R Z5021 u103 103),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2211 u44 44),Z6560,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u60 Z2958 60),Z7536,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z538 u27 27),Z4532,(R Z538 u27 27),(R Z538 u27 27)⟩,⟨(R u29 Z1556 29),(R Z5376 u20 20),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2397 45),(R Z6838 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3353,Z7757,Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4778 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1821,(R Z5753 u103 103),Z1821,Z1821⟩,⟨(R u49 Z2586 49),Z7093,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1190,(R (R Z4896 u8 8) u72 72),Z1190,Z1190⟩,⟨Z2001,(R Z6308 u80 80),Z2001,Z2001⟩,⟨(R Z2835 u127 127),(R Z7447 u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4224 u103 103),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u91 Z1442 91),(R Z5198 u20 20),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u108 Z2286 108),Z6656,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u91 Z3041 91),(R Z7565 u64 64),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨Z566,Z4603,Z566,Z566⟩,⟨(R Z1630 u64 64),Z5429,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u108 Z2473 108),Z6859,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3425,Z7792,Z3425,Z3425⟩⟩,⟨⟨Z926,(R (R Z4799 u8 8) u72 72),Z926,Z926⟩,⟨(R u108 Z1849 108),(R Z5845 u106 106),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2651 u20 20),Z7177,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3686⟩⟩,⟨⟨⟨Z88,(R (R Z3996 u8 8) u72 72),Z88,Z88⟩,⟨(R u93 Z1287 93),(R Z4942 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2055 u8 8),Z6368,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R Z2861 u64 64),(R Z7477 u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4288 u20 20) u106 106),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1477 29),(R Z5260 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2314 109),(R Z6712 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3183 u61 61),(R Z7675 u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4667 u106 106),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5534 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2512 113),(R Z6931 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3496,(R Z7817 u64 64),Z3496,Z3496⟩⟩,⟨⟨(R u83 (R Z985 u81 81) 83),(R (R (R Z4819 u8 8) u72 72) u106 106),(R u83 (R Z985 u81 81) 83),(R u83 (R Z985 u81 81) 83)⟩,⟨Z1867,Z6012,Z1867,Z1867⟩,⟨(R u113 Z2713 113),(R Z7271 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),(R (R Z4031 u8 8) u72 72),(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨Z1342,Z4970,Z1342,Z1342⟩,⟨(R u109 Z2122 109),(R (R Z6492 u64 64) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2890 u88 88),(R Z7510 u88 88),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4392 u103 103),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u29 Z1504 29),(R Z5318 u20 20),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2337 45),(R Z6785 u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7722 u64 64),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z741,(R (R Z4742 u8 8) u72 72),Z741,Z741⟩,⟨(R Z1762 u106 106),Z5606,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2548,(R Z7067 u64 64),Z2548,Z2548⟩,Z3591⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1948,Z6092,Z1948,Z1948⟩,⟨Z2755,(R Z7352 u64 64),Z2755,Z2755⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1142 u88 88),(R (R (R Z4877 u8 8) u72 72) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1976,(R Z6236 u80 80),Z1976,Z1976⟩,⟨Z2786,(R (R Z7430 u80 80) u88 88),Z2786,Z2786⟩⟩,⟨⟨(R u65 Z227 65),Z4107,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u91 (R u83 Z1400 83) 91),(R (R Z5029 u103 103) u106 106),(R u91 (R u83 Z1400 83) 91),(R u91 (R u83 Z1400 83) 91)⟩,⟨(R u108 Z2219 108),Z6580,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2979,Z7541,Z2979,Z2979⟩⟩,⟨⟨(R u91 Z544 91),(R Z4557 u103 103),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5383 u20 20) u106 106),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2421 109),Z6843,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3372,(R Z7765 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z902,(R (R (R Z4784 u8 8) u20 20) u72 72),Z902,Z902⟩,⟨Z1828,(R Z5764 u103 103),Z1828,Z1828⟩,⟨(R u113 Z2603 113),(R Z7114 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1198 u88 88),Z4923,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2032,(R Z6316 u80 80),Z2032,Z2032⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7455 u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z300,Z4232,Z300,Z300⟩,⟨Z1450,Z5211,Z1450,Z1450⟩,⟨(R (R u108 (R Z2292 u106 106) 108) u124 124),(R Z6672 u64 64),(R (R u108 (R Z2292 u106 106) 108) u124 124),(R (R u108 (R Z2292 u106 106) 108) u124 124)⟩,⟨(R u60 Z3061 60),(R Z7638 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z571,Z4616,Z571,Z571⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5435 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2490 49),Z6869,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3460,Z7803,Z3460,Z3460⟩⟩,⟨⟨(R Z932 u81 81),(R (R Z4804 u8 8) u72 72),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u108 Z1853 108),Z5960,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2667,(R (R Z7201 u64 64) u80 80),Z2667,Z2667⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4007 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1309,(R Z4948 u20 20),Z1309,Z1309⟩,⟨Z2070,Z6392,Z2070,Z2070⟩,⟨Z2868,(R (R Z7482 u64 64) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z406,Z4328,Z406,Z406⟩,⟨(R u93 Z1486 93),Z5268,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),(R Z6749 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3207,(R (R Z7686 u64 64) u88 88),Z3207,Z3207⟩⟩,⟨⟨(R u108 Z611 108),Z4687,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1729,Z5547,Z1729,Z1729⟩,⟨(R u113 Z2518 113),Z6950,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3536,(R Z7842 u64 64),Z3536,Z3536⟩⟩,⟨⟨(R u83 Z1023 83),(R (R Z4824 u8 8) u72 72),(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨(R u109 Z1905 109),(R Z6028 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,(R Z7296 u80 80),Z2731,Z2731⟩,Z3741⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4043 u8 8) u72 72),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1347,Z4974,Z1347,Z1347⟩,⟨Z2153,Z6512,Z2153,Z2153⟩,⟨(R u49 Z2907 49),Z7516,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u78 Z497 78),(R Z4440 u103 103),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u93 Z1527 93),(R Z5342 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2363 109),Z6797,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3317,Z7733,Z3317,Z3317⟩⟩,⟨⟨Z750,(R (R Z4746 u8 8) u72 72),Z750,Z750⟩,⟨Z1772,(R Z5617 u103 103),Z1772,Z1772⟩,⟨(R u113 Z2552 113),(R Z7074 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3615⟩,⟨⟨Z1095,(R (R Z4855 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1954,Z6136,Z1954,Z1954⟩,⟨Z2763,(R Z7376 u64 64),Z2763,Z2763⟩,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3816,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1111,(R (R Z4862 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1962,Z6180,Z1962,Z1962⟩,⟨Z2773,(R Z7396 u64 64),Z2773,Z2773⟩⟩,⟨⟨Z187,Z4072,Z187,Z187⟩,⟨Z1355,(R Z4984 u106 106),Z1355,Z1355⟩,⟨(R Z2159 u44 44),(R Z6532 u64 64),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2934 113),Z7527,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z513,Z4451,Z513,Z513⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5363 u20 20),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 Z2384 45),(R Z6820 u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3328,Z7742,Z3328,Z3328⟩⟩,⟨⟨(R Z776 u77 77),(R (R Z4770 u8 8) u72 72),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R Z1812 u103 103),(R Z5717 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2557 113),Z7084,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3620⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3874,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1147 u88 88),(R (R (R Z4884 u8 8) u72 72) u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1987,Z6272,Z1987,Z1987⟩,⟨(R u63 Z2801 63),(R Z7435 u80 80),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4200,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1425,(R Z5040 u106 106),Z1425,Z1425⟩,⟨(R u108 Z2224 108),(R Z6600 u64 64),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R Z2996 u106 106) u124 124),Z7552,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u91 Z554 91),Z4576,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R (R Z5399 u20 20) u106 106),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R Z2459 u64 64),Z6848,(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3382,Z7773,Z3382,Z3382⟩⟩,⟨⟨Z908,(R (R (R Z4790 u8 8) u20 20) u72 72),Z908,Z908⟩,⟨(R Z1839 u44 44),(R Z5794 u103 103),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 (R u83 Z2614 83) 113),Z7148,(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3976 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1222 u8 8) u20 20),Z4931,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2041,(R Z6340 u80 80),Z2041,Z2041⟩,⟨Z2846,(R Z7462 u80 80),Z2846,Z2846⟩⟩,⟨⟨(R Z322 u8 8),(R Z4264 u20 20),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u29 Z1468 29),(R Z5227 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2299 45),Z6684,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7651 u64 64) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z582,(R Z4643 u103 103),Z582,Z582⟩,⟨(R (R Z1658 u80 80) u88 88),Z5469,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2498 49),(R Z6877 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3467,Z7808,Z3467,Z3467⟩⟩,⟨⟨(R u91 (R u83 Z970 83) 91),(R (R Z4809 u8 8) u72 72),(R u91 (R u83 Z970 83) 91),(R u91 (R u83 Z970 83) 91)⟩,⟨(R u108 Z1858 108),Z5988,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2677,(R Z7227 u88 88),Z2677,Z2677⟩,Z3713⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),(R (R Z4016 u8 8) u72 72),(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨Z1327,Z4957,Z1327,Z1327⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z6460 u88 88),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2877,(R (R Z7488 u64 64) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z441 65),(R Z4343 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1493 93),(R Z5286 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6764 u80 80),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7697,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R Z4734 u8 8) u72 72),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨Z1736,Z5557,Z1736,Z1736⟩,⟨(R u49 Z2525 49),(R Z6991 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3550,(R Z7848 u64 64),Z3550,Z3550⟩⟩,⟨⟨Z1031,(R (R (R Z4831 u8 8) u72 72) u106 106),Z1031,Z1031⟩,⟨Z1930,Z6060,Z1930,Z1930⟩,⟨Z2742,Z7311,Z2742,Z2742⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3824,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1119,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1119,Z1119⟩,⟨Z1968,Z6200,Z1968,Z1968⟩,⟨Z2778,(R Z7401 u80 80),Z2778,Z2778⟩⟩,⟨⟨Z191,(R Z4091 u103 103),Z191,Z191⟩,⟨Z1359,Z5008,Z1359,Z1359⟩,⟨Z2203,Z6548,Z2203,Z2203⟩,⟨(R u60 Z2950 60),Z7531,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z533 u27 27),Z4520,(R Z533 u27 27),(R Z533 u27 27)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5373 u20 20),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6830,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3339,Z7746,Z3339,Z3339⟩⟩,⟨⟨Z796,(R (R Z4775 u8 8) u72 72),Z796,Z796⟩,⟨(R Z1817 u103 103),(R Z5734 u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2576 49),Z7089,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1172,(R (R Z4890 u8 8) u72 72),Z1172,Z1172⟩,⟨Z1996,(R Z6292 u64 64),Z1996,Z1996⟩,⟨Z2817,(R (R Z7443 u64 64) u80 80),Z2817,Z2817⟩⟩,⟨⟨(R u78 Z281 78),Z4216,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R (R Z1434 u20 20) u27 27),Z5049,(R (R Z1434 u20 20) u27 27),(R (R Z1434 u20 20) u27 27)⟩,⟨(R u108 Z2273 108),Z6620,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7556 u64 64),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4595 u106 106),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1627,Z5422,Z1627,Z1627⟩,⟨(R u108 Z2467 108),(R Z6855 u64 64),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3413,(R Z7786 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z923,(R (R (R Z4794 u8 8) u20 20) u72 72),Z923,Z923⟩,⟨(R u108 Z1846 108),(R (R Z5819 u103 103) u106 106),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2628,Z7165,Z2628,Z2628⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3991 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1278 u27 27),(R Z4938 u20 20),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2051,(R Z6356 u88 88),Z2051,Z2051⟩,⟨Z2853,(R Z7466 u80 80),Z2853,Z2853⟩⟩,⟨⟨Z343,(R Z4280 u20 20),Z343,Z343⟩,⟨(R u29 Z1473 29),(R Z5240 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2306 45),(R Z6700 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7662 u88 88),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4655 u106 106),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5492 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2508 113),Z6887,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3489,Z7813,Z3489,Z3489⟩⟩,⟨⟨(R u91 (R u83 Z980 83) 91),(R (R Z4816 u8 8) u72 72),(R u91 (R u83 Z980 83) 91),(R u91 (R u83 Z980 83) 91)⟩,⟨(R u108 Z1862 108),Z5996,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2681,Z7260,Z2681,Z2681⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4024 u8 8) u72 72) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1336,Z4962,Z1336,Z1336⟩,⟨(R u45 Z2090 45),(R Z6480 u88 88),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2887,(R Z7506 u88 88),Z2887,Z2887⟩⟩,⟨⟨Z475,Z4377,Z475,Z475⟩,⟨Z1500,(R Z5296 u106 106),Z1500,Z1500⟩,⟨(R u45 Z2332 45),(R Z6782 u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3305,Z7708,Z3305,Z3305⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R Z4738 u8 8) u72 72),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R Z1759 u106 106),Z5582,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2530 49),Z7029,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3585⟩,⟨⟨(R u29 Z1044 29),(R (R Z4836 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1943,Z6080,Z1943,Z1943⟩,⟨Z2749,Z7318,Z2749,Z2749⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1138,(R (R Z4872 u8 8) u72 72),Z1138,Z1138⟩,⟨Z1973,Z6220,Z1973,Z1973⟩,⟨Z2783,(R Z7408 u80 80),Z2783,Z2783⟩⟩,⟨⟨(R u1 Z195 1),Z4100,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u91 (R u83 Z1394 83) 91),Z5023,(R u91 (R u83 Z1394 83) 91),(R u91 (R u83 Z1394 83) 91)⟩,⟨(R Z2212 u44 44),Z6564,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u60 Z2959 60),Z7537,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z539,Z4547,Z539,Z539⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5377 u20 20),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6839,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3355,(R Z7758 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4779 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1822,(R Z5754 u106 106),Z1822,Z1822⟩,⟨(R u49 Z2587 49),(R Z7094 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u83 Z1191 83),(R (R Z4899 u8 8) u72 72),(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z2003,(R Z6309 u80 80),Z2003,Z2003⟩,⟨(R Z2836 u103 103),(R Z7451 u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z292,(R Z4227 u106 106),Z292,Z292⟩,⟨(R u91 Z1444 91),(R (R Z5200 u20 20) u103 103),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R (R u108 (R Z2289 u106 106) 108) u124 124),Z6660,(R (R u108 (R Z2289 u106 106) 108) u124 124),(R (R u108 (R Z2289 u106 106) 108) u124 124)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7633 u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z567,Z4607,Z567,Z567⟩,⟨(R Z1631 u64 64),Z5432,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2475,Z6860,Z2475,Z2475⟩,⟨Z3427,(R Z7793 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z927,(R (R Z4800 u8 8) u72 72),Z927,Z927⟩,⟨Z1850,(R Z5848 u106 106),Z1850,Z1850⟩,⟨Z2660,(R Z7187 u64 64),Z2660,Z2660⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3999 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 (R u91 Z1292 91) 93),(R Z4943 u20 20),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R Z2056 u8 8),Z6380,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R Z2864 u64 64),(R (R Z7478 u64 64) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4300 u20 20),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5261 u106 106),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2315 109),(R Z6730 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3195,(R (R Z7677 u64 64) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z605,(R Z4668 u106 106),Z605,Z605⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5535 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2513 113),(R Z6944 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3528,Z7835,Z3528,Z3528⟩⟩,⟨⟨(R u83 Z1017 83),(R (R Z4820 u8 8) u72 72),(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1871,Z6016,Z1871,Z1871⟩,⟨(R u113 Z2714 113),Z7278,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3737⟩⟩,⟨⟨⟨Z141,(R (R Z4032 u8 8) u72 72),Z141,Z141⟩,⟨Z1344,(R Z4971 u103 103),Z1344,Z1344⟩,⟨(R Z2133 u106 106),Z6496,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2891 u88 88),Z7512,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z488,(R Z4395 u106 106),Z488,Z488⟩,⟨(R u29 Z1505 29),(R Z5330 u20 20),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),(R Z6787 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7725,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨Z746,(R (R (R Z4743 u8 8) u72 72) u103 103),Z746,Z746⟩,⟨(R Z1763 u106 106),(R Z5609 u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2549 113),(R Z7068 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3596⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z4852 u8 8) u72 72) u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1949,Z6096,Z1949,Z1949⟩,⟨Z2756,(R Z7361 u64 64),Z2756,Z2756⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1143 u88 88),(R (R (R Z4878 u8 8) u72 72) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1978,Z6240,Z1978,Z1978⟩,⟨Z2787,(R (R Z7431 u80 80) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z232 65),Z4115,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u91 (R u83 Z1404 83) 91),(R Z5030 u103 103),(R u91 (R u83 Z1404 83) 91),(R u91 (R u83 Z1404 83) 91)⟩,⟨(R u108 Z2220 108),Z6584,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2990,Z7542,Z2990,Z2990⟩⟩,⟨⟨Z545,(R Z4559 u103 103),Z545,Z545⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z5386 u20 20),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6844,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3373,(R Z7767 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R Z904 u20 20),(R (R (R Z4785 u8 8) u20 20) u72 72),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1830,(R Z5766 u103 103),Z1830,Z1830⟩,⟨(R u113 Z2604 113),(R Z7115 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1203,Z4926,Z1203,Z1203⟩,⟨Z2033,(R Z6320 u80 80),Z2033,Z2033⟩,⟨Z2840,(R Z7456 u80 80),Z2840,Z2840⟩⟩,⟨⟨Z315,Z4239,Z315,Z315⟩,⟨Z1451,Z5213,Z1451,Z1451⟩,⟨(R (R u108 Z2293 108) u124 124),Z6673,(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,⟨(R u60 Z3067 60),(R Z7640 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z573,(R (R Z4624 u103 103) u106 106),Z573,Z573⟩,⟨(R Z1654 u88 88),(R Z5436 u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2491 49),Z6871,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3462,Z7804,Z3462,Z3462⟩⟩,⟨⟨(R Z933 u81 81),(R (R (R Z4805 u8 8) u72 72) u103 103),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1854,Z5964,Z1854,Z1854⟩,⟨Z2670,Z7205,Z2670,Z2670⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4008 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1316,(R Z4950 u20 20),Z1316,Z1316⟩,⟨Z2073,Z6396,Z2073,Z2073⟩,⟨Z2869,(R Z7484 u80 80),Z2869,Z2869⟩⟩,⟨⟨(R u1 Z408 1),Z4331,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1488 93),(R Z5269 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2320 109),(R Z6752 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3208,Z7688,Z3208,Z3208⟩⟩,⟨⟨(R Z612 u80 80),Z4688,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1730,Z5549,Z1730,Z1730⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6951,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3540,Z7843,Z3540,Z3540⟩⟩,⟨⟨(R u83 Z1024 83),(R (R Z4827 u8 8) u72 72),(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨(R u109 Z1906 109),Z6036,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,(R Z7305 u80 80),Z2734,Z2734⟩,Z3756⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4044 u8 8) u72 72),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1348,Z4975,Z1348,Z1348⟩,⟨Z2154,Z6516,Z2154,Z2154⟩,⟨(R u113 Z2921 113),Z7517,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z499,(R Z4443 u106 106),Z499,Z499⟩,⟨(R u93 Z1528 93),(R Z5343 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6798,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3318,Z7735,Z3318,Z3318⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z4747 u8 8) u72 72),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1786,(R Z5618 u106 106),Z1786,Z1786⟩,⟨(R u113 Z2553 113),(R Z7078 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3616⟩,⟨⟨Z1096,(R (R Z4857 u8 8) u72 72),Z1096,Z1096⟩,⟨Z1956,Z6140,Z1956,Z1956⟩,⟨Z2764,(R Z7387 u64 64),Z2764,Z2764⟩,Z3799⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33832 ok33832)
